import NumenomicsPlan.Core

/-!
# `NumenomicsPlan.DiffRef` — Layer 2 Executable Differential Reference Checker

Clean, pure, computable Lean 4 reference functions + proved `Bool ↔ Prop` / `Except.ok () ↔ Prop`
soundness theorems matching shipped Rust 1-for-1 for offline Rust↔Lean CI fuzzing:

1. **WALNUTS Core Kernel (`crates/numenomics-kernels/src/walnuts.rs`, `crates/numenomics-algo/src/nuts.rs`):**
   * `walnutsCapHalvings (m : Nat) : Nat := min m 10`
   * `walnutsDyadicSteps (k : Nat) : Nat := 2 ^ (k % 32)` (matching `1_u32 << k`)
   * `foldInsideStep` & `foldPeaksStep` (exact hysteresis peak counter)
   * `keepWalnuts` (production WALNUTS activation gate)
   * `walnutsEnergyGuard` (exact symmetric `|ΔH| ≤ max_dh` guard) & `walnutsDeterministicStep`
     (deterministic micro-step forward/reversibility verdict)
2. **`PassCerts` Exact-Normalization Admission Reference Checker (`numenomics-cert` / `PassCerts.lean`):**
   * `checkExactNormAdmission : ExactNormCheckInput → Except String Unit`
   * Exact `iff` decision soundness theorem `checkExactNormAdmission_sound`:
     `checkExactNormAdmission input = .ok () ↔ ExactNormAdmissible input`
   * Covers `no_raw_potentials`, `no_modifiers` (rejecting ALL factor modifiers —
     including truncation, censoring, weighting, and missing-data — 1-for-1 with shipped
     `PassCerts.lean` and `crates/numenomics-passes/src/provenance.rs`), `args_in_domain`,
     `unique_prior_per_var`, `family_matches_support` (rejecting `Normal` on `Positive` and
     unparameterized `Uniform` on `Bounded`/`Unit`), and `dag_topological_order`.
3. **`v0.10.0` Structural Rewrite Admission Reference Checkers (`check-structural`):**
   * Non-Gaussian Conjugacy (`checkConjugateCollapse`, `checkConjugateCollapse_admitted_iff`,
     `checkConjugateCollapse_redraw_iff`)
   * Thin-QR Orthogonalization (`checkThinQr`, `checkThinQr_admitted_iff`)
   * Helmert Intercept-Mean Collapse (`checkHelmertCollapse`, `checkHelmertCollapse_admitted_iff`,
     `checkHelmertCollapse_dim_reduction`)
   * Data-Informed Partial Centering (`checkPartialCentering`, `checkPartialCentering_admitted_iff`,
     centered/non-centered endpoint lemmas)
   * Kronecker 2D GP & Extended Dense GP Kernels (`checkKroneckerGp`, `checkKroneckerGp_admitted_iff`)
4. **`v0.10.0` Sampler Gate Reference Checkers (`check-sampler-gates`):**
   * `ESS + ASIS` warmup-only sharpness gate (`selectEssAsisOrWalnuts`,
     `essAsisSharpnessThresholdX1000 := 7500`, `selectEssAsisOrWalnuts_eq_essAsis_iff`,
     `selectEssAsisOrWalnuts_fail_closed_production`)
   * `OmelyanMn2` production gate (`checkOmelyanMn2Gate`, `checkOmelyanMn2Gate_admitted_iff`,
     `checkOmelyanMn2Gate_requires_frozen`)

Zero Mathlib dependencies so `plan_validator` compiles and links in seconds; zero unfinished
proofs, strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.DiffRef

/-! ## Part 1: WALNUTS Core Kernel Reference (`crates/numenomics-kernels/src/walnuts.rs`) -/

/-- Exact Lean reference for `numenomics_kernels::walnuts::walnuts_cap_halvings`. -/
def walnutsCapHalvings (m : Nat) : Nat :=
  min m 10

/-- Exact Lean reference for `numenomics_kernels::walnuts::walnuts_dyadic_steps` (`1_u32 << k`).
Valid Rust `u32` shift amounts satisfy `k < 32` (in Rust debug builds `k >= 32` panics;
`walnutsDyadicSteps_exact_of_lt` certifies exact `2 ^ k` parity on `k < 32`, and
`plan_validator check-walnuts` rejects `k >= 32` as out-of-domain). -/
def walnutsDyadicSteps (k : Nat) : Nat :=
  2 ^ (k % 32)

/-- Exact Lean reference for `numenomics_kernels::walnuts::fold_inside_step`. -/
def foldInsideStep (inside belowLow aboveHigh : Bool) : Bool :=
  if belowLow then
    false
  else if !inside && aboveHigh then
    true
  else
    inside

/-- Exact Lean reference for `numenomics_kernels::walnuts::fold_peaks_step`. -/
def foldPeaksStep (peaks : Nat) (inside belowLow aboveHigh : Bool) : Nat :=
  if !belowLow && !inside && aboveHigh then
    peaks + 1
  else
    peaks

/-- Exact Lean reference for `NutsConfig::production_config` `keep_walnuts` gate in
`crates/numenomics-algo/src/nuts.rs`. -/
def keepWalnuts (enable alwaysInProd : Bool) (lateWarmupDivergences nWarmup : Nat) : Bool :=
  enable && (alwaysInProd || lateWarmupDivergences > 0 || nWarmup == 0)

/-- Exact integer-scaled symmetric energy-error guard `|H_end - H_start| ≤ max_dh`. -/
def walnutsEnergyGuard (hStart hEnd : Int) (maxDh : Nat) : Bool :=
  decide (Int.natAbs (hEnd - hStart) ≤ maxDh)

/-- Exact deterministic WALNUTS micro-step outcome (matching `walnuts_leapfrog_step_with_h`
in `crates/numenomics-algo/src/nuts.rs` when `level_rng` is `None`). -/
inductive WalnutsStepVerdict where
  | accepted
  | reversibilityRejected
  | continueFiner
  deriving DecidableEq, Repr, Inhabited

def WalnutsStepVerdict.toWire : WalnutsStepVerdict → String
  | .accepted => "Accepted"
  | .reversibilityRejected => "ReversibilityRejected"
  | .continueFiner => "ContinueFiner"

def WalnutsStepVerdict.ofWire? : String → Option WalnutsStepVerdict
  | "Accepted" => some .accepted
  | "ReversibilityRejected" => some .reversibilityRejected
  | "ContinueFiner" => some .continueFiner
  | _ => none

/-- Reversibility guard over coarser levels `0..k-1`: returns `true` iff NO successful coarser
reverse trial falls within `reverse_error ≤ tol` (otherwise deterministic reversibility fails). -/
def walnutsReverseAccept (revErrors : List (Option Nat)) (tol : Nat) : Bool :=
  revErrors.all fun e? =>
    match e? with
    | none => true
    | some e => !(decide (e ≤ tol))

/-- Deterministic micro-step reference decision at dyadic level `k ≤ kMax`. -/
def walnutsDeterministicStep (k kMax fwdErr tol : Nat)
    (revErrors : List (Option Nat)) : WalnutsStepVerdict :=
  if k < kMax && fwdErr > tol then
    .continueFiner
  else if !walnutsReverseAccept revErrors tol then
    .reversibilityRejected
  else
    .accepted

/-! ### Proved WALNUTS Mathematical Invariants -/

theorem walnutsCapHalvings_le_ten (m : Nat) : walnutsCapHalvings m ≤ 10 :=
  Nat.min_le_right m 10

theorem walnutsCapHalvings_le_self (m : Nat) : walnutsCapHalvings m ≤ m :=
  Nat.min_le_left m 10

theorem walnutsCapHalvings_idempotent (m : Nat) :
    walnutsCapHalvings (walnutsCapHalvings m) = walnutsCapHalvings m := by
  unfold walnutsCapHalvings
  omega

theorem walnutsDyadicSteps_bounds (k : Nat) :
    1 ≤ walnutsDyadicSteps k ∧ walnutsDyadicSteps k ≤ 2 ^ 31 := by
  unfold walnutsDyadicSteps
  have hlt : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hle : k % 32 ≤ 31 := Nat.le_of_lt_succ hlt
  refine ⟨?_, Nat.pow_le_pow_right (by decide) hle⟩
  exact Nat.one_le_pow (k % 32) 2 (by decide)

/-- On the valid Rust `u32` shift domain `k < 32`, `walnutsDyadicSteps k` equals `2 ^ k`
without wraparound (matching `1_u32 << k` without debug-shift panic). -/
theorem walnutsDyadicSteps_exact_of_lt (k : Nat) (hk : k < 32) :
    walnutsDyadicSteps k = 2 ^ k := by
  unfold walnutsDyadicSteps
  rw [Nat.mod_eq_of_lt hk]

theorem walnutsDyadicSteps_capped_bounds (m : Nat) :
    1 ≤ walnutsDyadicSteps (walnutsCapHalvings m) ∧
    walnutsDyadicSteps (walnutsCapHalvings m) ≤ 1024 := by
  unfold walnutsDyadicSteps
  have hcap : walnutsCapHalvings m ≤ 10 := walnutsCapHalvings_le_ten m
  have hmod : walnutsCapHalvings m % 32 = walnutsCapHalvings m :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  refine ⟨Nat.one_le_pow _ 2 (by decide), ?_⟩
  exact Nat.pow_le_pow_right (by decide) hcap

theorem foldInsideStep_stay_inside (inside belowLow aboveHigh : Bool)
    (hnotLow : belowLow = false) (hin : inside = true) :
    foldInsideStep inside belowLow aboveHigh = true := by
  subst hnotLow; subst hin
  simp [foldInsideStep]

theorem foldInsideStep_belowLow_resets (inside aboveHigh : Bool) :
    foldInsideStep inside true aboveHigh = false := by
  simp [foldInsideStep]

theorem foldPeaksStep_increment_iff (peaks : Nat) (inside belowLow aboveHigh : Bool) :
    foldPeaksStep peaks inside belowLow aboveHigh = peaks + 1 ↔
      (belowLow = false ∧ inside = false ∧ aboveHigh = true) := by
  cases inside <;> cases belowLow <;> cases aboveHigh <;> simp [foldPeaksStep]

theorem foldPeaksStep_no_increment_iff (peaks : Nat) (inside belowLow aboveHigh : Bool) :
    foldPeaksStep peaks inside belowLow aboveHigh = peaks ↔
      ¬ (belowLow = false ∧ inside = false ∧ aboveHigh = true) := by
  cases inside <;> cases belowLow <;> cases aboveHigh <;> simp [foldPeaksStep]

theorem keepWalnuts_spec (enable alwaysInProd : Bool) (lateDiv nWarmup : Nat) :
    keepWalnuts enable alwaysInProd lateDiv nWarmup = true ↔
      (enable = true ∧ (alwaysInProd = true ∨ lateDiv > 0 ∨ nWarmup = 0)) := by
  unfold keepWalnuts
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc]

theorem walnutsEnergyGuard_iff (hStart hEnd : Int) (maxDh : Nat) :
    walnutsEnergyGuard hStart hEnd maxDh = true ↔ Int.natAbs (hEnd - hStart) ≤ maxDh := by
  unfold walnutsEnergyGuard
  simp [decide_eq_true_eq]

theorem walnutsEnergyGuard_symm (hStart hEnd : Int) (maxDh : Nat) :
    walnutsEnergyGuard hStart hEnd maxDh = walnutsEnergyGuard hEnd hStart maxDh := by
  unfold walnutsEnergyGuard
  have hneg : hEnd - hStart = -(hStart - hEnd) := by omega
  rw [hneg, Int.natAbs_neg]

theorem walnutsDeterministicStep_accepted_iff (k kMax fwdErr tol : Nat)
    (revErrors : List (Option Nat)) :
    walnutsDeterministicStep k kMax fwdErr tol revErrors = .accepted ↔
      (¬ (k < kMax ∧ fwdErr > tol) ∧
       ∀ e? ∈ revErrors, ∀ e, e? = some e → tol < e) := by
  unfold walnutsDeterministicStep walnutsReverseAccept
  by_cases hcont : (k < kMax && fwdErr > tol) = true
  · simp only [hcont, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcont
    constructor
    · intro h; cases h
    · intro h; exact (h.1 hcont).elim
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    have hnotCont : ¬ (k < kMax ∧ fwdErr > tol) := by
      intro h; apply hcont
      simp [h.1, h.2]
    cases hrev : (revErrors.all fun e? => match e? with | none => true | some e => !decide (e ≤ tol)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨_, hall⟩
        have htrue : (revErrors.all fun e? => match e? with | none => true | some e => !decide (e ≤ tol)) = true := by
          rw [List.all_eq_true]
          intro x hx
          cases x with
          | none => rfl
          | some e =>
            have hgt := hall (some e) hx e rfl
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            omega
        rw [htrue] at hrev
        cases hrev
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_iff]
      refine ⟨hnotCont, fun e? hmem e heq => ?_⟩
      have hx := List.all_eq_true.mp hrev e? hmem
      rw [heq] at hx
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx
      omega

/-! ## Part 2: `PassCerts` Exact-Normalization Admission Reference Checker -/

/-- Built-in distribution families supported by `audit_normalization_provenance`. -/
inductive CertDistFamily where
  | normal
  | halfNormal
  | cauchy
  | halfCauchy
  | studentT
  | halfStudentT
  | exponential
  | gamma
  | logNormal
  | beta
  | uniform
  deriving DecidableEq, Repr, Inhabited

def CertDistFamily.toWire : CertDistFamily → String
  | .normal => "Normal"
  | .halfNormal => "HalfNormal"
  | .cauchy => "Cauchy"
  | .halfCauchy => "HalfCauchy"
  | .studentT => "StudentT"
  | .halfStudentT => "HalfStudentT"
  | .exponential => "Exponential"
  | .gamma => "Gamma"
  | .logNormal => "LogNormal"
  | .beta => "Beta"
  | .uniform => "Uniform"

def CertDistFamily.ofWire? : String → Option CertDistFamily
  | "Normal" => some .normal
  | "HalfNormal" => some .halfNormal
  | "Cauchy" => some .cauchy
  | "HalfCauchy" => some .halfCauchy
  | "StudentT" => some .studentT
  | "HalfStudentT" => some .halfStudentT
  | "Exponential" => some .exponential
  | "Gamma" => some .gamma
  | "LogNormal" => some .logNormal
  | "Beta" => some .beta
  | "Uniform" => some .uniform
  | _ => none

/-- Variable support kinds audited by exact-normalization admission. -/
inductive CertSupportKind where
  | unconstrained
  | positive
  | unit
  | bounded
  deriving DecidableEq, Repr, Inhabited

def CertSupportKind.toWire : CertSupportKind → String
  | .unconstrained => "Unconstrained"
  | .positive => "Positive"
  | .unit => "Unit"
  | .bounded => "Bounded"

def CertSupportKind.ofWire? : String → Option CertSupportKind
  | "Unconstrained" => some .unconstrained
  | "Real" => some .unconstrained
  | "Positive" => some .positive
  | "Unit" => some .unit
  | "Bounded" => some .bounded
  | _ => none

/-- Factor modifiers audited by exact-normalization admission (`PassCerts.FactorModifier`). -/
inductive CertModifier where
  | none
  | trunc
  | cens
  | weight
  | mi
  deriving DecidableEq, Repr, Inhabited

def CertModifier.toWire : CertModifier → String
  | .none => "None"
  | .trunc => "Trunc"
  | .cens => "Cens"
  | .weight => "Weight"
  | .mi => "Mi"

def CertModifier.ofWire? : String → Option CertModifier
  | "None" => some .none
  | "Trunc" => some .trunc
  | "Cens" => some .cens
  | "Weight" => some .weight
  | "Mi" => some .mi
  | _ => none

/-- Exact family-to-support compatibility table mirroring `PassCerts.familyMatchesSupport`
and `audit_normalization_provenance`. In particular, `Normal` on `Positive` returns `false`. -/
def certFamilyMatchesSupport : CertDistFamily → CertSupportKind → Bool
  | .normal, .unconstrained => true
  | .cauchy, .unconstrained => true
  | .studentT, .unconstrained => true
  | .halfNormal, .positive => true
  | .halfCauchy, .positive => true
  | .halfStudentT, .positive => true
  | .exponential, .positive => true
  | .gamma, .positive => true
  | .logNormal, .positive => true
  | .beta, .unit => true
  -- `Uniform(a, b)` integrates to 1 over a declared `Bounded(lo, hi)` / `Unit` support
  -- only when `[a, b] ⊆ [lo, hi]` (with `a < b`). Because this checker does not carry
  -- endpoint parameters, reject unconditionally to stay aligned with `PassCerts.lean`
  -- and `crates/numenomics-passes/src/provenance.rs`.
  | _, _ => false

theorem certFamilyMatchesSupport_uniform_false (s : CertSupportKind) :
    certFamilyMatchesSupport .uniform s = false := by
  cases s <;> rfl

/-- Factor entry for exact-normalization admission differential checking, aligned 1-for-1
with shipped `PassCerts.lean` (`AdmittedExactNormalization`) and
`crates/numenomics-passes/src/provenance.rs` (`audit_normalization_provenance_impl`).
* `modifier`: ALL non-`None` modifiers (including `Trunc`, `Cens`, `Weight`, `Mi`) are
  rejected to match shipped `PassCerts.lean` and `provenance.rs`.
* `argsInDomain`: mirrors `prior_args_provably_in_domain` in `provenance.rs`. -/
inductive CertFactor where
  | priorDist (target : Nat) (family : CertDistFamily) (modifier : CertModifier)
      (argsInDomain : Bool) (parents : Array Nat)
  | rawPotential
  deriving DecidableEq, Repr, Inhabited

/-- Input specification for `checkExactNormAdmission`. -/
structure ExactNormCheckInput where
  varSupports : Array CertSupportKind
  factors : Array CertFactor
  deriving DecidableEq, Repr, Inhabited

/-- Count how many factors in `factors` are `priorDist` targeting variable `v`. -/
def countPriorsFor (factors : List CertFactor) (v : Nat) : Nat :=
  (factors.filter fun f =>
    match f with
    | .priorDist t _ _ _ _ => t == v
    | .rawPotential => false).length

/-- Check whether one factor has no modifier (`modifier = .none`), matching `PassCerts.lean`
(`no_modifiers`) and `provenance.rs` (`f.modifier.is_some()` rejection). -/
def factorNoModifier : CertFactor → Bool
  | .rawPotential => false
  | .priorDist _ _ .none _ _ => true
  | .priorDist _ _ _ _ _ => false

/-- Check whether one factor's distribution arguments are provably in domain
(mirroring `prior_args_provably_in_domain` in `provenance.rs`). -/
def factorArgsInDomain : CertFactor → Bool
  | .rawPotential => false
  | .priorDist _ _ _ inDom _ => inDom

/-- Check whether one factor matches its target variable's declared support unconditionally
(matching `PassCerts.familyMatchesSupport` and `prior_matches_declared_support`). -/
def factorSupportAdmitted (varSupports : Array CertSupportKind) : CertFactor → Bool
  | .rawPotential => false
  | .priorDist t fam _ _ _ =>
    match varSupports[t]? with
    | none => false
    | some sup => certFamilyMatchesSupport fam sup

/-- Check whether one factor respects strict topological DAG order (`∀ p ∈ parents, p < target`). -/
def factorDagAdmitted : CertFactor → Bool
  | .rawPotential => false
  | .priorDist t _ _ _ parents =>
    parents.toList.all fun p => decide (p < t)

/-- Declarative mathematical specification (`Prop`) of exact-normalization admission aligned
with `NumenomicsPPL.AdmittedExactNormalization` (`PassCerts.lean`) and
`audit_normalization_provenance_impl` (`crates/numenomics-passes/src/provenance.rs`):
1. `no_raw_potentials`: no `RawPotential` factors.
2. `no_modifiers`: every `priorDist` has `modifier = .none` (rejects `Trunc`, `Cens`, `Weight`, `Mi`).
3. `args_in_domain`: every `priorDist` has `argsInDomain = true`.
4. `targets_in_range` & `unique_prior_per_var`: full variable coverage (every variable has
   exactly one prior factor; no missing or duplicate priors).
5. `family_matches_support`: every `priorDist` family matches its target's declared support.
6. `dag_topological_order`: strict DAG order `p < target` for every parent `p`. -/
structure ExactNormAdmissible (input : ExactNormCheckInput) : Prop where
  no_raw_potentials :
    ∀ f ∈ input.factors.toList, f ≠ .rawPotential
  no_modifiers :
    ∀ t fam mod inDom parents,
      CertFactor.priorDist t fam mod inDom parents ∈ input.factors.toList →
      mod = .none
  args_in_domain :
    ∀ t fam mod inDom parents,
      CertFactor.priorDist t fam mod inDom parents ∈ input.factors.toList →
      inDom = true
  targets_in_range :
    ∀ t fam mod inDom parents,
      CertFactor.priorDist t fam mod inDom parents ∈ input.factors.toList →
      t < input.varSupports.size
  unique_prior_per_var :
    ∀ v, v < input.varSupports.size → countPriorsFor input.factors.toList v = 1
  family_matches_support :
    ∀ t fam mod inDom parents,
      CertFactor.priorDist t fam mod inDom parents ∈ input.factors.toList →
      ∀ (ht : t < input.varSupports.size),
        certFamilyMatchesSupport fam (input.varSupports[t]'ht) = true
  dag_topological_order :
    ∀ t fam mod inDom parents,
      CertFactor.priorDist t fam mod inDom parents ∈ input.factors.toList →
      ∀ p ∈ parents.toList, p < t

/-- Executable exact-normalization admission checker (`checkExactNormAdmission`). -/
def checkExactNormAdmission (input : ExactNormCheckInput) : Except String Unit :=
  let facs := input.factors.toList
  if !facs.all (fun f => f != .rawPotential) then
    .error "RAW_POTENTIAL_REJECTED: raw potential factors are not guaranteed normalized"
  else if !facs.all factorNoModifier then
    .error "MODIFIER_REJECTED: current PassCerts and audit_normalization_provenance reject all factor modifiers (modifier must be None)"
  else if !facs.all factorArgsInDomain then
    .error "ARGS_OUT_OF_DOMAIN: factor distribution arguments are not provably in domain"
  else if !facs.all (fun f => match f with | .priorDist t _ _ _ _ => decide (t < input.varSupports.size) | .rawPotential => false) then
    .error "TARGET_OUT_OF_RANGE: factor target index >= var_supports.size"
  else if !(List.range input.varSupports.size).all (fun v => countPriorsFor facs v == 1) then
    .error "UNIQUE_PRIOR_VIOLATION: every variable must have exactly one prior factor (no missing or duplicate priors)"
  else if !facs.all (factorSupportAdmitted input.varSupports) then
    .error "SUPPORT_MISMATCH_REJECTED: distribution family does not match declared variable support"
  else if !facs.all factorDagAdmitted then
    .error "DAG_ORDER_VIOLATION: factor parent reference violates strict topological order (cycle or forward reference)"
  else
    .ok ()

/-- **Exact Decision Soundness Theorem (`checkExactNormAdmission_sound`):**
`checkExactNormAdmission input = .ok () ↔ ExactNormAdmissible input`! -/
theorem checkExactNormAdmission_sound (input : ExactNormCheckInput) :
    checkExactNormAdmission input = .ok () ↔ ExactNormAdmissible input := by
  unfold checkExactNormAdmission
  dsimp only
  constructor
  · intro h
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    split at h; · cases h
    rename_i h3
    split at h; · cases h
    rename_i h4
    split at h; · cases h
    rename_i h5
    split at h; · cases h
    rename_i h6
    split at h; · cases h
    rename_i h7
    have hb1 : input.factors.toList.all (fun f => f != .rawPotential) = true := by simpa using h1
    have hb2 : input.factors.toList.all factorNoModifier = true := by simpa using h2
    have hb3 : input.factors.toList.all factorArgsInDomain = true := by simpa using h3
    have hb4 : input.factors.toList.all (fun f => match f with | .priorDist t _ _ _ _ => decide (t < input.varSupports.size) | .rawPotential => false) = true := by simpa using h4
    have hb5 : (List.range input.varSupports.size).all (fun v => countPriorsFor input.factors.toList v == 1) = true := by simpa using h5
    have hb6 : input.factors.toList.all (factorSupportAdmitted input.varSupports) = true := by simpa using h6
    have hb7 : input.factors.toList.all factorDagAdmitted = true := by simpa using h7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have := List.all_eq_true.mp hb1 f hf
      simpa [bne_iff_ne] using this
    · intro t fam mod inDom parents hf
      have hm := List.all_eq_true.mp hb2 _ hf
      cases mod with
      | none => rfl
      | trunc | cens | weight | mi => simp [factorNoModifier] at hm
    · intro t fam mod inDom parents hf
      exact List.all_eq_true.mp hb3 _ hf
    · intro t fam mod inDom parents hf
      have hr := List.all_eq_true.mp hb4 _ hf
      simpa [decide_eq_true_eq] using hr
    · intro v hv
      have hmem : v ∈ List.range input.varSupports.size := List.mem_range.mpr hv
      have hc := List.all_eq_true.mp hb5 v hmem
      exact beq_iff_eq.mp hc
    · intro t fam mod inDom parents hf ht
      have hs := List.all_eq_true.mp hb6 _ hf
      dsimp only [factorSupportAdmitted] at hs
      rw [Array.getElem?_eq_getElem ht] at hs
      exact hs
    · intro t fam mod inDom parents hf p hp
      have hd := List.all_eq_true.mp hb7 _ hf
      unfold factorDagAdmitted at hd
      have hp' := List.all_eq_true.mp hd p hp
      simpa [decide_eq_true_eq] using hp'
  · intro hadm
    have hb1 : input.factors.toList.all (fun f => f != .rawPotential) = true := by
      rw [List.all_eq_true]
      intro f hf
      simpa [bne_iff_ne] using hadm.no_raw_potentials f hf
    have hb2 : input.factors.toList.all factorNoModifier = true := by
      rw [List.all_eq_true]
      intro f hf
      cases f with
      | rawPotential => exact (hadm.no_raw_potentials .rawPotential hf rfl).elim
      | priorDist t fam mod inDom parents =>
        rw [hadm.no_modifiers t fam mod inDom parents hf]
        rfl
    have hb3 : input.factors.toList.all factorArgsInDomain = true := by
      rw [List.all_eq_true]
      intro f hf
      cases f with
      | rawPotential => exact (hadm.no_raw_potentials .rawPotential hf rfl).elim
      | priorDist t fam mod inDom parents =>
        exact hadm.args_in_domain t fam mod inDom parents hf
    have hb4 : input.factors.toList.all (fun f => match f with | .priorDist t _ _ _ _ => decide (t < input.varSupports.size) | .rawPotential => false) = true := by
      rw [List.all_eq_true]
      intro f hf
      cases f with
      | rawPotential => exact (hadm.no_raw_potentials .rawPotential hf rfl).elim
      | priorDist t fam mod inDom parents =>
        simpa [decide_eq_true_eq] using hadm.targets_in_range t fam mod inDom parents hf
    have hb5 : (List.range input.varSupports.size).all (fun v => countPriorsFor input.factors.toList v == 1) = true := by
      rw [List.all_eq_true]
      intro v hv
      exact beq_iff_eq.mpr (hadm.unique_prior_per_var v (List.mem_range.mp hv))
    have hb6 : input.factors.toList.all (factorSupportAdmitted input.varSupports) = true := by
      rw [List.all_eq_true]
      intro f hf
      cases f with
      | rawPotential => exact (hadm.no_raw_potentials .rawPotential hf rfl).elim
      | priorDist t fam mod inDom parents =>
        have ht := hadm.targets_in_range t fam mod inDom parents hf
        dsimp only [factorSupportAdmitted]
        rw [Array.getElem?_eq_getElem ht]
        exact hadm.family_matches_support t fam mod inDom parents hf ht
    have hb7 : input.factors.toList.all factorDagAdmitted = true := by
      rw [List.all_eq_true]
      intro f hf
      cases f with
      | rawPotential => exact (hadm.no_raw_potentials .rawPotential hf rfl).elim
      | priorDist t fam mod inDom parents =>
        unfold factorDagAdmitted
        rw [List.all_eq_true]
        intro p hp
        simpa [decide_eq_true_eq] using hadm.dag_topological_order t fam mod inDom parents hf p hp
    simp [hb1, hb2, hb3, hb4, hb5, hb6, hb7]

/-! ### Kernel-Verified `ExactNormCheckInput` Acceptance & Rejection Witnesses -/

def certAdmittedHierarchical : ExactNormCheckInput where
  varSupports := #[.positive, .unconstrained]
  factors := #[
    .priorDist 0 .halfNormal .none true #[],
    .priorDist 1 .normal .none true #[0]
  ]

def certTruncModifierRejected : ExactNormCheckInput where
  varSupports := #[.positive]
  factors := #[.priorDist 0 .normal .trunc true #[]]

def certArgsOutOfDomainRejected : ExactNormCheckInput where
  varSupports := #[.unconstrained]
  factors := #[.priorDist 0 .normal .none false #[]]

def certRawPotentialRejected : ExactNormCheckInput where
  varSupports := #[.unconstrained]
  factors := #[.priorDist 0 .normal .none true #[], .rawPotential]

def certDuplicatePriorRejected : ExactNormCheckInput where
  varSupports := #[.unconstrained]
  factors := #[
    .priorDist 0 .normal .none true #[],
    .priorDist 0 .normal .none true #[]
  ]

def certNormalOnPositiveRejected : ExactNormCheckInput where
  varSupports := #[.positive]
  factors := #[.priorDist 0 .normal .none true #[]]

def certCyclicDagRejected : ExactNormCheckInput where
  varSupports := #[.unconstrained, .unconstrained]
  factors := #[
    .priorDist 0 .normal .none true #[1],
    .priorDist 1 .normal .none true #[0]
  ]

theorem cert_admitted_hierarchical_ok :
    checkExactNormAdmission certAdmittedHierarchical = .ok () := rfl

theorem cert_trunc_modifier_rejected :
    (checkExactNormAdmission certTruncModifierRejected).isOk = false := by decide

theorem cert_args_out_of_domain_rejected :
    (checkExactNormAdmission certArgsOutOfDomainRejected).isOk = false := by decide

theorem cert_raw_potential_rejected :
    (checkExactNormAdmission certRawPotentialRejected).isOk = false := by decide

theorem cert_duplicate_prior_rejected :
    (checkExactNormAdmission certDuplicatePriorRejected).isOk = false := by decide

theorem cert_normal_on_positive_rejected :
    (checkExactNormAdmission certNormalOnPositiveRejected).isOk = false := by decide

theorem cert_cyclic_dag_rejected :
    (checkExactNormAdmission certCyclicDagRejected).isOk = false := by decide

/-! ## Part 3: `v0.10.0` Structural Rewrite Admission Reference Checkers -/

/-! ### 3.1 Non-Gaussian Conjugacy (`checkConjugateCollapse`) -/

/-- Supported non-Gaussian conjugate prior/likelihood pairs for exact marginalization
and conditional posterior redraw. -/
inductive ConjugatePair where
  | betaBinomial
  | gammaPoisson
  | dirichletMultinomial
  deriving DecidableEq, Repr, Inhabited

def ConjugatePair.toWire : ConjugatePair → String
  | .betaBinomial => "BetaBinomial"
  | .gammaPoisson => "GammaPoisson"
  | .dirichletMultinomial => "DirichletMultinomial"

def ConjugatePair.ofWire? : String → Option ConjugatePair
  | "BetaBinomial" => some .betaBinomial
  | "GammaPoisson" => some .gammaPoisson
  | "DirichletMultinomial" => some .dirichletMultinomial
  | _ => none

/-- Exact conditional posterior redraw family corresponding to a collapsed conjugate pair. -/
inductive RedrawFamily where
  | beta
  | gamma
  | dirichlet
  deriving DecidableEq, Repr, Inhabited

def RedrawFamily.toWire : RedrawFamily → String
  | .beta => "Beta"
  | .gamma => "Gamma"
  | .dirichlet => "Dirichlet"

def RedrawFamily.ofWire? : String → Option RedrawFamily
  | "Beta" => some .beta
  | "Gamma" => some .gamma
  | "Dirichlet" => some .dirichlet
  | _ => none

/-- Canonical posterior redraw family for each supported conjugate pair. -/
def ConjugatePair.redrawFamily : ConjugatePair → RedrawFamily
  | .betaBinomial => .beta
  | .gammaPoisson => .gamma
  | .dirichletMultinomial => .dirichlet

/-- Executable dimension compatibility check for a conjugate pair given `groupCount ≥ 1`:
* Scalar pairs (`BetaBinomial`, `GammaPoisson`): `latentDim = groupCount`.
* Simplex pair (`DirichletMultinomial`): `latentDim = groupCount * k` for some `k ≥ 2`. -/
def ConjugatePair.validDimBool (pair : ConjugatePair) (groupCount latentDim : Nat) : Bool :=
  match pair with
  | .betaBinomial | .gammaPoisson => decide (latentDim = groupCount)
  | .dirichletMultinomial =>
      decide (latentDim % groupCount = 0) && decide (2 * groupCount ≤ latentDim)

/-- Declarative dimension compatibility predicate for a conjugate pair. -/
def ConjugatePair.ValidDim (pair : ConjugatePair) (groupCount latentDim : Nat) : Prop :=
  match pair with
  | .betaBinomial | .gammaPoisson => latentDim = groupCount
  | .dirichletMultinomial => ∃ k : Nat, 2 ≤ k ∧ latentDim = groupCount * k

theorem conjugatePair_validDimBool_iff (pair : ConjugatePair) (groupCount latentDim : Nat)
    (hg : 1 ≤ groupCount) :
    pair.validDimBool groupCount latentDim = true ↔ pair.ValidDim groupCount latentDim := by
  cases pair with
  | betaBinomial | gammaPoisson =>
    simp [ConjugatePair.validDimBool, ConjugatePair.ValidDim]
  | dirichletMultinomial =>
    simp only [ConjugatePair.validDimBool, ConjugatePair.ValidDim, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · intro ⟨hmod, hge⟩
      have hdiv : groupCount * (latentDim / groupCount) = latentDim := by
        have hdm := Nat.div_add_mod latentDim groupCount
        omega
      refine ⟨latentDim / groupCount, ?_, hdiv.symm⟩
      have hmul : groupCount * 2 ≤ groupCount * (latentDim / groupCount) := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · intro ⟨k, hk, heq⟩
      subst heq
      constructor
      · exact Nat.mul_mod_right groupCount k
      · have hmul : groupCount * 2 ≤ groupCount * k := Nat.mul_le_mul_left groupCount hk
        omega

/-- Input specification for `checkConjugateCollapse`. -/
structure ConjugateCollapseInput where
  pair : ConjugatePair
  groupCount : Nat
  latentDim : Nat
  hasFactorModifiers : Bool
  isolatedFiber : Bool
  hyperparamsPositive : Bool
  obsInDomain : Bool
  supportBoundsRefLatent : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Verdict returned by `checkConjugateCollapse`. -/
structure ConjugateCollapseResult where
  admitted : Bool
  collapsedDim : Nat
  redraw : Option RedrawFamily
  deriving DecidableEq, Repr, Inhabited

/-- Declarative mathematical specification (`Prop`) of non-Gaussian conjugate collapse admission. -/
structure ConjugateCollapseAdmissible (input : ConjugateCollapseInput) : Prop where
  group_count_pos : 1 ≤ input.groupCount
  dim_valid : input.pair.ValidDim input.groupCount input.latentDim
  no_factor_modifiers : input.hasFactorModifiers = false
  isolated_fiber : input.isolatedFiber = true
  hyperparams_positive : input.hyperparamsPositive = true
  obs_in_domain : input.obsInDomain = true
  no_support_bound_ref : input.supportBoundsRefLatent = false

/-- Executable non-Gaussian conjugate collapse admission reference checker. -/
def checkConjugateCollapse (input : ConjugateCollapseInput) : ConjugateCollapseResult :=
  let admitted :=
    decide (1 ≤ input.groupCount) &&
    input.pair.validDimBool input.groupCount input.latentDim &&
    !input.hasFactorModifiers &&
    input.isolatedFiber &&
    input.hyperparamsPositive &&
    input.obsInDomain &&
    !input.supportBoundsRefLatent
  if admitted then
    { admitted := true, collapsedDim := input.latentDim, redraw := some input.pair.redrawFamily }
  else
    { admitted := false, collapsedDim := 0, redraw := none }

theorem checkConjugateCollapse_admitted_iff (input : ConjugateCollapseInput) :
    (checkConjugateCollapse input).admitted = true ↔ ConjugateCollapseAdmissible input := by
  unfold checkConjugateCollapse
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hg, hdim⟩, hmod⟩, hiso⟩, hhyp⟩, hobs⟩, hsup⟩
    have hdimProp := (conjugatePair_validDimBool_iff input.pair input.groupCount input.latentDim hg).mp hdim
    exact ⟨fun _ => ⟨hg, hdimProp, hmod, hiso, hhyp, hobs, hsup⟩, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hfalse; cases hfalse
    · intro hadm
      exfalso
      apply h
      have hdimBool :=
        (conjugatePair_validDimBool_iff input.pair input.groupCount input.latentDim hadm.group_count_pos).mpr
          hadm.dim_valid
      simp [hadm.group_count_pos, hdimBool, hadm.no_factor_modifiers, hadm.isolated_fiber,
        hadm.hyperparams_positive, hadm.obs_in_domain, hadm.no_support_bound_ref]

theorem checkConjugateCollapse_admitted_outputs (input : ConjugateCollapseInput)
    (h : (checkConjugateCollapse input).admitted = true) :
    (checkConjugateCollapse input).collapsedDim = input.latentDim ∧
    (checkConjugateCollapse input).redraw = some input.pair.redrawFamily := by
  unfold checkConjugateCollapse at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hcond
    simp [hcond]
  · cases h

theorem checkConjugateCollapse_rejected_outputs (input : ConjugateCollapseInput)
    (h : (checkConjugateCollapse input).admitted = false) :
    (checkConjugateCollapse input).collapsedDim = 0 ∧
    (checkConjugateCollapse input).redraw = none := by
  unfold checkConjugateCollapse at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hcond
    simp [hcond]

theorem checkConjugateCollapse_redraw_iff (input : ConjugateCollapseInput) (fam : RedrawFamily) :
    (checkConjugateCollapse input).redraw = some fam ↔
      ((checkConjugateCollapse input).admitted = true ∧ fam = input.pair.redrawFamily) := by
  unfold checkConjugateCollapse
  dsimp only
  split
  · simp [eq_comm]
  · simp

theorem conjugatePair_redrawFamily_spec :
    ConjugatePair.betaBinomial.redrawFamily = .beta ∧
    ConjugatePair.gammaPoisson.redrawFamily = .gamma ∧
    ConjugatePair.dirichletMultinomial.redrawFamily = .dirichlet :=
  ⟨rfl, rfl, rfl⟩

/-! ### 3.2 Thin-QR Orthogonalization (`checkThinQr`) -/

/-- Input specification for `checkThinQr`. -/
structure ThinQrInput where
  nObs : Nat
  nPred : Nat
  dataOnlyDesign : Bool
  rNonsingular : Bool
  linearPredictorOnly : Bool
  scaledStanQr : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Executable Thin-QR orthogonalization admission reference checker. -/
def checkThinQr (input : ThinQrInput) : Bool :=
  decide (1 ≤ input.nPred) &&
  decide (input.nPred ≤ input.nObs) &&
  input.dataOnlyDesign &&
  input.rNonsingular &&
  input.linearPredictorOnly &&
  (!input.scaledStanQr || decide (2 ≤ input.nObs))

theorem checkThinQr_admitted_iff (input : ThinQrInput) :
    checkThinQr input = true ↔
      (1 ≤ input.nPred ∧
       input.nPred ≤ input.nObs ∧
       input.dataOnlyDesign = true ∧
       input.rNonsingular = true ∧
       input.linearPredictorOnly = true ∧
       (input.scaledStanQr = false ∨ 2 ≤ input.nObs)) := by
  unfold checkThinQr
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem checkThinQr_scaled_requires_two_obs (input : ThinQrInput)
    (hadm : checkThinQr input = true) (hscaled : input.scaledStanQr = true) :
    2 ≤ input.nObs := by
  have h := (checkThinQr_admitted_iff input).mp hadm
  rcases h.2.2.2.2.2 with hfalse | hge
  · rw [hscaled] at hfalse; cases hfalse
  · exact hge

/-! ### 3.3 Helmert Intercept-Mean Collapse (`checkHelmertCollapse`) -/

/-- Input specification for `checkHelmertCollapse`. -/
structure HelmertCollapseInput where
  nGroups : Nat
  gaussianInterceptPrior : Bool
  gaussianGroupPrior : Bool
  additiveWithIntercept : Bool
  isolatedFromOtherFactors : Bool
  supportBoundsRefGroup : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Verdict returned by `checkHelmertCollapse`. -/
structure HelmertCollapseResult where
  admitted : Bool
  reducedDim : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Executable Helmert intercept-mean collapse admission reference checker. -/
def checkHelmertCollapse (input : HelmertCollapseInput) : HelmertCollapseResult :=
  let admitted :=
    decide (2 ≤ input.nGroups) &&
    input.gaussianInterceptPrior &&
    input.gaussianGroupPrior &&
    input.additiveWithIntercept &&
    input.isolatedFromOtherFactors &&
    !input.supportBoundsRefGroup
  { admitted, reducedDim := if admitted then input.nGroups - 1 else input.nGroups }

theorem checkHelmertCollapse_admitted_iff (input : HelmertCollapseInput) :
    (checkHelmertCollapse input).admitted = true ↔
      (2 ≤ input.nGroups ∧
       input.gaussianInterceptPrior = true ∧
       input.gaussianGroupPrior = true ∧
       input.additiveWithIntercept = true ∧
       input.isolatedFromOtherFactors = true ∧
       input.supportBoundsRefGroup = false) := by
  unfold checkHelmertCollapse
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkHelmertCollapse_dim_reduction (input : HelmertCollapseInput)
    (h : (checkHelmertCollapse input).admitted = true) :
    (checkHelmertCollapse input).reducedDim + 1 = input.nGroups := by
  have hge : 2 ≤ input.nGroups := ((checkHelmertCollapse_admitted_iff input).mp h).1
  unfold checkHelmertCollapse at h ⊢
  dsimp only at h ⊢
  rw [h]
  simp only [↓reduceIte]
  omega

theorem checkHelmertCollapse_rejected_preserves_dim (input : HelmertCollapseInput)
    (h : (checkHelmertCollapse input).admitted = false) :
    (checkHelmertCollapse input).reducedDim = input.nGroups := by
  unfold checkHelmertCollapse at h ⊢
  dsimp only at h ⊢
  rw [h]
  rfl

/-! ### 3.4 Data-Informed Partial Centering (`checkPartialCentering`) -/

/-- Input specification for `checkPartialCentering` using exact rational scaling
`α = alphaNum / alphaDen ∈ [0, 1]` (`0 < alphaDen ∧ alphaNum ≤ alphaDen`). -/
structure PartialCenteringInput where
  alphaNum : Nat
  alphaDen : Nat
  gaussianParent : Bool
  scalePositive : Bool
  supportBoundsRefVar : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Executable partial-centering admission reference checker. -/
def checkPartialCentering (input : PartialCenteringInput) : Bool :=
  decide (0 < input.alphaDen) &&
  decide (input.alphaNum ≤ input.alphaDen) &&
  input.gaussianParent &&
  input.scalePositive &&
  !input.supportBoundsRefVar

theorem checkPartialCentering_admitted_iff (input : PartialCenteringInput) :
    checkPartialCentering input = true ↔
      (0 < input.alphaDen ∧
       input.alphaNum ≤ input.alphaDen ∧
       input.gaussianParent = true ∧
       input.scalePositive = true ∧
       input.supportBoundsRefVar = false) := by
  unfold checkPartialCentering
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Endpoint lemma: pure centered parameterization (`α = 0 / d`, `d > 0`) is admitted whenever
the structural preconditions hold. -/
theorem checkPartialCentering_centered_endpoint (alphaDen : Nat) (hden : 0 < alphaDen) :
    checkPartialCentering {
      alphaNum := 0, alphaDen := alphaDen,
      gaussianParent := true, scalePositive := true, supportBoundsRefVar := false
    } = true := by
  rw [checkPartialCentering_admitted_iff]
  exact ⟨hden, Nat.zero_le alphaDen, rfl, rfl, rfl⟩

/-- Endpoint lemma: pure non-centered parameterization (`α = d / d = 1`, `d > 0`) is admitted
whenever the structural preconditions hold. -/
theorem checkPartialCentering_noncentered_endpoint (alphaDen : Nat) (hden : 0 < alphaDen) :
    checkPartialCentering {
      alphaNum := alphaDen, alphaDen := alphaDen,
      gaussianParent := true, scalePositive := true, supportBoundsRefVar := false
    } = true := by
  rw [checkPartialCentering_admitted_iff]
  exact ⟨hden, Nat.le_refl alphaDen, rfl, rfl, rfl⟩

theorem checkPartialCentering_zero_den_rejected (input : PartialCenteringInput)
    (hden : input.alphaDen = 0) :
    checkPartialCentering input = false := by
  cases h : checkPartialCentering input with
  | false => rfl
  | true =>
    have hpos := ((checkPartialCentering_admitted_iff input).mp h).1
    omega

theorem checkPartialCentering_gt_one_rejected (input : PartialCenteringInput)
    (hgt : input.alphaDen < input.alphaNum) :
    checkPartialCentering input = false := by
  cases h : checkPartialCentering input with
  | false => rfl
  | true =>
    have hle := ((checkPartialCentering_admitted_iff input).mp h).2.1
    omega

/-! ### 3.5 Kronecker 2D GP & Extended Dense GP Kernels (`checkKroneckerGp`) -/

/-- Supported dense and Kronecker-factorized GP covariance kernels in `v0.10.0`. -/
inductive GpKernelKind where
  | rbf
  | periodic
  | matern12
  | matern32
  | matern52
  deriving DecidableEq, Repr, Inhabited

def GpKernelKind.toWire : GpKernelKind → String
  | .rbf => "Rbf"
  | .periodic => "Periodic"
  | .matern12 => "Matern12"
  | .matern32 => "Matern32"
  | .matern52 => "Matern52"

def GpKernelKind.ofWire? : String → Option GpKernelKind
  | "Rbf" => some .rbf
  | "Periodic" => some .periodic
  | "Matern12" => some .matern12
  | "Matern32" => some .matern32
  | "Matern52" => some .matern52
  | _ => none

/-- Input specification for `checkKroneckerGp`. -/
structure KroneckerGpInput where
  n1 : Nat
  n2 : Nat
  totalObs : Nat
  kernel1 : GpKernelKind
  kernel2 : GpKernelKind
  hyperparamsPositive : Bool
  noisePositive : Bool
  periodPositive1 : Bool
  periodPositive2 : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Executable Kronecker 2D GP admission reference checker. -/
def checkKroneckerGp (input : KroneckerGpInput) : Bool :=
  decide (1 ≤ input.n1) &&
  decide (1 ≤ input.n2) &&
  decide (input.totalObs = input.n1 * input.n2) &&
  input.hyperparamsPositive &&
  input.noisePositive &&
  (input.kernel1 != .periodic || input.periodPositive1) &&
  (input.kernel2 != .periodic || input.periodPositive2)

theorem checkKroneckerGp_admitted_iff (input : KroneckerGpInput) :
    checkKroneckerGp input = true ↔
      (1 ≤ input.n1 ∧
       1 ≤ input.n2 ∧
       input.totalObs = input.n1 * input.n2 ∧
       input.hyperparamsPositive = true ∧
       input.noisePositive = true ∧
       (input.kernel1 ≠ .periodic ∨ input.periodPositive1 = true) ∧
       (input.kernel2 ≠ .periodic ∨ input.periodPositive2 = true)) := by
  unfold checkKroneckerGp
  simp [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]

/-! ## Part 4: `v0.10.0` Sampler Gate Reference Checkers -/

/-! ### 4.1 `ESS + ASIS` Warmup-Only Sharpness Gate (`selectEssAsisOrWalnuts`) -/

/-- Sampler kernel chosen by the warmup-only `ESS + ASIS` sharpness gate. -/
inductive SelectedKernel where
  | essAsis
  | adaptiveWalnuts
  deriving DecidableEq, Repr, Inhabited

def SelectedKernel.toWire : SelectedKernel → String
  | .essAsis => "EssAsis"
  | .adaptiveWalnuts => "AdaptiveWalnuts"

def SelectedKernel.ofWire? : String → Option SelectedKernel
  | "EssAsis" => some .essAsis
  | "AdaptiveWalnuts" => some .adaptiveWalnuts
  | _ => none

/-- Exact rational-scaled sharpness threshold (`7500 / 1000 = 7.5` mean likelihood evaluations per
ESS step) for warmup-only `ESS + ASIS` routing. -/
def essAsisSharpnessThresholdX1000 : Nat := 7500

/-- Input specification for `selectEssAsisOrWalnuts`. -/
structure EssAsisGateInput where
  decidedInWarmup : Bool
  eligibleGaussianPrior : Bool
  meanFLikEvalsX1000 : Nat
  asisEnabled : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Warmup-only sharpness gate selecting `ESS + ASIS` iff all eligibility criteria and the
exact `mean_f_lik_evals_x1000 ≤ 7500` bound hold; otherwise fails closed to `AdaptiveWalnuts`. -/
def selectEssAsisOrWalnuts (input : EssAsisGateInput) : SelectedKernel :=
  if input.decidedInWarmup &&
     input.eligibleGaussianPrior &&
     input.asisEnabled &&
     decide (input.meanFLikEvalsX1000 ≤ essAsisSharpnessThresholdX1000) then
    .essAsis
  else
    .adaptiveWalnuts

theorem selectEssAsisOrWalnuts_eq_essAsis_iff (input : EssAsisGateInput) :
    selectEssAsisOrWalnuts input = .essAsis ↔
      (input.decidedInWarmup = true ∧
       input.eligibleGaussianPrior = true ∧
       input.asisEnabled = true ∧
       input.meanFLikEvalsX1000 ≤ essAsisSharpnessThresholdX1000) := by
  unfold selectEssAsisOrWalnuts
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hw, hel⟩, ha⟩, hle⟩
    exact ⟨fun _ => ⟨hw, hel, ha, hle⟩, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hne; cases hne
    · intro ⟨hw, hel, ha, hle⟩
      exfalso
      apply h
      simp [hw, hel, ha, hle]

/-- Production fail-closed guarantee: once warmup ends (`decidedInWarmup = false`), the gate
never switches into `ESS + ASIS` and always fails closed to `AdaptiveWalnuts`. -/
theorem selectEssAsisOrWalnuts_fail_closed_production (input : EssAsisGateInput)
    (hprod : input.decidedInWarmup = false) :
    selectEssAsisOrWalnuts input = .adaptiveWalnuts := by
  unfold selectEssAsisOrWalnuts
  simp [hprod]

theorem selectEssAsisOrWalnuts_above_threshold_fallback (input : EssAsisGateInput)
    (hsharp : essAsisSharpnessThresholdX1000 < input.meanFLikEvalsX1000) :
    selectEssAsisOrWalnuts input = .adaptiveWalnuts := by
  unfold selectEssAsisOrWalnuts
  have hnotle : ¬ (input.meanFLikEvalsX1000 ≤ essAsisSharpnessThresholdX1000) := by omega
  simp [hnotle]

/-! ### 4.2 `OmelyanMn2` Production Gate (`checkOmelyanMn2Gate`) -/

/-- Input specification for `checkOmelyanMn2Gate`. -/
structure OmelyanMn2GateInput where
  frozenInProduction : Bool
  symmetricDhGuard : Bool
  maxDhPositive : Bool
  numSteps : Nat
  stageWeightsSumUnity : Bool
  smoothTarget : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Executable `OmelyanMn2` palindromic/symplectic production gate reference checker. -/
def checkOmelyanMn2Gate (input : OmelyanMn2GateInput) : Bool :=
  input.frozenInProduction &&
  input.symmetricDhGuard &&
  input.maxDhPositive &&
  decide (1 ≤ input.numSteps) &&
  input.stageWeightsSumUnity &&
  input.smoothTarget

theorem checkOmelyanMn2Gate_admitted_iff (input : OmelyanMn2GateInput) :
    checkOmelyanMn2Gate input = true ↔
      (input.frozenInProduction = true ∧
       input.symmetricDhGuard = true ∧
       input.maxDhPositive = true ∧
       1 ≤ input.numSteps ∧
       input.stageWeightsSumUnity = true ∧
       input.smoothTarget = true) := by
  unfold checkOmelyanMn2Gate
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkOmelyanMn2Gate_requires_frozen (input : OmelyanMn2GateInput)
    (hunfrozen : input.frozenInProduction = false) :
    checkOmelyanMn2Gate input = false := by
  unfold checkOmelyanMn2Gate
  simp [hunfrozen]

/-! ### 4.3 `v0.11.0` Adaptive-Horizon `target_ess` & `W=4` Lockstep Gate (`checkTargetEssGate`) -/

/-- Execution topology audited by the `v0.11.0` `target_ess` production gate. -/
inductive TargetEssTopology where
  | singleChainPerCore
  | lockstepW4Mams
  | gpuManyChain
  deriving DecidableEq, Repr, Inhabited

def TargetEssTopology.toWire : TargetEssTopology → String
  | .singleChainPerCore => "SingleChainPerCore"
  | .lockstepW4Mams => "LockstepW4Mams"
  | .gpuManyChain => "GpuManyChain"

def TargetEssTopology.ofWire? : String → Option TargetEssTopology
  | "SingleChainPerCore" => some .singleChainPerCore
  | "LockstepW4Mams" => some .lockstepW4Mams
  | "GpuManyChain" => some .gpuManyChain
  | _ => none

theorem TargetEssTopology.ofWire?_toWire (t : TargetEssTopology) :
    TargetEssTopology.ofWire? t.toWire = some t := by
  cases t <;> rfl

/-- Adaptive-horizon extension mode audited by `checkTargetEssGate`. -/
inductive TargetEssExtensionMode where
  | discardAndDouble
  | independentPilot
  | boundedGeometric
  deriving DecidableEq, Repr, Inhabited

def TargetEssExtensionMode.toWire : TargetEssExtensionMode → String
  | .discardAndDouble => "DiscardAndDouble"
  | .independentPilot => "IndependentPilot"
  | .boundedGeometric => "BoundedGeometric"

def TargetEssExtensionMode.ofWire? : String → Option TargetEssExtensionMode
  | "DiscardAndDouble" => some .discardAndDouble
  | "IndependentPilot" => some .independentPilot
  | "BoundedGeometric" => some .boundedGeometric
  | _ => none

theorem TargetEssExtensionMode.ofWire?_toWire (m : TargetEssExtensionMode) :
    TargetEssExtensionMode.ofWire? m.toWire = some m := by
  cases m <;> rfl

/-- Soundness receipt classification tag emitted by `checkTargetEssGate`:
`ZeroBiasPrecommitted` for `DiscardAndDouble | IndependentPilot`, and
`BoundedChunkExtension` for `BoundedGeometric`. -/
inductive TargetEssReceiptTag where
  | zeroBiasPrecommitted
  | boundedChunkExtension
  deriving DecidableEq, Repr, Inhabited

def TargetEssReceiptTag.toWire : TargetEssReceiptTag → String
  | .zeroBiasPrecommitted => "ZeroBiasPrecommitted"
  | .boundedChunkExtension => "BoundedChunkExtension"

def TargetEssReceiptTag.ofWire? : String → Option TargetEssReceiptTag
  | "ZeroBiasPrecommitted" => some .zeroBiasPrecommitted
  | "BoundedChunkExtension" => some .boundedChunkExtension
  | _ => none

theorem TargetEssReceiptTag.ofWire?_toWire (tag : TargetEssReceiptTag) :
    TargetEssReceiptTag.ofWire? tag.toWire = some tag := by
  cases tag <;> rfl

/-- Classify the optional-stopping soundness receipt tag from `extension_mode`. -/
def classifyTargetEssReceiptTag : TargetEssExtensionMode → TargetEssReceiptTag
  | .discardAndDouble => .zeroBiasPrecommitted
  | .independentPilot => .zeroBiasPrecommitted
  | .boundedGeometric => .boundedChunkExtension

theorem classifyTargetEssReceiptTag_zeroBias_iff (m : TargetEssExtensionMode) :
    classifyTargetEssReceiptTag m = .zeroBiasPrecommitted ↔
      (m = .discardAndDouble ∨ m = .independentPilot) := by
  cases m <;> simp [classifyTargetEssReceiptTag]

theorem classifyTargetEssReceiptTag_boundedGeometric :
    classifyTargetEssReceiptTag .boundedGeometric = .boundedChunkExtension := rfl

/-- Minimum required superchain count for each topology (`≥ 2` for `LockstepW4Mams`,
`≥ 1` otherwise). -/
def targetEssMinSuperchains : TargetEssTopology → Nat
  | .lockstepW4Mams => 2
  | .singleChainPerCore => 1
  | .gpuManyChain => 1

/-- Per-topology lane-count invariant (`== 4` for `LockstepW4Mams`, `== 1` for
`SingleChainPerCore`, `≥ 1` for `GpuManyChain`). -/
def targetEssLanesValid (topo : TargetEssTopology) (lanes : Nat) : Bool :=
  match topo with
  | .lockstepW4Mams => decide (lanes = 4)
  | .singleChainPerCore => decide (lanes = 1)
  | .gpuManyChain => decide (1 ≤ lanes)

theorem targetEssLanesValid_iff (topo : TargetEssTopology) (lanes : Nat) :
    targetEssLanesValid topo lanes = true ↔
      ((topo = .lockstepW4Mams → lanes = 4) ∧
       (topo = .singleChainPerCore → lanes = 1) ∧
       (topo = .gpuManyChain → 1 ≤ lanes)) := by
  cases topo <;> simp [targetEssLanesValid]

/-- Locked wire input specification for `checkTargetEssGate` (1-for-1 with `numenomics#392`). -/
structure TargetEssGateInput where
  topology : TargetEssTopology
  extensionMode : TargetEssExtensionMode
  targetEss : Nat
  topologyFrozenInWarmup : Bool
  metricFrozenInWarmup : Bool
  noMidChunkPeeking : Bool
  nMin : Nat
  nMax : Nat
  maxExtensions : Nat
  safetyX1000 : Nat
  nSuperchains : Nat
  lanesPerSuperchain : Nat
  rhatThresholdX1000 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Executable `v0.11.0` `target_ess` + `W=4` lockstep production gate reference checker. -/
def checkTargetEssGate (input : TargetEssGateInput) : Bool :=
  decide (100 ≤ input.targetEss) &&
  input.topologyFrozenInWarmup &&
  input.metricFrozenInWarmup &&
  input.noMidChunkPeeking &&
  decide (50 ≤ input.nMin) &&
  decide (input.nMin ≤ input.nMax) &&
  decide (input.maxExtensions ≤ 6) &&
  decide (1000 ≤ input.safetyX1000) &&
  decide (targetEssMinSuperchains input.topology ≤ input.nSuperchains) &&
  targetEssLanesValid input.topology input.lanesPerSuperchain &&
  decide (1000 < input.rhatThresholdX1000) &&
  decide (input.rhatThresholdX1000 ≤ 1050)

theorem checkTargetEssGate_admitted_iff (input : TargetEssGateInput) :
    checkTargetEssGate input = true ↔
      (100 ≤ input.targetEss ∧
       input.topologyFrozenInWarmup = true ∧
       input.metricFrozenInWarmup = true ∧
       input.noMidChunkPeeking = true ∧
       50 ≤ input.nMin ∧
       input.nMin ≤ input.nMax ∧
       input.maxExtensions ≤ 6 ∧
       1000 ≤ input.safetyX1000 ∧
       targetEssMinSuperchains input.topology ≤ input.nSuperchains ∧
       targetEssLanesValid input.topology input.lanesPerSuperchain = true ∧
       1000 < input.rhatThresholdX1000 ∧
       input.rhatThresholdX1000 ≤ 1050) := by
  unfold checkTargetEssGate
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkTargetEssGate_rejects_mid_chunk_peeking (input : TargetEssGateInput)
    (hpeek : input.noMidChunkPeeking = false) :
    checkTargetEssGate input = false := by
  unfold checkTargetEssGate
  simp [hpeek]

theorem checkTargetEssGate_rejects_unfrozen_topology (input : TargetEssGateInput)
    (hunfrozen : input.topologyFrozenInWarmup = false) :
    checkTargetEssGate input = false := by
  unfold checkTargetEssGate
  simp [hunfrozen]

theorem checkTargetEssGate_rejects_unfrozen_metric (input : TargetEssGateInput)
    (hunfrozen : input.metricFrozenInWarmup = false) :
    checkTargetEssGate input = false := by
  unfold checkTargetEssGate
  simp [hunfrozen]

theorem checkTargetEssGate_rejects_low_target_ess (input : TargetEssGateInput)
    (hlow : input.targetEss < 100) :
    checkTargetEssGate input = false := by
  unfold checkTargetEssGate
  have hnot : ¬ (100 ≤ input.targetEss) := by omega
  simp [hnot]

theorem checkTargetEssGate_rejects_w4_single_superchain (input : TargetEssGateInput)
    (htopo : input.topology = .lockstepW4Mams) (hsup : input.nSuperchains < 2) :
    checkTargetEssGate input = false := by
  cases h : checkTargetEssGate input with
  | false => rfl
  | true =>
    have hge := ((checkTargetEssGate_admitted_iff input).mp h).2.2.2.2.2.2.2.2.1
    rw [htopo] at hge
    simp [targetEssMinSuperchains] at hge
    omega

theorem checkTargetEssGate_rejects_w4_wrong_lanes (input : TargetEssGateInput)
    (htopo : input.topology = .lockstepW4Mams) (hlanes : input.lanesPerSuperchain ≠ 4) :
    checkTargetEssGate input = false := by
  cases h : checkTargetEssGate input with
  | false => rfl
  | true =>
    have hv := ((checkTargetEssGate_admitted_iff input).mp h).2.2.2.2.2.2.2.2.2.1
    rw [htopo] at hv
    simp [targetEssLanesValid] at hv
    exact (hlanes hv).elim

theorem checkTargetEssGate_rejects_rhat_out_of_range (input : TargetEssGateInput)
    (hbad : input.rhatThresholdX1000 ≤ 1000 ∨ 1050 < input.rhatThresholdX1000) :
    checkTargetEssGate input = false := by
  cases h : checkTargetEssGate input with
  | false => rfl
  | true =>
    have hr := ((checkTargetEssGate_admitted_iff input).mp h).2.2.2.2.2.2.2.2.2.2
    omega

theorem checkTargetEssGate_rejects_excess_extensions (input : TargetEssGateInput)
    (hexc : 6 < input.maxExtensions) :
    checkTargetEssGate input = false := by
  cases h : checkTargetEssGate input with
  | false => rfl
  | true =>
    have hle := ((checkTargetEssGate_admitted_iff input).mp h).2.2.2.2.2.2.1
    omega


end NumenomicsPlan.DiffRef
