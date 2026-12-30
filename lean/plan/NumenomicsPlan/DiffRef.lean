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
     `PassCerts.lean` and `native_cascade.rs` until `T1.3` lands in lockstep with
     `TruncCensSoundness.lean`), `args_in_domain`, `unique_prior_per_var`,
     `family_matches_support` (rejecting `Normal` on `Positive`), and `dag_topological_order`.

Zero Mathlib dependencies so `plan_validator` compiles and links in seconds; zero `sorry`,
strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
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
  | .uniform, .bounded => true
  | .uniform, .unit => true
  | _, _ => false

/-- Factor entry for exact-normalization admission differential checking, aligned 1-for-1
with shipped `PassCerts.lean` (`AdmittedExactNormalization`) and `native_cascade.rs`
(`audit_normalization_provenance_impl`).
* `modifier`: ALL non-`None` modifiers (including `Trunc`, `Cens`, `Weight`, `Mi`) are
  rejected to match shipped `PassCerts.lean` and `native_cascade.rs` (`v0.10.0` `T1.3` will
  extend truncation admission in lockstep with `TruncCensSoundness.lean` once shipped in Rust).
* `argsInDomain`: mirrors `prior_args_provably_in_domain` in `native_cascade.rs`. -/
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
(`no_modifiers`) and `native_cascade.rs` (`f.modifier.is_some()` rejection). -/
def factorNoModifier : CertFactor → Bool
  | .rawPotential => false
  | .priorDist _ _ .none _ _ => true
  | .priorDist _ _ _ _ _ => false

/-- Check whether one factor's distribution arguments are provably in domain
(mirroring `prior_args_provably_in_domain` in `native_cascade.rs`). -/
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

/-- Declarative mathematical specification (`Prop`) of exact-normalization admission matching
shipped `NumenomicsPPL.AdmittedExactNormalization` (`PassCerts.lean`) and
`audit_normalization_provenance_impl` (`native_cascade.rs`) 1-for-1:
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


end NumenomicsPlan.DiffRef
