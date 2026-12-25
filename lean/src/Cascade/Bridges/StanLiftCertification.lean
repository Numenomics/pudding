import Cascade.Certificates.CompiledDensityAuditV071
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stan White-Box Lifted-Density Certification & Strict Fallback Bridge

Formalizes the mathematical equivalence, probe-offset recovery, and strict fallback
safety invariants behind the Stan white-box lifted-density path (`stan_lift.rs`,
`v06/compiled_target.rs`, `v06/mod.rs` with `require_certified_lift = true`, and
`bindings/numenomics-r`):

1. **Constant Log-Density Offset Invariance**:
   - `softmaxProb_shift`: additive constant shifts `ℓ_C + c` leave the normalized
     posterior distribution identically unchanged.
   - `mhRatio_shift`: Metropolis–Hastings acceptance ratios are identically invariant
     under constant log-density shifts.
   - `hasFDerivAt_add_const_iff`: Fréchet derivatives (HMC / WALNUTS gradients) are
     identically invariant under constant log-density shifts.
   - `peeled_offset_invariant`: absorbing the affine pullback Jacobian `-log |det A|`
     into the additive offset preserves the exact normalized peeled posterior.
2. **Probe Offset Recovery & Median Breakdown Robustness**:
   - `probe_offset_exact`: when `ℓ_O = ℓ_C + c` on all probes, the sorted median
     recovers `c` exactly with zero residual.
   - `sorted_median_breakdown_robust`: for any `m ≥ 1`, if a strict majority
     (`m / 2 < G.card`) of probes satisfy `d_k ∈ [c - δ, c + δ]`, then the upper
     median `s[m / 2]` (matching Rust `offsets[offsets.len() / 2]`) lies in
     `[c - δ, c + δ]` regardless of arbitrary outliers in the remaining probes.
   - `shifted_residual_le_two_delta`: combining an offset error `≤ δ` with a point
     error `≤ δ` bounds the shifted residual by `2 δ`.
3. **Certified Lifted-Density Divergence Bounds**:
   - `lifted_logDensity_tv_le`, `lifted_logDensity_kl_le`,
     `lifted_logDensity_hellinger_le`, and `lifted_logDensity_exact_eq`:
     bridging additive-offset log-density agreement `|ℓ_O - (ℓ_C + c)| ≤ ε` to the
     sharp TV (`tanh(ε / 2)`), KL (`ε^2 / 2`), and Hellinger (`1 - sech(ε / 2)`)
     certificates of `Cascade.Certificates.CompiledDensityAuditV071`.
4. **Strict Certification & Deterministic Fallback Gate (`require_certified_lift = true`)**:
   - `strict_never_trusts_uncertified_graph`, `strict_compiled_iff`,
     `strict_missing_source_fallback`, `strict_malformed_lift_fallback`,
     `strict_dim_mismatch_fallback`, `strict_certify_fail_fallback`,
     `strict_audit_fail_never_releases_compiled`, and `strict_released_tv_bound`.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Bridges.StanLiftCertification

/-! ### 1. Constant Log-Density Offset Invariance -/

/-- Normalized discrete posterior induced by an unnormalized log-density `ℓ : Fin n → ℝ`. -/
def softmaxProb {n : ℕ} (ℓ : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (ℓ i) / ∑ j : Fin n, Real.exp (ℓ j)

lemma exp_sum_pos {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (ℓ j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos (ℓ j)) hne

lemma softmaxProb_pos {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) (i : Fin n) :
    0 < softmaxProb ℓ i :=
  div_pos (Real.exp_pos (ℓ i)) (exp_sum_pos hn ℓ)

lemma softmaxProb_sum_eq_one {n : ℕ} (hn : 0 < n) (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, softmaxProb ℓ i = 1 := by
  unfold softmaxProb
  rw [← Finset.sum_div]
  exact div_self (exp_sum_pos hn ℓ).ne'

/-- Shifting an unnormalized log-density by any additive constant `c` preserves the
normalized posterior pointwise (`propto` oracle invariance). -/
theorem softmaxProb_shift {n : ℕ} (ℓ : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    softmaxProb (fun j => ℓ j + c) i = softmaxProb ℓ i := by
  unfold softmaxProb
  have hnum : Real.exp (ℓ i + c) = Real.exp (ℓ i) * Real.exp c := Real.exp_add (ℓ i) c
  have hden : ∑ j : Fin n, Real.exp (ℓ j + c) =
      (∑ j : Fin n, Real.exp (ℓ j)) * Real.exp c := by
    simp_rw [Real.exp_add, ← Finset.sum_mul]
  rw [hnum, hden, mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Metropolis–Hastings acceptance ratios are identically invariant under any additive
constant shift `c` to the log-density. -/
theorem mhRatio_shift {α : Type*} (ℓ : α → ℝ) (c : ℝ) (x y : α) :
    min (1 : ℝ) (Real.exp ((ℓ y + c) - (ℓ x + c))) =
      min (1 : ℝ) (Real.exp (ℓ y - ℓ x)) := by
  congr 2
  ring

/-- Adding a constant `c` to a log-density does not change its Fréchet derivative
(hence HMC / NUTS / WALNUTS score gradients are identically invariant). -/
theorem hasFDerivAt_add_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E → ℝ) (c : ℝ) (g : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun z => ℓ z + c) g x ↔ HasFDerivAt ℓ g x := by
  constructor
  · intro h
    have hsub := h.sub (hasFDerivAt_const c x)
    convert hsub using 1
    · funext z; simp
    · simp
  · intro h
    have hadd := h.add (hasFDerivAt_const c x)
    convert hadd using 1
    simp

/-- Absorbing the constant Jacobian term `-logAbsDetA` of an affine peel together with
any `propto` oracle constant `c` preserves the exact normalized peeled posterior. -/
theorem peeled_offset_invariant {n : ℕ} (ℓ_z : Fin n → ℝ) (c logAbsDetA : ℝ) (i : Fin n) :
    softmaxProb (fun j => (ℓ_z j + c) - logAbsDetA) i = softmaxProb ℓ_z i := by
  have hrew : (fun j => (ℓ_z j + c) - logAbsDetA) = (fun j => ℓ_z j + (c - logAbsDetA)) := by
    funext j; ring
  rw [hrew]
  exact softmaxProb_shift ℓ_z (c - logAbsDetA) i

/-! ### 2. Probe Offset Recovery & Median Breakdown Robustness -/

/-- When `ℓ_O` and `ℓ_C` differ by an exact constant `c` on all `m > 0` probes,
every probe difference equals `c`, so the median element recovers `c` with zero residual. -/
theorem probe_offset_exact {m : ℕ} (hm : 0 < m) (ℓ_O ℓ_C : Fin m → ℝ) (c : ℝ)
    (h : ∀ k, ℓ_O k = ℓ_C k + c) :
    let d : Fin m → ℝ := fun k => ℓ_O k - ℓ_C k
    let mid : Fin m := ⟨m / 2, Nat.div_lt_self hm (by decide)⟩
    d mid = c ∧ ∀ k, |ℓ_O k - (ℓ_C k + d mid)| = 0 := by
  intro d mid
  have hd : ∀ k, d k = c := fun k => by
    dsimp only [d]
    linarith [h k]
  refine ⟨hd mid, fun k => ?_⟩
  rw [hd mid, h k, sub_self, abs_zero]

/-- **Median breakdown robustness** for Rust's `offsets[offsets.len() / 2]`:
if `s : Fin m → ℝ` is sorted (`Monotone s`) with `m > 0`, and a strict majority of
entries (`m / 2 < G.card`, e.g., at least 5 of 8 probes) lie in `[c - δ, c + δ]`,
then the upper median `s ⟨m / 2, _⟩` also lies in `[c - δ, c + δ]`, regardless of
arbitrary rounding or boundary outliers in the remaining `< m / 2` probes. -/
theorem sorted_median_breakdown_robust {m : ℕ} (hm : 0 < m)
    (s : Fin m → ℝ) (hs : Monotone s)
    (G : Finset (Fin m)) (hG_maj : m / 2 < G.card) (c δ : ℝ)
    (hG : ∀ k ∈ G, c - δ ≤ s k ∧ s k ≤ c + δ) :
    let mid : Fin m := ⟨m / 2, Nat.div_lt_self hm (by decide)⟩
    c - δ ≤ s mid ∧ s mid ≤ c + δ := by
  intro mid
  have hmid_val : mid.val = m / 2 := rfl
  constructor
  · by_contra hlt
    push Not at hlt
    have hsub : G ⊆ Finset.univ.filter (fun k : Fin m => mid < k) := by
      intro k hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      by_contra hle
      push Not at hle
      have hsk : s k ≤ s mid := hs hle
      linarith [(hG k hk).1]
    have hcard_le := Finset.card_le_card hsub
    have hgt_card : (Finset.univ.filter (fun k : Fin m => mid < k)).card ≤ m / 2 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun k : Fin m => mid < k))
          (Finset.univ.filter (fun k : Fin m => k ≤ mid)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2
        exact (not_le_of_gt h1) h2
      have hunion :
          (Finset.univ.filter (fun k : Fin m => mid < k)) ∪
          (Finset.univ.filter (fun k : Fin m => k ≤ mid)) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge mid k
      have hsum :
          (Finset.univ.filter (fun k : Fin m => mid < k)).card +
          (Finset.univ.filter (fun k : Fin m => k ≤ mid)).card = m := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hle_card :
          m / 2 + 1 ≤ (Finset.univ.filter (fun k : Fin m => k ≤ mid)).card := by
        let f : Fin (m / 2 + 1) → Fin m := fun j =>
          ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt (Nat.div_lt_self hm (by decide)))⟩
        have hf_inj : Function.Injective f := by
          intro a b hab
          exact Fin.ext (by simpa [f] using congr_arg Fin.val hab)
        have hf_mem : ∀ j : Fin (m / 2 + 1),
            f j ∈ Finset.univ.filter (fun k : Fin m => k ≤ mid) := by
          intro j
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact Nat.le_of_lt_succ j.isLt
        have himg : ((Finset.univ : Finset (Fin (m / 2 + 1))).image f).card ≤
            (Finset.univ.filter (fun k : Fin m => k ≤ mid)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hf_mem j)
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at himg
        exact himg
      omega
    omega
  · by_contra hgt
    push Not at hgt
    have hsub : G ⊆ Finset.univ.filter (fun k : Fin m => k < mid) := by
      intro k hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      by_contra hge
      push Not at hge
      have hsk : s mid ≤ s k := hs hge
      linarith [(hG k hk).2]
    have hcard_le := Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter (fun k : Fin m => k < mid)).card ≤ m / 2 := by
      let f : Fin (m / 2) → Fin m := fun j =>
        ⟨j.val, lt_trans j.isLt (Nat.div_lt_self hm (by decide))⟩
      have hsub_img : Finset.univ.filter (fun k : Fin m => k < mid) ⊆
          Finset.univ.image f := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_image]
        refine ⟨⟨k.val, hk.2⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext rfl
      calc
        (Finset.univ.filter (fun k : Fin m => k < mid)).card
            ≤ (Finset.univ.image f).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin (m / 2))).card := Finset.card_image_le
        _ = m / 2 := by rw [Finset.card_univ, Fintype.card_fin]
    omega

/-- Combining an estimated offset error `|ĉ - c| ≤ δ` with a point discrepancy
`|ℓ_O - (ℓ_C + c)| ≤ δ` bounds the shifted residual by `2 δ`. -/
theorem shifted_residual_le_two_delta (ℓ_O ℓ_C c cHat δ : ℝ)
    (hoff : |cHat - c| ≤ δ) (hpt : |ℓ_O - (ℓ_C + c)| ≤ δ) :
    |ℓ_O - (ℓ_C + cHat)| ≤ 2 * δ := by
  have hrew : ℓ_O - (ℓ_C + cHat) = (ℓ_O - (ℓ_C + c)) - (cHat - c) := by ring
  rw [hrew]
  calc
    |(ℓ_O - (ℓ_C + c)) - (cHat - c)|
        ≤ |ℓ_O - (ℓ_C + c)| + |cHat - c| := abs_sub _ _
    _ ≤ δ + δ := add_le_add hpt hoff
    _ = 2 * δ := by ring

/-! ### 3. Certified Lifted-Density Divergence Bounds -/

private lemma exp_bounds_of_log_diff {ℓ_O ℓ_C c ε : ℝ}
    (h : |ℓ_O - (ℓ_C + c)| ≤ ε) :
    Real.exp (-ε) * Real.exp (ℓ_O) ≤ Real.exp (ℓ_C + c) ∧
      Real.exp (ℓ_C + c) ≤ Real.exp ε * Real.exp (ℓ_O) := by
  have habs := abs_le.mp h
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma softmaxProb_log_ratio_osc {n : ℕ} (hn : 0 < n) (ℓ_O ℓ_C : Fin n → ℝ)
    (c ε : ℝ) (h : ∀ i, |ℓ_O i - (ℓ_C i + c)| ≤ ε) :
    ∀ i j : Fin n,
      Real.log (softmaxProb ℓ_O i / softmaxProb ℓ_C i) -
        Real.log (softmaxProb ℓ_O j / softmaxProb ℓ_C j) ≤ 2 * ε := by
  intro i j
  have hZO : 0 < ∑ k : Fin n, Real.exp (ℓ_O k) := exp_sum_pos hn ℓ_O
  have hZC : 0 < ∑ k : Fin n, Real.exp (ℓ_C k) := exp_sum_pos hn ℓ_C
  have hlog_eq : ∀ k : Fin n,
      Real.log (softmaxProb ℓ_O k / softmaxProb ℓ_C k) =
        (ℓ_O k - ℓ_C k) + Real.log ((∑ t, Real.exp (ℓ_C t)) / (∑ t, Real.exp (ℓ_O t))) := by
    intro k
    unfold softmaxProb
    have hfrac :
        (Real.exp (ℓ_O k) / ∑ t, Real.exp (ℓ_O t)) /
          (Real.exp (ℓ_C k) / ∑ t, Real.exp (ℓ_C t)) =
        Real.exp (ℓ_O k - ℓ_C k) *
          ((∑ t, Real.exp (ℓ_C t)) / (∑ t, Real.exp (ℓ_O t))) := by
      rw [Real.exp_sub]
      field_simp [hZO.ne', hZC.ne', (Real.exp_pos (ℓ_C k)).ne']
    rw [hfrac, Real.log_mul (Real.exp_pos _).ne' (div_pos hZC hZO).ne', Real.log_exp]
  rw [hlog_eq i, hlog_eq j]
  have hi := abs_le.mp (h i)
  have hj := abs_le.mp (h j)
  linarith

/-- Total variation between a lifted compiled density `ℓ_C` and the oracle `ℓ_O`
under additive-offset log-density agreement `|ℓ_O - (ℓ_C + c)| ≤ ε`:
`TV(P_{ℓ_C}, P_{ℓ_O}) ≤ tanh(ε / 2)`. -/
theorem lifted_logDensity_tv_le {n : ℕ} (hn : 0 < n) (ℓ_O ℓ_C : Fin n → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, |ℓ_O i - (ℓ_C i + c)| ≤ ε) :
    (1 / 2 : ℝ) * ∑ i : Fin n, |softmaxProb ℓ_C i - softmaxProb ℓ_O i| ≤
      Real.tanh (ε / 2) := by
  have hshift : ∀ i, softmaxProb ℓ_C i = softmaxProb (fun j => ℓ_C j + c) i := fun i =>
    (softmaxProb_shift ℓ_C c i).symm
  simp_rw [hshift]
  exact Cascade.Certificates.CompiledDensityAuditV071.compiled_tv
    (fun i => Real.exp (ℓ_O i)) (fun i => Real.exp (ℓ_C i + c)) ε hε
    (fun i => (Real.exp_pos (ℓ_O i)).le) (exp_sum_pos hn ℓ_O)
    (fun i => exp_bounds_of_log_diff (h i))

/-- KL divergence between the oracle posterior `P_{ℓ_O}` and the lifted posterior `P_{ℓ_C}`
under additive-offset log-density agreement `|ℓ_O - (ℓ_C + c)| ≤ ε`:
`KL(P_{ℓ_O} ‖ P_{ℓ_C}) ≤ ε^2 / 2`. -/
theorem lifted_logDensity_kl_le {n : ℕ} (hn : 0 < n) (ℓ_O ℓ_C : Fin n → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, |ℓ_O i - (ℓ_C i + c)| ≤ ε) :
    ∑ i : Fin n, softmaxProb ℓ_O i * Real.log (softmaxProb ℓ_O i / softmaxProb ℓ_C i) ≤
      ε ^ 2 / 2 :=
  Cascade.Certificates.CompiledDensityAuditV071.compiled_kl
    (softmaxProb ℓ_O) (softmaxProb ℓ_C) ε hε
    (softmaxProb_pos hn ℓ_O) (softmaxProb_pos hn ℓ_C)
    (softmaxProb_sum_eq_one hn ℓ_O) (softmaxProb_sum_eq_one hn ℓ_C)
    (softmaxProb_log_ratio_osc hn ℓ_O ℓ_C c ε h)

/-- Squared Hellinger distance between the oracle posterior `P_{ℓ_O}` and the lifted
posterior `P_{ℓ_C}` under `|ℓ_O - (ℓ_C + c)| ≤ ε`:
`H^2(P_{ℓ_O}, P_{ℓ_C}) ≤ 1 - 1 / cosh(ε / 2)`. -/
theorem lifted_logDensity_hellinger_le {n : ℕ} (hn : 0 < n) (ℓ_O ℓ_C : Fin n → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, |ℓ_O i - (ℓ_C i + c)| ≤ ε) :
    1 - ∑ i : Fin n, Real.sqrt (softmaxProb ℓ_O i * softmaxProb ℓ_C i) ≤
      1 - 1 / Real.cosh (ε / 2) :=
  Cascade.Certificates.CompiledDensityAuditV071.compiled_hellinger
    (softmaxProb ℓ_O) (softmaxProb ℓ_C) ε hε
    (softmaxProb_pos hn ℓ_O) (softmaxProb_pos hn ℓ_C)
    (softmaxProb_sum_eq_one hn ℓ_O) (softmaxProb_sum_eq_one hn ℓ_C)
    (softmaxProb_log_ratio_osc hn ℓ_O ℓ_C c ε h)

/-- Exact zero-error specialization: if `ℓ_O` and `ℓ_C` agree up to an additive constant
`c`, then the lifted posterior and oracle posterior are identical pointwise. -/
theorem lifted_logDensity_exact_eq {n : ℕ} (ℓ_O ℓ_C : Fin n → ℝ) (c : ℝ)
    (h : ∀ i, ℓ_O i = ℓ_C i + c) :
    softmaxProb ℓ_C = softmaxProb ℓ_O := by
  funext i
  have hfun : ℓ_O = fun j => ℓ_C j + c := funext h
  rw [hfun, softmaxProb_shift]

/-! ### 4. Strict Certification & Deterministic Fallback Gate (`require_certified_lift`) -/

/-- Inputs governing the Stan white-box lift & certification dispatch in
`stan_lift::lift_stan_model` + `v06::run_cascade_v06_with_model`. -/
structure LiftGateInput where
  /-- Whether a Stan program path was supplied (`whitebox = TRUE` and non-empty path). -/
  sourcePresent : Bool
  /-- Whether `lift_stan_model` succeeded (valid file, `stanc`, MIR parse, data JSON). -/
  liftOk : Bool
  /-- Whether `mg.dim == target.dim()`. -/
  dimMatch : Bool
  /-- Whether `cfg.enable_compiled_density` is enabled. -/
  compiledEnabled : Bool
  /-- Whether `v06_gate_affordable(cap, reserve) == 1`. -/
  budgetAffordable : Bool
  /-- Whether `mg.compile_peeled_density()` or `mg.compile_density()` succeeded. -/
  compileOk : Bool
  /-- Whether pre-run probe certification `CompiledTarget::certify` succeeded. -/
  certifyOk : Bool
  /-- Whether post-run draw audit `CompiledTarget::audit` succeeded. -/
  auditOk : Bool
  /-- Whether remaining evaluation budget allows a black-box rerun after audit failure. -/
  rerunBudgetLeft : Bool
  /-- Whether `cfg.require_certified_lift` is set (always `true` for R / untrusted callers). -/
  requireCertifiedLift : Bool
  deriving DecidableEq, Repr

/-- Execution mode selected by `run_cascade_v06_with_model`. -/
inductive RunMode where
  /-- Sampled on the certified and audited `CompiledDensity` with `ModelGraph`. -/
  | compiledWhitebox
  /-- Sampled on the oracle while trusting uncertified `ModelGraph` structural passes. -/
  | structuralWhitebox
  /-- Sampled purely on the black-box oracle (`model_graph = None`). -/
  | blackBoxOracle
  /-- Post-sampling audit failed with zero remaining budget; no draws released. -/
  | abstained
  deriving DecidableEq, Repr

/-- Exact decision model of `lift_stan_model` + `run_cascade_v06_with_model`. -/
def dispatchLift (inp : LiftGateInput) : RunMode :=
  if !(inp.sourcePresent && inp.liftOk) then
    .blackBoxOracle
  else if !(inp.compiledEnabled && inp.budgetAffordable && inp.dimMatch) then
    if inp.requireCertifiedLift then .blackBoxOracle else .structuralWhitebox
  else if !inp.compileOk then
    if inp.requireCertifiedLift then .blackBoxOracle else .structuralWhitebox
  else if !inp.certifyOk then
    -- Certification ran and failed (`prior_checks > 0`): never trust the graph.
    .blackBoxOracle
  else if inp.auditOk then
    .compiledWhitebox
  else if inp.rerunBudgetLeft then
    .blackBoxOracle
  else
    .abstained

/-- Under `require_certified_lift = true`, Cascade NEVER runs an uncertified
`ModelGraph` (`structuralWhitebox` is unreachable). -/
theorem strict_never_trusts_uncertified_graph (inp : LiftGateInput)
    (hstrict : inp.requireCertifiedLift = true) :
    dispatchLift inp ≠ .structuralWhitebox := by
  unfold dispatchLift
  rw [hstrict]
  cases inp.sourcePresent <;> cases inp.liftOk <;> cases inp.compiledEnabled <;>
    cases inp.budgetAffordable <;> cases inp.dimMatch <;> cases inp.compileOk <;>
    cases inp.certifyOk <;> cases inp.auditOk <;> cases inp.rerunBudgetLeft <;>
    decide

/-- Under `require_certified_lift = true`, the compiled white-box path releases draws
if and only if every lift, dimension, budget, compilation, probe-certification, and
post-run audit check succeeds. -/
theorem strict_compiled_iff (inp : LiftGateInput)
    (hstrict : inp.requireCertifiedLift = true) :
    dispatchLift inp = .compiledWhitebox ↔
      (inp.sourcePresent = true ∧ inp.liftOk = true ∧ inp.dimMatch = true ∧
        inp.compiledEnabled = true ∧ inp.budgetAffordable = true ∧
        inp.compileOk = true ∧ inp.certifyOk = true ∧ inp.auditOk = true) := by
  unfold dispatchLift
  rw [hstrict]
  cases inp.sourcePresent <;> cases inp.liftOk <;> cases inp.compiledEnabled <;>
    cases inp.budgetAffordable <;> cases inp.dimMatch <;> cases inp.compileOk <;>
    cases inp.certifyOk <;> cases inp.auditOk <;> cases inp.rerunBudgetLeft <;>
    simp

/-- Missing Stan source deterministically falls back to the black-box oracle. -/
theorem strict_missing_source_fallback (inp : LiftGateInput)
    (h : inp.sourcePresent = false) :
    dispatchLift inp = .blackBoxOracle := by
  unfold dispatchLift
  simp [h]

/-- Malformed Stan syntax, missing `stanc`, unsupported MIR, or invalid data JSON
(`liftOk = false`) deterministically falls back to the black-box oracle. -/
theorem strict_malformed_lift_fallback (inp : LiftGateInput)
    (h : inp.liftOk = false) :
    dispatchLift inp = .blackBoxOracle := by
  unfold dispatchLift
  simp [h]

/-- Under `require_certified_lift = true`, a parameter-dimension mismatch between the
lifted `ModelGraph` and the BridgeStan oracle falls back to the black-box oracle. -/
theorem strict_dim_mismatch_fallback (inp : LiftGateInput)
    (hstrict : inp.requireCertifiedLift = true) (h : inp.dimMatch = false) :
    dispatchLift inp = .blackBoxOracle := by
  unfold dispatchLift
  simp [hstrict, h]

/-- Whenever probe certification rejects a compiled density (`certifyOk = false`),
Cascade rejects the graph and falls back to the black-box oracle. -/
theorem strict_certify_fail_fallback (inp : LiftGateInput)
    (hstrict : inp.requireCertifiedLift = true) (h : inp.certifyOk = false) :
    dispatchLift inp = .blackBoxOracle := by
  unfold dispatchLift
  rw [hstrict, h]
  cases inp.sourcePresent <;> cases inp.liftOk <;> cases inp.compiledEnabled <;>
    cases inp.budgetAffordable <;> cases inp.dimMatch <;> cases inp.compileOk <;>
    rfl

/-- Whenever the post-run audit fails (`auditOk = false`), compiled draws are NEVER
released: the run either falls back to `blackBoxOracle` or abstains with zero draws. -/
theorem strict_audit_fail_never_releases_compiled (inp : LiftGateInput)
    (h : inp.auditOk = false) :
    dispatchLift inp ≠ .compiledWhitebox := by
  unfold dispatchLift
  rw [h]
  cases inp.sourcePresent <;> cases inp.liftOk <;> cases inp.compiledEnabled <;>
    cases inp.budgetAffordable <;> cases inp.dimMatch <;> cases inp.compileOk <;>
    cases inp.certifyOk <;> cases inp.requireCertifiedLift <;> cases inp.rerunBudgetLeft <;>
    decide

/-- Distribution sampled by a released (non-abstained) strict run: the lifted density
when `compiledWhitebox` is active, and the exact oracle density otherwise. -/
def releasedProb {n : ℕ} (inp : LiftGateInput) (ℓ_O ℓ_C : Fin n → ℝ) : Fin n → ℝ :=
  match dispatchLift inp with
  | .compiledWhitebox => softmaxProb ℓ_C
  | _ => softmaxProb ℓ_O

/-- End-to-end soundness of strict Stan white-box lifting: whenever
`require_certified_lift = true` and draws are released, if the compiled density
satisfies `|ℓ_O - (ℓ_C + c)| ≤ ε` upon passing certification and audit, then the
released sampling distribution is within `TV ≤ tanh(ε / 2)` of the oracle posterior
(and has exact `TV = 0` on every fallback path). -/
theorem strict_released_tv_bound {n : ℕ} (hn : 0 < n) (inp : LiftGateInput)
    (hstrict : inp.requireCertifiedLift = true)
    (ℓ_O ℓ_C : Fin n → ℝ) (c ε : ℝ) (hε : 0 ≤ ε)
    (hcert : inp.certifyOk = true → inp.auditOk = true →
      ∀ i, |ℓ_O i - (ℓ_C i + c)| ≤ ε) :
    (1 / 2 : ℝ) * ∑ i : Fin n, |releasedProb inp ℓ_O ℓ_C i - softmaxProb ℓ_O i| ≤
      Real.tanh (ε / 2) := by
  unfold releasedProb
  cases hmode : dispatchLift inp
  · have hall := (strict_compiled_iff inp hstrict).mp hmode
    exact lifted_logDensity_tv_le hn ℓ_O ℓ_C c ε hε (hcert hall.2.2.2.2.2.2.1 hall.2.2.2.2.2.2.2)
  · exact absurd hmode (strict_never_trusts_uncertified_graph inp hstrict)
  · simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hexp : Real.exp (-(ε / 2)) ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.cosh_pos _).le
  · simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hexp : Real.exp (-(ε / 2)) ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.cosh_pos _).le

end Cascade.Bridges.StanLiftCertification
