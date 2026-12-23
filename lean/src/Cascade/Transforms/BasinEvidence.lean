import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Which basins of a multimodal posterior may be dropped

Chains that sit in different basins each look converged. Cascade weighs the basins against each
other during warmup and drops those of negligible mass
(`numenomics-vnext/src/cascade/v06/basin_evidence.rs`). This file proves what that rests on.

1. **Why the previous score fails.** Median log-density plus the logs of the coordinate scales is
   the log mass only up to a constant that depends on the shape of the basin (`basinScore_eq`).
   The constant vanishes for diagonal covariances (`scoreBias_diagonal`) and for every basin in the
   plane (`scoreBias_two`), but is unbounded in three dimensions (`scoreBias_unbounded`). The score
   can therefore prefer the lighter of two basins, by any margin (`basinScore_misorders`).
2. **The bridge identity.** `log Z = log c + log E_q[r/(r+c)] - log E_p[c/(r+c)]` for every `c > 0`
   (`log_mass_eq_bridge`), and the estimate moves with the units of the target and nothing else
   (`bridgeEstimate_scale`).
3. **Two tests of mass.** A reference draw has mean ratio equal to the total mass. Betting a
   fraction of each draw on that identity gives a lower bound without any assumption on the
   chains (`Ratios.lowerBet_valid`). For an upper bound on one basin, bet against the reference
   terms and on the chain terms. The reference sees the whole posterior, which only helps
   (`basin_bridge_le`). For at least one chain the expected gains are covered by the expected
   losses. Taking the least product over chains therefore gives an e-value (`upperBet_valid`).
   The chains can have unequal lengths but must use the same fixed count and bridge scale.
4. **What dropping costs.** Dropping basins whose upper bound lies `τ` below a lower bound on
   log total mass loses at most `K exp(-τ)` of the mass (`dropped_share_le`) and moves the mean
   of any `M`-bounded function by at most `2 M K exp(-τ)` (`dropped_expectation_error_le`).
   The integer rule in the code implies the premise (`basinEvidenceExcludes_sound`).
5. **How often the rule errs.** A fixed basin heavier than the share `exp(-τ)` is dropped with
   probability at most `δ` (`wrong_drop_measure_le`). Average products over stakes or tilts,
   then test at the reciprocal error budget. With two halves and `N` basins, each reference
   gets `δ / (4 N)` for the lower bound. The upper bound gets `δ / 2` because the worse half
   counts. Each test can condition on its own fit (`GivenFit.reject`). Only the tested basin
   needs representative chains. Pooling them can fail arbitrarily badly (`pooled_mean_unbounded`).
   The early draws of a chain are cut off by rules that look at the draws. Every window that could
   be left has a level of its own (`selected_window_evidence`), which falls by a factor with each
   cut, so that they add up to the one asked for (`geometric_levels_le`).
6. **How many draws to plan for.** The overlap of basin and reference is at least `exp(-KL)`
   (`exp_neg_kl_le_overlap`).

The probability guarantee is for a fixed decision with the sampling assumptions below. It does
not certify grouping chains from their draws, repeated looks, or counting autocorrelated draws
by an estimated effective sample size. Equal repetitions of independent draws are harmless if
only the independent draws are counted (`repeat_mean_eq`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Cascade.Transforms.BasinEvidence

/-! ## 1. The per-coordinate score -/

/-- Expected log-density of a Gaussian basin of mass `exp logZ` and covariance `S` over its own
draws. -/
def typicalLogDensity {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  logZ - (d : ℝ) / 2 * log (2 * π) - 1 / 2 * log S.det - (d : ℝ) / 2

/-- The score of v0.7: typical log-density plus the logs of the diagonal Fisher scales `s_j`, where
`s_j ^ 4 = S_jj / (S⁻¹)_jj` is the ratio of the variances of position and gradient. -/
def basinScore {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  typicalLogDensity logZ S + ∑ j, 1 / 4 * (log (S j j) - log (S⁻¹ j j))

/-- What the score adds to the log mass, apart from a constant of the dimension. -/
def scoreBias {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ j, 1 / 4 * (log (S j j) - log (S⁻¹ j j)) - 1 / 2 * log S.det

theorem basinScore_eq {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    basinScore logZ S = logZ - (d : ℝ) / 2 * (log (2 * π) + 1) + scoreBias S := by
  unfold basinScore typicalLogDensity scoreBias
  ring

/-- Axis-aligned basins are scored correctly, whatever their scales. -/
theorem scoreBias_diagonal {d : ℕ} (v : Fin d → ℝ) (hv : ∀ j, 0 < v j) :
    scoreBias (Matrix.diagonal v) = 0 := by
  have hinv : (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun j => (v j)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hv j).ne'
  unfold scoreBias
  rw [hinv, Matrix.det_diagonal, log_prod fun j _ => (hv j).ne', Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Matrix.diagonal_apply_eq, log_inv]
  ring

/-- In the plane the score is right for every covariance. Tests in two dimensions cannot reveal
the defect. -/
theorem scoreBias_two (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hdet : 0 < a * c - b * b) :
    scoreBias !![a, b; b, c] = 0 := by
  have hd : (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).det = a * c - b * b := by
    simp [Matrix.det_fin_two]
  have hinv : (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![c / (a * c - b * b), -b / (a * c - b * b);
         -b / (a * c - b * b), a / (a * c - b * b)] := by
    apply Matrix.inv_eq_right_inv
    have hne := hdet.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hne]; ring
    · ring
    · ring
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hne]; ring
  unfold scoreBias
  rw [hd, hinv]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [log_div hc.ne' hdet.ne', log_div ha.ne' hdet.ne']
  ring

/-- `I + c 1 1ᵀ` in three dimensions: a ridge along the diagonal of the cube. -/
def ridge (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + c, c, c; c, 1 + c, c; c, c, 1 + c]

theorem ridge_det (c : ℝ) : (ridge c).det = 1 + 3 * c := by
  simp [ridge, Matrix.det_fin_three]
  ring

theorem scoreBias_ridge {c : ℝ} (hc : 0 < c) :
    scoreBias (ridge c) = 1 / 4 * log ((1 + c) ^ 3 * (1 + 3 * c) / (1 + 2 * c) ^ 3) := by
  have h3 : 0 < 1 + 3 * c := by positivity
  have h2 : 0 < 1 + 2 * c := by positivity
  have h1 : 0 < 1 + c := by positivity
  have hinv : (ridge c)⁻¹ =
      !![(1 + 2 * c) / (1 + 3 * c), -c / (1 + 3 * c), -c / (1 + 3 * c);
         -c / (1 + 3 * c), (1 + 2 * c) / (1 + 3 * c), -c / (1 + 3 * c);
         -c / (1 + 3 * c), -c / (1 + 3 * c), (1 + 2 * c) / (1 + 3 * c)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ridge, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  unfold scoreBias
  rw [ridge_det, hinv, log_div (by positivity) (by positivity), log_mul (by positivity) h3.ne',
    log_pow, log_pow]
  simp only [ridge, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.head_fin_const]
  rw [log_div h2.ne' h3.ne']
  push_cast
  ring

/-- No constant bounds the error of the score over positive definite covariances. -/
theorem scoreBias_unbounded (B : ℝ) : ∃ c : ℝ, 0 < c ∧ B < scoreBias (ridge c) := by
  -- `(1 + c)³ (1 + 3c) / (1 + 2c)³ ≥ (1 + 3c) / 8`
  refine ⟨8 * exp (4 * B), by positivity, ?_⟩
  set c := 8 * exp (4 * B) with hcdef
  have hc : 0 < c := by positivity
  rw [scoreBias_ridge hc]
  have hlow : c / 8 < (1 + c) ^ 3 * (1 + 3 * c) / (1 + 2 * c) ^ 3 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hc 2, pow_pos hc 3, pow_pos hc 4]
  have : log (c / 8) < log ((1 + c) ^ 3 * (1 + 3 * c) / (1 + 2 * c) ^ 3) :=
    log_lt_log (by positivity) hlow
  have hb : log (c / 8) = 4 * B := by
    rw [hcdef, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), log_exp]
  linarith

/-- For every lead `G` in log mass there is a pair of Gaussian basins in which the score ranks the
lighter one first. -/
theorem basinScore_misorders (G : ℝ) :
    ∃ (heavy light : ℝ) (S T : Matrix (Fin 3) (Fin 3) ℝ),
      light + G ≤ heavy ∧ basinScore heavy S < basinScore light T := by
  obtain ⟨c, _, hb⟩ := scoreBias_unbounded G
  refine ⟨G, 0, 1, ridge c, by simp, ?_⟩
  have h1 : scoreBias (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [← Matrix.diagonal_one]
    exact scoreBias_diagonal _ fun _ => one_pos
  rw [basinScore_eq, basinScore_eq, h1]
  linarith

/-! ## 2. The bridge identity -/

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The term averaged over the reference: `r / (r + c)` with `r = p / q`. -/
def referenceTerm (p q : Ω → ℝ) (c : ℝ) (x : Ω) : ℝ := p x / q x / (p x / q x + c)

/-- The term averaged over the basin: `c / (r + c)` with `r = p / q`. -/
def basinTerm (p q : Ω → ℝ) (c : ℝ) (x : Ω) : ℝ := c / (p x / q x + c)

omit [MeasurableSpace Ω] in
theorem referenceTerm_mem_Icc {p q : Ω → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (x : Ω) : referenceTerm p q c x ∈ Set.Icc 0 1 := by
  have hr : 0 ≤ p x / q x := div_nonneg (hp x) (hq x).le
  unfold referenceTerm
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

omit [MeasurableSpace Ω] in
theorem basinTerm_mem_Icc {p q : Ω → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (x : Ω) : basinTerm p q c x ∈ Set.Icc 0 1 := by
  have hr : 0 ≤ p x / q x := div_nonneg (hp x) (hq x).le
  unfold basinTerm
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Bridge identity for an unnormalized basin density `p` and a reference density `q`: the two
expectations differ by the factor `Z / c`. -/
theorem bridge_identity (μ : Measure Ω) {p q : Ω → ℝ} {c Z : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hc : 0 < c) (hZ : 0 < Z) :
    ∫ x, referenceTerm p q c x * q x ∂μ = Z / c * ∫ x, basinTerm p q c x * (p x / Z) ∂μ := by
  rw [← integral_const_mul]
  congr 1
  funext x
  have hr : 0 ≤ p x / q x := div_nonneg (hp x) (hq x).le
  have hden : p x / q x + c ≠ 0 := by positivity
  have hq' := (hq x).ne'
  unfold referenceTerm basinTerm
  field_simp

/-- The log mass from the two expectations, for any `c > 0`. -/
theorem log_mass_eq_bridge (μ : Measure Ω) {p q : Ω → ℝ} {c Z : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hc : 0 < c) (hZ : 0 < Z)
    (hB : 0 < ∫ x, basinTerm p q c x * (p x / Z) ∂μ) :
    log Z = log c + log (∫ x, referenceTerm p q c x * q x ∂μ)
      - log (∫ x, basinTerm p q c x * (p x / Z) ∂μ) := by
  rw [bridge_identity μ hp hq hc hZ, log_mul (by positivity) hB.ne', log_div hZ.ne' hc.ne']
  ring

/-- The estimate that the code computes from the ratios `r` at the reference's draws and `s` at
the basin's. -/
def bridgeEstimate {m n : ℕ} (r : Fin m → ℝ) (s : Fin n → ℝ) (c : ℝ) : ℝ :=
  log c + log ((∑ i, r i / (r i + c)) / m) - log ((∑ j, c / (s j + c)) / n)

/-- An affine map of the parameters multiplies all ratios by one factor `k`, the inverse of its
determinant. The estimate then moves by `log k`, the same for every basin, so that no comparison
between basins depends on the coordinates. -/
theorem bridgeEstimate_scale {m n : ℕ} (r : Fin m → ℝ) (s : Fin n → ℝ) {c k : ℝ} (hc : 0 < c)
    (hk : 0 < k) :
    bridgeEstimate (fun i => k * r i) (fun j => k * s j) (k * c) =
      bridgeEstimate r s c + log k := by
  have h1 : ∀ i, k * r i / (k * r i + k * c) = r i / (r i + c) := fun i => by
    rw [← mul_add, mul_div_mul_left _ _ hk.ne']
  have h2 : ∀ j, k * c / (k * s j + k * c) = c / (s j + c) := fun j => by
    rw [← mul_add, mul_div_mul_left _ _ hk.ne']
  unfold bridgeEstimate
  simp only [h1, h2]
  rw [log_mul hk.ne' hc.ne']
  ring

end Bridge

section Global

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) {p q : S → ℝ}

/-- At a draw from the full-support reference the expected ratio is the total mass. -/
theorem reference_mean_eq (hq : ∀ x, 0 < q x) :
    (∫ x, p x / q x * q x ∂ν) = ∫ x, p x ∂ν := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => div_mul_cancel₀ _ (hq x).ne')

/-- The reference sees the whole target, but the chain sees only its basin. The omitted
contribution has the right sign for an upper bound on basin mass. -/
theorem basin_bridge_le (B : Set S) {c Z : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (hZ : 0 < Z) (hpi : Integrable p ν) (hqm : Measurable q) :
    Z / c * (∫ x in B, basinTerm p q c x * (p x / Z) ∂ν) ≤
      ∫ x, referenceTerm p q c x * q x ∂ν := by
  rw [← bridge_identity (ν.restrict B) hp hq hc hZ]
  have hnn : ∀ x, 0 ≤ referenceTerm p q c x * q x :=
    fun x => mul_nonneg (referenceTerm_mem_Icc hp hq hc x).1 (hq x).le
  apply integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hnn)
  refine (hpi.div_const c).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold referenceTerm
    have := hpi.aemeasurable
    exact (((this.div hqm.aemeasurable).div
      ((this.div hqm.aemeasurable).add_const c)).mul hqm.aemeasurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    unfold referenceTerm
    have hr := div_nonneg (hp x) (hq x).le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (hq x).ne']
    exact div_le_div_of_nonneg_left (hp x) hc (le_add_of_nonneg_left hr)

end Global

/-! ## 3. Product tests of total and basin mass -/

section Evidence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At the true mass, a nonnegative test statistic with expectation at most one. -/
structure EValue (μ : Measure Ω) (E : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ E ω
  integrable : Integrable E μ
  expectation : μ[E] ≤ 1

/-- Average the bets before testing. No independence between bets is required. -/
theorem EValue.average {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Ω → ℝ}
    (h : ∀ i, EValue μ (E i)) :
    EValue μ (fun ω => (∑ i, E i ω) / Fintype.card ι) := by
  have hint := fun i (_ : i ∈ (Finset.univ : Finset ι)) => (h i).integrable
  refine ⟨fun ω => div_nonneg (Finset.sum_nonneg fun i _ => (h i).nonneg ω)
    (by positivity), (integrable_finsetSum _ hint).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hint, div_le_one (by positivity)]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).expectation

/-- Rejecting at `1 / α` costs at most `α`. -/
theorem EValue.reject [IsProbabilityMeasure μ] {E : Ω → ℝ} (h : EValue μ E) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | 1 / α ≤ E ω} ≤ α := by
  have hle := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall h.nonneg) h.integrable (1 / α)).trans h.expectation
  rw [one_div]
  rwa [one_div, inv_mul_le_iff₀ hα, mul_one] at hle

/-- Evidence from a window that the draws themselves chose. Each window that could be chosen is
tested at a level of its own, and the levels add up. Nothing is said about how the choice was made. -/
theorem selected_window_evidence [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {E : ι → Ω → ℝ} (h : ∀ k, EValue μ (E k)) {α : ι → ℝ} (hα : ∀ k, 0 < α k) (chosen : Ω → ι) :
    μ.real {ω | 1 / α (chosen ω) ≤ E (chosen ω) ω} ≤ ∑ k, α k := by
  have hsub : {ω | 1 / α (chosen ω) ≤ E (chosen ω) ω} ⊆ ⋃ k, {ω | 1 / α k ≤ E k ω} :=
    fun ω hω => Set.mem_iUnion.2 ⟨chosen ω, hω⟩
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun k _ => (h k).reject (hα k)))

/-- Levels that fall by the factor `q` with every cut add up to at most `δ`, however many cuts there
could be. -/
theorem geometric_levels_le {q δ : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ k : Fin n, δ * ((1 - q) * q ^ (k : ℕ)) ≤ δ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => δ * ((1 - q) * q ^ k)), ← Finset.mul_sum,
    ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]
  exact mul_le_of_le_one_right hδ (sub_le_self _ (pow_nonneg hq.1 n))

/-- Ratios at the draws of one reference or chain. -/
structure Ratios (Ω : Type*) [MeasurableSpace Ω] where
  n : ℕ
  pos : 0 < n
  r : Fin n → Ω → ℝ
  nonneg : ∀ i ω, 0 ≤ r i ω
  meas : ∀ i, Measurable (r i)

namespace Ratios

/-- The expected product factors for independent draws. A positive product of means also
certifies integrability, since Lean's integral is zero on nonintegrable functions. -/
theorem product (s : Ratios Ω) (hi : iIndepFun s.r μ) {f : ℝ → ℝ} (hf : Measurable f)
    {e : ℝ} (he : 0 < e) (hm : ∀ i, ∫ ω, f (s.r i ω) ∂μ = e) :
    Integrable (fun ω => ∏ i, f (s.r i ω)) μ ∧ (∫ ω, ∏ i, f (s.r i ω) ∂μ) = e ^ s.n := by
  have h := hi.integral_fun_prod_comp (f := fun _ => f)
    (fun i => (s.meas i).aemeasurable) (fun _ => hf.aestronglyMeasurable)
  simp only [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine ⟨?_, h⟩
  by_contra hn
  exact (pow_pos he s.n).ne' (h.symm.trans (integral_undef hn))

/-- The importance ratio has mean equal to total mass under a full-support reference. -/
def Reference (s : Ratios Ω) (μ : Measure Ω) (Z : ℝ) : Prop :=
  iIndepFun s.r μ ∧ ∀ i, μ[s.r i] = Z

/-- Bet a fraction `t` on each importance ratio. -/
def lowerBet (s : Ratios Ω) (t Z : ℝ) (ω : Ω) : ℝ :=
  ∏ i, (1 - t + t * s.r i ω / Z)

/-- At the true total mass each product has mean one. -/
theorem lowerBet_valid [IsProbabilityMeasure μ] (s : Ratios Ω) {Z t : ℝ} (href : s.Reference μ Z)
    (hZ : 0 < Z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : EValue μ (s.lowerBet t Z) := by
  have h := s.product href.1 (f := fun r => 1 - t + t * r / Z) (by fun_prop) one_pos
    (fun i => by
      have hi : Integrable (s.r i) μ := by
        by_contra hn
        exact hZ.ne' ((href.2 i).symm.trans (integral_undef hn))
      rw [integral_add (integrable_const _) ((hi.const_mul _).div_const _),
        integral_div, integral_const_mul, href.2, mul_div_cancel_right₀ _ hZ.ne']
      simp)
  refine ⟨fun ω => Finset.prod_nonneg fun i _ => add_nonneg (sub_nonneg.mpr ht.2)
    (div_nonneg (mul_nonneg ht.1 (s.nonneg i ω)) hZ.le), h.1, ?_⟩
  simpa [lowerBet] using h.2.le

/-- Decreasing the proposed total mass increases the evidence against it. -/
theorem lowerBet_anti (s : Ratios Ω) {Z W t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hZ : 0 < Z) (hle : Z ≤ W) (ω : Ω) : s.lowerBet t W ω ≤ s.lowerBet t Z ω := by
  have hn := fun i => mul_nonneg ht.1 (s.nonneg i ω)
  exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (sub_nonneg.mpr ht.2)
    (div_nonneg (hn i) (hZ.le.trans hle))) fun i _ =>
      add_le_add_right (div_le_div_of_nonneg_left (hn i) hZ hle) _

end Ratios
/-- For unequal chain lengths use a common fixed count `n` no larger than any length.
Betting `n` times the average log factor is dominated by shrinking each bet by `n / N`. -/
theorem geometric_bet_le {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    {n : ℝ} (hn : 0 < n) (hle : n ≤ N) :
    exp (n / N * ∑ i, log (1 + x i)) ≤ ∏ i, (1 + n / N * x i) := by
  have hp := hn.trans_le hle
  have hr : n / N ≤ 1 := (div_le_one hp).mpr hle
  have hr0 := (div_pos hn hp).le
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
    (show 1 + x i ∈ Set.Ioi (0 : ℝ) from
      Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg one_pos (hx i)))
    (sub_nonneg.mpr hr) hr0 (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
  rw [show 1 - n / N + n / N * (1 + x i) = 1 + n / N * x i by ring] at h
  exact (exp_le_exp.mpr h).trans_eq (exp_log (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hr0 (hx i))))

/-- Use a common scale `c = a Z m / n` for all chains. Here `a = exp(-b)` is below one. -/
def qFactor (a c r : ℝ) : ℝ := 1 - (1 - a) * (r / (r + c))

def pGain (a c r : ℝ) : ℝ := (1 / a - 1) * (c / (r + c))

variable {a c : ℝ}

/-- A reference draw multiplies the product by a factor between `a` and one. -/
theorem qFactor_bounds (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {r : ℝ} (hr : 0 ≤ r) : qFactor a c r ∈ Set.Icc a 1 := by
  have he : r / (r + c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold qFactor
  have h := sub_nonneg.mpr ha.2.le
  constructor
  · linarith [mul_le_mul_of_nonneg_left he h]
  · exact sub_le_self _ (mul_nonneg h (by positivity))

/-- A chain draw can only increase the product. -/
theorem pGain_nonneg (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pGain a c r :=
  mul_nonneg (sub_nonneg.mpr ((one_le_div ha.1).mpr ha.2.le)) (by positivity)

/-- The two factors as evaluated in log space, with `a = exp(-b)` and `h = Z m / n`. -/
theorem bridge_factors {r h a : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (ha : 0 < a) :
    qFactor a (a * h) r = (1 + r / h) / (1 + 1 / a * (r / h)) ∧
    1 + pGain a (a * h) r = (1 + r / h) / (a + r / h) := by
  unfold qFactor pGain
  constructor <;> field_simp <;> ring

/-- Repeating each independent draw the same number of times leaves the chain's average
log factor unchanged. Count the independent draws only. -/
theorem repeat_mean_eq {N L : ℕ} (hL : 0 < L) (x : Fin N → ℝ) :
    (∑ i, ∑ _j : Fin L, x i) / ((N : ℝ) * L) = (∑ i, x i) / N := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [mul_comm (N : ℝ), mul_div_mul_left _ _ (Nat.cast_pos.mpr hL).ne']

/-- Each chain contributes the common count times its own mean log factor. -/
def chainBet (s : Ratios Ω) (a c n : ℝ) (ω : Ω) : ℝ :=
  exp (n / s.n * ∑ i, log (1 + pGain a c (s.r i ω)))

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Minimize over chains separately for each bet, before averaging over the bets. -/
def upperBet (Q : Ratios Ω) (P : κ → Ratios Ω) (n a Z : ℝ) (ω : Ω) : ℝ :=
  let c := a * Z * Q.n / n
  (∏ i, qFactor a c (Q.r i ω)) * ⨅ k, chainBet (P k) a c n ω

/-- Only the basin under test needs representative chains. The mixture weights need not be
known. The last inequality follows from `basin_bridge_le` for a mixture giving its basin law. -/
structure BasinSample (μ : Measure Ω) (Q : Ratios Ω) (P : κ → Ratios Ω) (Z n : ℝ) where
  pos : 0 < n
  count : ∀ k, n ≤ (P k).n
  qIndep : iIndepFun Q.r μ
  pIndep : ∀ k, iIndepFun (P k).r μ
  separate : ∀ k, IndepFun (fun ω i => Q.r i ω) (fun ω i => (P k).r i ω) μ
  w : κ → ℝ
  nonneg : ∀ k, 0 ≤ w k
  total : ∑ k, w k = 1
  A : ℝ → ℝ
  B : κ → ℝ → ℝ
  qMean : ∀ c, 0 < c → ∀ i, (∫ ω, Q.r i ω / (Q.r i ω + c) ∂μ) = A c
  pMean : ∀ c, 0 < c → ∀ k i, (∫ ω, c / ((P k).r i ω + c) ∂μ) = B k c
  bridge : ∀ c, 0 < c → Z / c * (∑ k, w k * B k c) ≤ A c

/-- The upper test is increasing in candidate mass. -/
theorem upperBet_mono (Q : Ratios Ω) (P : κ → Ratios Ω) {Z W n : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hn : 0 < n) (hZ : 0 < Z) (hle : Z ≤ W) (ω : Ω) :
    upperBet Q P n a Z ω ≤ upperBet Q P n a W ω := by
  let c := a * Z * Q.n / n
  let d := a * W * Q.n / n
  have ha0 := ha.1
  have hm := Q.pos
  have hc : 0 < c := by unfold c; positivity
  have hcd : c ≤ d := by unfold c d; gcongr
  have hd := hc.trans_le hcd
  have hq := fun i => ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1
  refine mul_le_mul ?_ ?_ (le_ciInf fun _ => (exp_pos _).le)
    (Finset.prod_nonneg fun i _ => ha0.le.trans (qFactor_bounds ha hd (Q.nonneg i ω)).1)
  · refine Finset.prod_le_prod₀ (fun i _ => hq i) fun i _ => ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (Q.nonneg i ω) (add_pos_of_nonneg_of_pos (Q.nonneg i ω) hc)
      (add_le_add_right hcd _)) (sub_nonneg.mpr ha.2.le)) _
  · refine le_ciInf fun k => (ciInf_le (Finite.bddBelow_range _) k).trans ?_
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    have hr := (P k).nonneg i ω
    refine log_le_log (add_pos_of_pos_of_nonneg one_pos (pGain_nonneg ha hc hr))
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_
        (sub_nonneg.mpr ((one_le_div ha.1).mpr ha.2.le))) _)
    change c / (_ + c) ≤ d / (_ + d)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

variable [IsProbabilityMeasure μ] {Q : Ratios Ω} {P : κ → Ratios Ω} {Z n : ℝ}

omit [Nonempty κ] in
/-- The product of reference factors has expectation `(1 - (1-a) A)^m`. -/
theorem BasinSample.qProduct (s : BasinSample μ Q P Z n) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    Integrable (fun ω => ∏ i, qFactor a c (Q.r i ω)) μ ∧
      (∫ ω, ∏ i, qFactor a c (Q.r i ω) ∂μ) = (1 - (1 - a) * s.A c) ^ Q.n ∧
      0 < 1 - (1 - a) * s.A c := by
  have hint (i : Fin Q.n) : Integrable (fun ω => Q.r i ω / (Q.r i ω + c)) μ := by
    have := Q.meas i
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    have := Q.nonneg i ω
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hmean (i : Fin Q.n) :
      (∫ ω, qFactor a c (Q.r i ω) ∂μ) = 1 - (1 - a) * s.A c := by
    unfold qFactor
    rw [integral_sub (integrable_const _) ((hint i).const_mul _),
      integral_const_mul, s.qMean c hc]
    simp
  let j : Fin Q.n := ⟨0, Q.pos⟩
  have hp : 0 < 1 - (1 - a) * s.A c := by
    rw [← hmean j]
    have h := integral_mono (μ := μ) (integrable_const a)
      ((integrable_const (1 : ℝ)).sub ((hint j).const_mul (1 - a)))
      (fun ω => (qFactor_bounds ha hc (Q.nonneg j ω)).1)
    exact ha.1.trans_le (by simpa [qFactor] using h)
  have h := Q.product s.qIndep (f := qFactor a c) (by unfold qFactor; fun_prop) hp hmean
  exact ⟨h.1, h.2, hp⟩

/-- Shrink the gains by the fraction of the chain counted in the test. -/
def adjusted (p : Ratios Ω) (a c n : ℝ) (ω : Ω) : ℝ :=
  ∏ i, (1 + n / p.n * pGain a c (p.r i ω))

omit [Nonempty κ] in
/-- The expected product for one chain after shrinking its gains. -/
theorem BasinSample.pProduct (s : BasinSample μ Q P Z n) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (k : κ) :
    Integrable (adjusted (P k) a c n) μ ∧
      μ[adjusted (P k) a c n] = (1 + n / (P k).n * ((1 / a - 1) * s.B k c)) ^ (P k).n ∧
      0 < 1 + n / (P k).n * ((1 / a - 1) * s.B k c) := by
  have hint (i : Fin (P k).n) :
      Integrable (fun ω => c / ((P k).r i ω + c)) μ := by
    have := (P k).meas i
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    have := (P k).nonneg i ω
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hb : 0 ≤ s.B k c := by
    rw [← s.pMean c hc k ⟨0, (P k).pos⟩]
    exact integral_nonneg fun ω => div_nonneg hc.le (add_nonneg ((P k).nonneg _ ω) hc.le)
  have hn := s.pos
  have hu := sub_nonneg.mpr ((one_le_div ha.1).mpr ha.2.le)
  have hp : 0 < 1 + n / (P k).n * ((1 / a - 1) * s.B k c) := by positivity
  have h := (P k).product (s.pIndep k)
    (f := fun r => 1 + n / (P k).n * pGain a c r) (by unfold pGain; fun_prop) hp
    (fun i => by
      unfold pGain
      rw [integral_add (integrable_const _) (((hint i).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, s.pMean c hc]
      simp)
  exact ⟨h.1, h.2, hp⟩

/-- The expected gains cancel the losses in the exponential bound. -/
theorem bridge_product_le {A B Z n : ℝ} {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hZ : 0 < Z) (hn : 0 < n)
    (hB : Z / (a * Z * m / n) * B ≤ A) (hq0 : 0 < 1 - (1 - a) * A)
    (hp0 : 0 < 1 + n / l * ((1 / a - 1) * B)) :
    (1 - (1 - a) * A) ^ m * (1 + n / l * ((1 / a - 1) * B)) ^ l ≤ 1 := by
  have ha0 := ha.1
  have hcancel : l * (n / l * ((1 / a - 1) * B)) =
      m * (1 - a) * (Z / (a * Z * m / n) * B) := by
    field_simp
  have hsum := mul_le_mul_of_nonneg_left hB
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr ha.2.le))
  calc _ ≤ exp (-(1 - a) * A) ^ m *
          exp (n / l * ((1 / a - 1) * B)) ^ l := by
        apply mul_le_mul _ _ (pow_nonneg hp0.le _) (by positivity)
        · apply pow_le_pow_left₀ hq0.le
          linarith [add_one_le_exp (-(1 - a) * A)]
        · apply pow_le_pow_left₀ hp0.le
          rw [add_comm]
          exact add_one_le_exp _
    _ ≤ 1 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_one_iff, hcancel]
        linarith

omit [Nonempty κ] in
/-- The minimum over chains is measurable, so the test can be conditioned on the fit. -/
theorem upperBet_measurable (Q : Ratios Ω) (P : κ → Ratios Ω) (n a Z : ℝ) :
    Measurable (upperBet Q P n a Z) := by
  let c := a * Z * Q.n / n
  have hq : Measurable fun ω => ∏ i, qFactor a c (Q.r i ω) :=
    Finset.measurable_fun_prod Finset.univ (f := fun i ω => qFactor a c (Q.r i ω))
      fun i _ => (show Measurable (qFactor a c) by unfold qFactor; fun_prop).comp (Q.meas i)
  have hp (k : κ) : Measurable (chainBet (P k) a c n) := by
    have := (P k).meas
    unfold chainBet pGain
    fun_prop
  exact hq.mul (Measurable.iInf hp)

omit [Nonempty κ] in
/-- Independence of the reference and the chain lets us multiply their expectations. -/
theorem BasinSample.joint (s : BasinSample μ Q P Z n) (hZ : 0 < Z)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (k : κ) (hcdef : c = a * Z * Q.n / n)
    (hB : Z / c * s.B k c ≤ s.A c) :
    let q := fun ω => ∏ i, qFactor a c (Q.r i ω)
    let p := adjusted (P k) a c n
    Integrable (q * p) μ ∧ μ[q * p] ≤ 1 := by
  have ha0 := ha.1
  have hn := s.pos
  have hm := Q.pos
  have hc : 0 < c := by rw [hcdef]; positivity
  let q := fun ω => ∏ i, qFactor a c (Q.r i ω)
  let p := adjusted (P k) a c n
  have hi := (s.separate k).comp
    (φ := fun r => ∏ i, qFactor a c (r i))
    (ψ := fun r => ∏ i, (1 + n / (P k).n * pGain a c (r i)))
    (by unfold qFactor; fun_prop) (by unfold pGain; fun_prop)
  change IndepFun q p μ at hi
  obtain ⟨hq, hqeq, hq0⟩ := s.qProduct ha hc
  obtain ⟨hp, hpeq, hp0⟩ := s.pProduct ha hc k
  change Integrable q μ at hq
  change Integrable p μ at hp
  change μ[q] = _ at hqeq
  change μ[p] = _ at hpeq
  have hint : Integrable (q * p) μ := hi.integrable_mul hq hp
  refine ⟨hint, ?_⟩
  have hEq : μ[q * p] = μ[q] * μ[p] :=
    hi.integral_mul_eq_mul_integral hq.aestronglyMeasurable hp.aestronglyMeasurable
  change μ[q * p] ≤ 1
  refine hEq.trans_le ((congrArg₂ (· * ·) hqeq hpeq).trans_le ?_)
  conv at hB => lhs; lhs; rhs; rw [hcdef]
  exact bridge_product_le hm (P k).pos ha hZ hn hB hq0 hp0

/-- The expected losses on reference draws pay for the expected gains on one chain.
The chain can depend on the bet, but is chosen from true means, before seeing the draws. -/
theorem upperBet_valid (s : BasinSample μ Q P Z n) (hZ : 0 < Z)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : EValue μ (upperBet Q P n a Z) := by
  let c := a * Z * Q.n / n
  have ha0 := ha.1
  have hn := s.pos
  have hm := Q.pos
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j => s.B j c)
    Finset.univ_nonempty
  have hB : Z / c * s.B k c ≤ s.A c := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (s.bridge c hc)
    calc s.B k c = ∑ j, s.w j * s.B k c := by rw [← Finset.sum_mul, s.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (s.nonneg j)
  let q := fun ω => ∏ i, qFactor a c (Q.r i ω)
  let p := adjusted (P k) a c n
  obtain ⟨hint, hval⟩ := s.joint hZ ha k rfl hB
  have hqnn (ω : Ω) : 0 ≤ q ω := Finset.prod_nonneg fun i _ =>
    ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1
  have hnn : ∀ ω, 0 ≤ upperBet Q P n a Z ω := fun ω =>
    mul_nonneg (hqnn ω) (le_ciInf fun _ => (exp_pos _).le)
  have hle (ω : Ω) : upperBet Q P n a Z ω ≤ (q * p) ω := by
    refine mul_le_mul_of_nonneg_left
      ((ciInf_le (Finite.bddBelow_range (fun j => chainBet (P j) a c n ω)) k).trans ?_)
      (hqnn ω)
    exact geometric_bet_le _ (fun i => pGain_nonneg ha hc ((P k).nonneg i ω)) hn (s.count k)
  have hmeas := upperBet_measurable Q P n a Z
  have hI : Integrable (upperBet Q P n a Z) μ :=
    hint.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      exact hle ω)
  exact ⟨hnn, hI, (integral_mono hI hint hle).trans hval⟩

end Evidence

/-! ## 4. The cost of dropping basins -/

section Dropping

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Each upper bound is compared to the same lower bound on total mass. -/
theorem dropped_mass_le {Z upper : ι → ℝ} {dropped : Finset ι} {τ T lower : ℝ}
    (hZ : ∀ i, 0 < Z i) (hT : 0 < T) (hlower : lower ≤ log T)
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    ∑ i ∈ dropped, Z i ≤ dropped.card * exp (-τ) * T := by
  have hone : ∀ i ∈ dropped, Z i ≤ exp (-τ) * T := fun i hi => by
    have h : log (Z i) ≤ -τ + log T := by linarith [hupper i hi, hrule i hi]
    calc Z i = exp (log (Z i)) := (exp_log (hZ i)).symm
      _ ≤ exp (-τ + log T) := exp_le_exp.mpr h
      _ = exp (-τ) * T := by rw [exp_add, exp_log hT]
  calc ∑ i ∈ dropped, Z i ≤ ∑ _i ∈ dropped, exp (-τ) * T := Finset.sum_le_sum hone
    _ = dropped.card * exp (-τ) * T := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
/-- The dropped basins hold at most the share `K exp(-τ)` of the whole mass. -/
theorem dropped_share_le {Z upper : ι → ℝ} {dropped : Finset ι} {τ T lower : ℝ}
    (hZ : ∀ i, 0 < Z i) (hT : 0 < T) (hlower : lower ≤ log T)
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    (∑ i ∈ dropped, Z i) / T ≤ dropped.card * exp (-τ) :=
  (div_le_iff₀ hT).mpr (dropped_mass_le hZ hT hlower hupper hrule)

/-- Sampling only the kept basins moves the posterior mean of a function bounded by `M`, with
means `f i` within the basins, by at most `2 M` times the dropped share. -/
theorem dropped_expectation_error {Z f : ι → ℝ} {all dropped : Finset ι} {M : ℝ}
    (hsub : dropped ⊆ all) (hkept : (all \ dropped).Nonempty) (hZ : ∀ i, 0 < Z i)
    (hf : ∀ i, |f i| ≤ M) :
    |(∑ i ∈ all, Z i * f i) / ∑ i ∈ all, Z i -
        (∑ i ∈ all \ dropped, Z i * f i) / ∑ i ∈ all \ dropped, Z i| ≤
      2 * M * ((∑ i ∈ dropped, Z i) / ∑ i ∈ all, Z i) := by
  set D := ∑ i ∈ dropped, Z i with hD
  set K := ∑ i ∈ all \ dropped, Z i with hK
  set FD := ∑ i ∈ dropped, Z i * f i with hFD
  set FK := ∑ i ∈ all \ dropped, Z i * f i with hFK
  have hKpos : 0 < K := Finset.sum_pos (fun i _ => hZ i) hkept
  have hDnn : 0 ≤ D := Finset.sum_nonneg fun i _ => (hZ i).le
  have hZsum : ∑ i ∈ all, Z i = K + D := (Finset.sum_sdiff hsub).symm
  have hFsum : ∑ i ∈ all, Z i * f i = FK + FD := (Finset.sum_sdiff hsub).symm
  have habs : ∀ s : Finset ι, |∑ i ∈ s, Z i * f i| ≤ M * ∑ i ∈ s, Z i := fun s => by
    calc |∑ i ∈ s, Z i * f i| ≤ ∑ i ∈ s, |Z i * f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, M * Z i := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_pos (hZ i), mul_comm]
          exact mul_le_mul_of_nonneg_right (hf i) (hZ i).le
      _ = M * ∑ i ∈ s, Z i := by rw [Finset.mul_sum]
  have h1 : |FD| ≤ M * D := habs dropped
  have h2 : |FK| ≤ M * K := habs (all \ dropped)
  have htot : 0 < K + D := by linarith
  have hdiff : (FK + FD) / (K + D) - FK / K = (FD - FK / K * D) / (K + D) := by
    field_simp
    ring
  have hratio : |FK / K| ≤ M := by
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    exact h2
  rw [hZsum, hFsum, hdiff, abs_div, abs_of_pos htot, ← mul_div_assoc]
  gcongr
  calc |FD - FK / K * D| ≤ |FD| + |FK / K * D| := abs_sub _ _
    _ ≤ M * D + M * D := by
        rw [abs_mul, abs_of_nonneg hDnn]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right hratio hDnn)
    _ = 2 * M * D := by ring

/-- What the rule costs in total. -/
theorem dropped_expectation_error_le {Z f upper : ι → ℝ} {all dropped : Finset ι} {b : ι}
    {τ M lower : ℝ} (hsub : dropped ⊆ all) (hb : b ∈ all \ dropped) (hZ : ∀ i, 0 < Z i)
    (hf : ∀ i, |f i| ≤ M) (hlower : lower ≤ log (∑ i ∈ all, Z i))
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    |(∑ i ∈ all, Z i * f i) / ∑ i ∈ all, Z i -
        (∑ i ∈ all \ dropped, Z i * f i) / ∑ i ∈ all \ dropped, Z i| ≤
      2 * M * (dropped.card * exp (-τ)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf b)
  have hT := (hZ b).trans_le (Finset.single_le_sum (f := Z)
    (fun i _ => (hZ i).le) (Finset.mem_sdiff.mp hb).1)
  exact (dropped_expectation_error hsub ⟨b, hb⟩ hZ hf).trans (mul_le_mul_of_nonneg_left
    (dropped_share_le hZ hT hlower hupper hrule) (by positivity))

end Dropping

/-- `numenomics_kernels::basin_evidence::basin_evidence_excludes`, whose compiled MIR is verified
against the same definition with `cargo anneal`. -/
def basinEvidenceExcludes (gap margin threshold : ℕ) : ℕ :=
  if threshold + margin < gap then 1 else 0

/-- The integer rule implies the log gap needed for a drop. The gap is clamped at zero,
and the margin covers any upward rounding in milli-nats. -/
theorem basinEvidenceExcludes_sound {lower upper τ : ℝ} {gap margin threshold : ℕ}
    (hgap : (gap : ℝ) ≤ max 0 (1000 * (lower - upper) + margin))
    (hthreshold : 1000 * τ ≤ threshold)
    (hrule : basinEvidenceExcludes gap margin threshold = 1) :
    upper + τ < lower := by
  unfold basinEvidenceExcludes at hrule
  split at hrule
  · rename_i h
    have h' : (threshold : ℝ) + margin < gap := by exact_mod_cast h
    rcases lt_max_iff.mp (h'.trans_le hgap) with hz | hpos
    · exact absurd hz (not_lt.mpr (by positivity))
    · linarith
  · exact absurd hrule (by norm_num)

/-! ## 5. The probability of a wrong drop -/

section WrongDrop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {κ : Type*} [Fintype κ] [Nonempty κ] {Q : Ratios Ω} {P : κ → Ratios Ω} {Z n : ℝ}

/-- The sampling assumptions can hold conditional on the fit. Each test can condition on
a different part of the experiment. A constant kernel covers a fixed reference. -/
def GivenFit (μ : Measure Ω) (H : Measure Ω → Prop) : Prop :=
  ∃ K : Ω → Measure Ω, AEMeasurable K μ ∧ μ.bind K = μ ∧
    ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧ H (K ω)

/-- Integrate a conditional test bound over its own fitting data. -/
theorem GivenFit.reject {H : Measure Ω → Prop} (fit : GivenFit μ H) {E : Ω → ℝ}
    (hm : Measurable E) (hv : ∀ ν : Measure Ω, IsProbabilityMeasure ν → H ν → EValue ν E)
    {α : ℝ} (hα : 0 < α) : μ.real {ω | 1 / α ≤ E ω} ≤ α := by
  obtain ⟨K, hK, hbind, h⟩ := fit
  apply ENNReal.toReal_le_of_le_ofReal hα.le
  refine le_trans (le_of_eq (congrArg (fun ρ : Measure Ω => ρ {ω | 1 / α ≤ E ω})
    hbind.symm)) ?_
  refine (Measure.bind_apply_le hK (measurableSet_le measurable_const hm)).trans ?_
  calc _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal α ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with ω hω
        have := hω.1
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα.le).mpr
          ((hv _ hω.1 hω.2).reject hα)
    _ = _ := by simp

variable {ι T J : Type*} [Fintype ι] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]

/-- At the lower endpoint the average product reaches `1 / α`. The point estimate is unused. -/
def lowerTest (R : Ratios Ω) (t : T → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, R.lowerBet (t j) Z ω) / Fintype.card T

/-- At the upper endpoint the average product reaches `1 / β`. -/
def upperTest (Q : Ratios Ω) (P : κ → Ratios Ω) (n : ℝ) (a : J → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, upperBet Q P n (a j) Z ω) / Fintype.card J

/-- The probability of dropping a basin above the share threshold. Charge each fitted reference
its own `α i` for the total mass and one half of the tested basin `β` for its upper bound.
The upper endpoint can be widened to the maximum over halves. Other basins need no chain model.
The endpoint conditions are required only on a drop, so failed fits can abstain. -/
theorem wrong_drop_measure_le {W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (BasinSample ν Q P W n))) (hn : 0 < n)
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTest Q P n a (exp (upper ω)) ω) :
    μ.real {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ δ := by
  let L := fun i => {ω | 1 / α i ≤ lowerTest (R i) t Z ω}
  let U := {ω | 1 / β ≤ upperTest Q P n a W ω}
  have hL (i : ι) : μ.real (L i) ≤ α i := by
    refine (href i).reject ?_ ?_ (hα i)
    · have := (R i).meas
      unfold lowerTest Ratios.lowerBet
      fun_prop
    · intro ν hν h
      exact EValue.average (fun j => (R i).lowerBet_valid h hZ (ht j))
  have hU : μ.real U ≤ β := by
    refine hbasin.reject ?_ ?_ hβ
    · exact (Finset.measurable_fun_sum Finset.univ
        (f := fun j => upperBet Q P n (a j) W) fun j _ =>
          upperBet_measurable Q P n (a j) W).div_const _
    · rintro ν hν ⟨s⟩
      exact EValue.average (fun j => upperBet_valid s hW (ha j))
  have hsub : {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ⊆ (⋃ i, L i) ∪ U := by
    rintro ω ⟨hd, hw⟩
    by_cases hz : Z ≤ exp (lower ω)
    · obtain ⟨i, hi⟩ := hl ω hd
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi.trans (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => (R i).lowerBet_anti (ht j) hZ hz ω) (by positivity))⟩)
    · have he : exp (upper ω) ≤ W := by
        refine le_trans ?_ hw.le
        calc exp (upper ω) = exp (-τ) * exp (upper ω + τ) := by rw [← exp_add]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd.le).trans (le_of_not_ge hz))
            (exp_pos _).le
      exact Or.inr ((hu ω hd).trans (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => upperBet_mono Q P (ha j) hn (exp_pos _) he ω)
        (by positivity)))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_iUnion_fintype_le L).trans
      (Finset.sum_le_sum fun i _ => hL i)) hU).trans hδ))

end WrongDrop

/-- Averaging the draws of all chains is no substitute. If two chains sit in parts of a basin that
differ, the mean of their draws can exceed the expectation over the basin by any factor, so that
the mass comes out too small by any number of nats, however many draws there are. -/
theorem pooled_mean_unbounded (B : ℝ) :
    ∃ w e : Fin 2 → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ (∀ k, 0 < e k ∧ e k < 1) ∧
      B < log ((∑ k, e k) / 2) - log (∑ k, w k * e k) := by
  -- the first part holds all but `x / 4` of the mass, and its chain all but none of the mean
  set x := exp (-(|B| + 2)) with hx
  have hx0 : 0 < x := exp_pos _
  have hx1 : x < 1 := by
    rw [hx, exp_lt_one_iff]
    linarith [abs_nonneg B]
  refine ⟨![1 - x / 4, x / 4], ![x / 4, 1 / 2], ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · intro k
    fin_cases k
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsmall : (1 - x / 4) * (x / 4) + x / 4 * (1 / 2) ≤ x * (1 / 2) := by nlinarith
    have hpos : 0 < (1 - x / 4) * (x / 4) + x / 4 * (1 / 2) := by nlinarith
    have h1 : log ((1 - x / 4) * (x / 4) + x / 4 * (1 / 2)) ≤ -(|B| + 2) + log (1 / 2) := by
      refine (log_le_log hpos hsmall).trans (le_of_eq ?_)
      rw [log_mul hx0.ne' (by norm_num), hx, log_exp]
    have h2 : log (1 / 4) ≤ log ((x / 4 + 1 / 2) / 2) := log_le_log (by norm_num) (by linarith)
    have h3 : log (1 / 4 : ℝ) = log (1 / 2) + log (1 / 2) := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 : -1 < log (1 / 2 : ℝ) := by
      rw [one_div, log_inv]
      linarith [log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]
    linarith [le_abs_self B]

/-! ## 6. Overlap and divergence -/

section Overlap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The share of mass that basin and reference have in common, in the sense that sets the
variance of the optimal bridge: the harmonic mean of the two densities, integrated. -/
def overlap (μ : Measure Ω) (p q : Ω → ℝ) : ℝ := ∫ x, 2 * p x * q x / (p x + q x) ∂μ

/-- `2 p q / (p + q) ≥ 2 u √(p q) - u² (p + q) / 2` for every `u`, by completing the square. -/
theorem overlap_ge_affinity_sq {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (ho : Integrable (fun x => 2 * p x * q x / (p x + q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    (∫ x, √(p x * q x) ∂μ) ^ 2 ≤ overlap μ p q := by
  set u := ∫ x, √(p x * q x) ∂μ with hu
  have hpt : ∀ x, 2 * u * √(p x * q x) - u ^ 2 / 2 * (p x + q x) ≤
      2 * p x * q x / (p x + q x) := fun x => by
    have hsum : 0 < p x + q x := add_pos (hp x) (hq x)
    have hsq : √(p x * q x) ^ 2 = p x * q x := sq_sqrt (mul_pos (hp x) (hq x)).le
    rw [le_div_iff₀ hsum]
    nlinarith [sq_nonneg (2 * √(p x * q x) - u * (p x + q x))]
  have hleft : Integrable (fun x => 2 * u * √(p x * q x) - u ^ 2 / 2 * (p x + q x)) μ :=
    (hs.const_mul _).sub ((hpi.add hqi).const_mul _)
  have h := integral_mono hleft ho hpt
  have hval : ∫ x, (2 * u * √(p x * q x) - u ^ 2 / 2 * (p x + q x)) ∂μ = u ^ 2 := by
    have hadd : Integrable (fun x => u ^ 2 / 2 * (p x + q x)) μ := (hpi.add hqi).const_mul _
    rw [integral_sub (hs.const_mul _) hadd, integral_const_mul, integral_const_mul,
      integral_add hpi hqi, hp1, hq1, ← hu]
    ring
  rw [hval] at h
  exact h

/-- `∫ √(p q) ≥ exp(-KL(p ‖ q) / 2)`. -/
theorem exp_neg_half_kl_le_affinity {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hp1 : ∫ x, p x ∂μ = 1)
    (hkl : Integrable (fun x => p x * log (p x / q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    exp (-(∫ x, p x * log (p x / q x) ∂μ) / 2) ≤ ∫ x, √(p x * q x) ∂μ := by
  set k := ∫ x, p x * log (p x / q x) ∂μ with hk
  set m := exp (-k / 2) with hm
  -- the tangent of `exp` at `-k / 2`, at the point `-log(p / q) / 2`
  have hpt : ∀ x, m * (1 + k / 2) * p x - m / 2 * (p x * log (p x / q x)) ≤ √(p x * q x) :=
    fun x => by
    have hroot : √(p x * q x) = p x * exp (-log (p x / q x) / 2) := by
      have hsq : (p x * exp (-log (p x / q x) / 2)) ^ 2 = p x * q x := by
        rw [mul_pow, ← exp_natCast_mul]
        have : ((2 : ℕ) : ℝ) * (-log (p x / q x) / 2) = log (q x / p x) := by
          rw [← inv_div (p x), log_inv]; push_cast; ring
        rw [this, exp_log (div_pos (hq x) (hp x))]
        have := (hp x).ne'
        field_simp
      rw [← hsq, sqrt_sq (mul_pos (hp x) (exp_pos _)).le]
    have htan : m * (1 + (-log (p x / q x) / 2 + k / 2)) ≤ exp (-log (p x / q x) / 2) := by
      have h := add_one_le_exp (-log (p x / q x) / 2 + k / 2)
      calc m * (1 + (-log (p x / q x) / 2 + k / 2))
          ≤ m * exp (-log (p x / q x) / 2 + k / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = exp (-log (p x / q x) / 2) := by rw [hm, ← exp_add]; ring_nf
    rw [hroot]
    calc m * (1 + k / 2) * p x - m / 2 * (p x * log (p x / q x))
        = p x * (m * (1 + (-log (p x / q x) / 2 + k / 2))) := by ring
      _ ≤ p x * exp (-log (p x / q x) / 2) := mul_le_mul_of_nonneg_left htan (hp x).le
  have h := integral_mono ((hpi.const_mul _).sub (hkl.const_mul _)) hs hpt
  have hval : ∫ x, (m * (1 + k / 2) * p x - m / 2 * (p x * log (p x / q x))) ∂μ = m := by
    rw [integral_sub (hpi.const_mul _) (hkl.const_mul _), integral_const_mul, integral_const_mul,
      hp1, ← hk]
    ring
  simp only [Pi.sub_apply] at h
  rwa [hval] at h

/-- The overlap is at least `exp(-KL)`. For a Gaussian basin and the reference fitted to `n` of
its draws, the divergence is a function of `n` and the dimension only, which tells how many draws
to plan for. -/
theorem exp_neg_kl_le_overlap {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hkl : Integrable (fun x => p x * log (p x / q x)) μ)
    (ho : Integrable (fun x => 2 * p x * q x / (p x + q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    exp (-∫ x, p x * log (p x / q x) ∂μ) ≤ overlap μ p q := by
  refine le_trans ?_ (overlap_ge_affinity_sq hp hq hpi hqi hp1 hq1 ho hs)
  have h := exp_neg_half_kl_le_affinity hp hq hpi hp1 hkl hs
  calc exp (-∫ x, p x * log (p x / q x) ∂μ)
      = exp (-(∫ x, p x * log (p x / q x) ∂μ) / 2) ^ 2 := by
          rw [← exp_natCast_mul]; push_cast; ring_nf
    _ ≤ (∫ x, √(p x * q x) ∂μ) ^ 2 := pow_le_pow_left₀ (exp_pos _).le h 2

end Overlap

end Cascade.Transforms.BasinEvidence
