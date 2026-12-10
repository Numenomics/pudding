import CascadeVNext.Phase3PilotSpec
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cascade vNext Phase 3 Pilot — proofs of the six frozen targets

Proofs of the six frozen `Prop` targets of `CascadeVNext.Phase3PilotSpec`. Each theorem has
exactly the type of its frozen statement.

* `defensive_ess_floor_general` (T1): pointwise `p² / q_α ≤ p / (1 - α)` and monotonicity of the
  integral; the bound is dimension-free because no norm of `p`, `h` enters.
* `is_kahn_marshall_optimal` (T2) and `tv_le_half_sqrt_chi2` (T3): Cauchy–Schwarz in proposal
  form, `(∫ f)² ≤ ∫ f² / q` for `q > 0`, `∫ q = 1`, proved from `∫ (f/√q - (∫ f) √q)² ≥ 0`.
  T3 applies it to `f = |p - q|` and uses `|p - q|² / q = p² / q - 2p + q`.
* `suwa_todo_kernel_invariant` (T4): kernel algebra from global balance.
* `stratified_rao_blackwell_pythagoras` (T5): split all three variances over the partition and
  use the vanishing cell residual `∫_{A_k} (X - c_k) = 0`.
* `feynman_poe_dirichlet_norm_two` (T6): the Möbius change of variable
  `t = α A₁ / (α A₁ + (1 - α) A₂)` with derivative `A₁ A₂ / S²` turns the integrand into the
  Beta density, whose integral is `Γ(ν₁) Γ(ν₂) / Γ(ν₁ + ν₂)`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## T1. Dimension-free defensive IS efficiency floor -/

theorem defensive_ess_floor_general : CascadeVNext.Phase3PilotSpec.defensive_ess_floor_general := by
  intro Ω _ μ p h α hα0 hα1 hpint hp hh hIp hI2
  have hα' : 0 < 1 - α := sub_pos.mpr hα1
  have hαne : 1 - α ≠ 0 := ne_of_gt hα'
  refine le_trans (integral_mono_of_nonneg (g := fun x => 1 / (1 - α) * p x)
    (ae_of_all _ fun x => ?_) (hpint.const_mul _) (ae_of_all _ fun x => ?_)) ?_
  · exact div_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg (le_of_lt hα') (hp x)) (mul_nonneg hα0 (hh x)))
  · by_cases hpx : p x = 0
    · simp [hpx]
    · have hppos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hden : 0 < (1 - α) * p x + α * h x :=
        add_pos_of_pos_of_nonneg (mul_pos hα' hppos) (mul_nonneg hα0 (hh x))
      rw [div_le_iff₀ hden]
      have hid : 1 / (1 - α) * p x * ((1 - α) * p x + α * h x)
          = p x * p x + 1 / (1 - α) * p x * (α * h x) := by
        field_simp
      rw [hid]
      have hnonneg : 0 ≤ 1 / (1 - α) * p x * (α * h x) :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hα')) (hp x))
          (mul_nonneg hα0 (hh x))
      nlinarith
  · rw [integral_const_mul, hIp, mul_one]

/-! ## Helper: Cauchy–Schwarz in proposal form -/

/-- **Cauchy–Schwarz, proposal form.** For a strictly positive density `q` with `∫ q = 1`
and an integrable `f` with `f² / q` integrable, `(∫ f)² ≤ ∫ f² / q`: the integral of
`(f/√q - (∫ f) √q)²` is nonnegative and expands to `∫ f²/q - (∫ f)²`. -/
lemma pilot_integral_sq_le_integral_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f q : Ω → ℝ} (hq : ∀ x, 0 < q x) (hqint : Integrable q μ) (hq1 : ∫ x, q x ∂μ = 1)
    (hfint : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2 / q x) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 / q x ∂μ := by
  set Z := ∫ x, f x ∂μ with hZ
  have hsq : ∀ x, (f x / Real.sqrt (q x) - Z * Real.sqrt (q x)) ^ 2
      = f x ^ 2 / q x - 2 * Z * f x + Z ^ 2 * q x := by
    intro x
    have hs2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq x).le
    have hsne : Real.sqrt (q x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hq x)
    have h1 : (f x / Real.sqrt (q x)) ^ 2 = f x ^ 2 / q x := by rw [div_pow, hs2]
    have h2' : f x / Real.sqrt (q x) * (Z * Real.sqrt (q x)) = Z * f x := by field_simp
    have h2 : 2 * (f x / Real.sqrt (q x)) * (Z * Real.sqrt (q x)) = 2 * Z * f x := by
      rw [mul_assoc, h2', mul_assoc]
    have h3 : (Z * Real.sqrt (q x)) ^ 2 = Z ^ 2 * q x := by rw [mul_pow, hs2]
    rw [sub_sq, h1, h2, h3]
  have hint' : Integrable (fun x => f x ^ 2 / q x - 2 * Z * f x + Z ^ 2 * q x) μ :=
    (hf2.sub (hfint.const_mul (2 * Z))).add (hqint.const_mul (Z ^ 2))
  have hint : Integrable (fun x => (f x / Real.sqrt (q x) - Z * Real.sqrt (q x)) ^ 2) μ :=
    hint'.congr (Filter.Eventually.of_forall fun x => (hsq x).symm)
  have i1 : Integrable (fun x => f x ^ 2 / q x - 2 * Z * f x) μ := hf2.sub (hfint.const_mul (2 * Z))
  have i2 : Integrable (fun x => Z ^ 2 * q x) μ := hqint.const_mul (Z ^ 2)
  have i3 : Integrable (fun x => 2 * Z * f x) μ := hfint.const_mul (2 * Z)
  have hnonneg : 0 ≤ ∫ x, (f x / Real.sqrt (q x) - Z * Real.sqrt (q x)) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hI : ∫ x, (f x / Real.sqrt (q x) - Z * Real.sqrt (q x)) ^ 2 ∂μ
      = ∫ x, f x ^ 2 / q x ∂μ - 2 * Z * Z + Z ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_add i1 i2,
      integral_sub hf2 i3, integral_const_mul, integral_const_mul, hq1, ← hZ, mul_one]
  rw [hI] at hnonneg
  nlinarith

/-! ## T2. Kahn–Marshall importance sampling optimality -/

theorem is_kahn_marshall_optimal : CascadeVNext.Phase3PilotSpec.is_kahn_marshall_optimal := by
  intro Ω _ μ g q hg hq hgint hqint hq1 hg2
  refine ⟨pilot_integral_sq_le_integral_div μ hq hqint hq1 hgint hg2, ?_⟩
  intro hZpos
  dsimp only
  have hZne : (∫ x, g x ∂μ) ≠ 0 := ne_of_gt hZpos
  have hpt : ∀ x, g x ^ 2 / (g x / ∫ x, g x ∂μ) = (∫ x, g x ∂μ) * g x := by
    intro x
    by_cases hx : g x = 0
    · simp [hx]
    · have hx' : g x ≠ 0 := hx
      field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  ring

/-! ## T3. Exact χ²-to-TV error envelope -/

theorem tv_le_half_sqrt_chi2 : CascadeVNext.Phase3PilotSpec.tv_le_half_sqrt_chi2 := by
  intro Ω _ μ p q hp hq hpint hqint hp1 hq1 hp2
  have hfint : Integrable (fun x => |p x - q x|) μ := (hpint.sub hqint).abs
  have hpt : ∀ x, |p x - q x| ^ 2 / q x = p x ^ 2 / q x - 2 * p x + q x := by
    intro x
    have hq0 : q x ≠ 0 := (hq x).ne'
    rw [sq_abs]
    field_simp
    ring
  have h'sub : Integrable (fun x => p x ^ 2 / q x - 2 * p x) μ := hp2.sub (hpint.const_mul 2)
  have hf2 : Integrable (fun x => |p x - q x| ^ 2 / q x) μ :=
    (h'sub.add hqint).congr (Filter.Eventually.of_forall fun x => (hpt x).symm)
  have hI : (∫ x, |p x - q x| ^ 2 / q x ∂μ) = (∫ x, p x ^ 2 / q x ∂μ) - 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add h'sub hqint,
      integral_sub hp2 (hpint.const_mul 2), integral_const_mul, hp1, hq1]
    ring
  have hcs := pilot_integral_sq_le_integral_div μ hq hqint hq1 hfint hf2
  rw [hI] at hcs
  exact hcs

/-! ## T4. Kernel-level invariance of Suwa–Todo from global balance -/

theorem suwa_todo_kernel_invariant : CascadeVNext.Phase3PilotSpec.suwa_todo_kernel_invariant := by
  intro n w v hw hZpos hv hrw hcw
  dsimp only
  have hwi0 : ∀ i, w i = 0 → ∀ j, v i j = 0 := by
    intro i hi j
    have h1 : v i j ≤ ∑ j', v i j' := Finset.single_le_sum (fun j _ => hv i j) (Finset.mem_univ j)
    rw [hrw i, hi] at h1
    simpa using le_antisymm h1 (hv i j)
  have hwi : ∀ i, w i ≠ 0 → 0 < w i := fun i h => lt_of_le_of_ne (hw i) (Ne.symm h)
  have hPnn : ∀ i j, 0 ≤ Phase3PilotSpec.flowKernel w v i j := by
    intro i j
    by_cases h : w i = 0
    · have h1 : Phase3PilotSpec.flowKernel w v i j = if i = j then (1 : ℝ) else 0 := by
        unfold Phase3PilotSpec.flowKernel
        simp only [h, ↓reduceIte]
      rw [h1]
      split_ifs <;> norm_num
    · have h1 : Phase3PilotSpec.flowKernel w v i j = v i j / w i := by
        unfold Phase3PilotSpec.flowKernel
        simp only [h, ↓reduceIte]
      rw [h1]
      exact div_nonneg (hv i j) (le_of_lt (hwi i h))
  have hP1 : ∀ i, ∑ j, Phase3PilotSpec.flowKernel w v i j = 1 := by
    intro i
    have hPpt : ∀ j, Phase3PilotSpec.flowKernel w v i j
        = if w i = 0 then (if i = j then (1 : ℝ) else 0) else v i j / w i := fun _ => rfl
    simp_rw [hPpt]
    by_cases h : w i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [← Finset.sum_div, hrw i]
      exact div_self h
  have hinv : ∀ j, ∑ i, (w i / ∑ k, w k) * Phase3PilotSpec.flowKernel w v i j
      = w j / ∑ k, w k := by
    intro j
    have hterm : ∀ i, (w i / ∑ k, w k) * Phase3PilotSpec.flowKernel w v i j
        = v i j / ∑ k, w k := by
      intro i
      by_cases h : w i = 0
      · have h1 : Phase3PilotSpec.flowKernel w v i j = if i = j then (1 : ℝ) else 0 := by
          unfold Phase3PilotSpec.flowKernel
          simp only [h, ↓reduceIte]
        rw [h1, h, zero_div, hwi0 i h j, zero_div, zero_mul]
      · have h1 : Phase3PilotSpec.flowKernel w v i j = v i j / w i := by
          unfold Phase3PilotSpec.flowKernel
          simp only [h, ↓reduceIte]
        have hz : (∑ k, w k) ≠ 0 := hZpos.ne'
        have hw : w i ≠ 0 := h
        rw [h1]
        field_simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, hcw j]
  refine ⟨hPnn, hP1, hinv, ?_⟩
  intro f
  have hsplit : ∀ i, (w i / ∑ k, w k) * (∑ j, Phase3PilotSpec.flowKernel w v i j * f j)
      = ∑ j, ((w i / ∑ k, w k) * Phase3PilotSpec.flowKernel w v i j) * f j := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hinv j]

/-! ## T5. Stratified / Rao–Blackwell Pythagorean variance reduction -/

theorem stratified_rao_blackwell_pythagoras : CascadeVNext.Phase3PilotSpec.stratified_rao_blackwell_pythagoras := by
  intro Ω _ μ _ K A X hA hdis hcov hpos hX
  dsimp only
  set m := ∫ x, X x ∂μ with hm
  set Xhat := Phase3PilotSpec.partitionCondExp μ A X with hXhat
  set c : Fin K → ℝ := fun k => (∫ y in A k, X y ∂μ) / μ.real (A k) with hc
  -- integrability of `X` and of the squares of its affine shifts
  have hXint : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun x => X x ^ 2) μ := hX.integrable_sq
  have hsq : ∀ d : ℝ, Integrable (fun x => (X x - d) ^ 2) μ := by
    intro d
    have h' : Integrable (fun x => X x ^ 2 - 2 * d * X x + d ^ 2) μ :=
      (hX2.sub (hXint.const_mul (2 * d))).add (integrable_const (d ^ 2))
    exact h'.congr (Filter.Eventually.of_forall fun x => by ring)
  -- a partition of `univ` splits every integrable function
  have hpart : ∀ F : Ω → ℝ, Integrable F μ → (∫ x, F x ∂μ) = ∑ k, ∫ x in A k, F x ∂μ := by
    intro F hF
    have h := MeasureTheory.integral_iUnion (s := A) (f := F) hA hdis hF.integrableOn
    rw [hcov, MeasureTheory.setIntegral_univ, tsum_fintype] at h
    exact h
  -- constants on cells
  have hconst : ∀ k (d : ℝ), ∫ x in A k, d ∂μ = d * μ.real (A k) := by
    intro k d
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- `Xhat` is the cell mean on each cell
  have hdis' : ∀ i j : Fin K, i ≠ j → Disjoint (A i) (A j) := hdis
  have hXhat_mem : ∀ k, ∀ x ∈ A k, Xhat x = c k := by
    intro k x hx
    rw [hXhat]
    simp only [Phase3PilotSpec.partitionCondExp]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [Set.indicator_of_mem hx, hc]
    · intro j _ hj
      exact Set.indicator_of_notMem
        (fun hxj => Set.disjoint_left.mp (hdis' j k hj) hxj hx) _
  have hcellmean : ∀ k, c k * μ.real (A k) = ∫ x in A k, X x ∂μ := by
    intro k
    simp only [hc]
    exact div_mul_cancel₀ _ (ne_of_gt (hpos k))
  -- the cell residuals have zero mean
  have hcell : ∀ k, ∫ x in A k, (X x - c k) ∂μ = 0 := by
    intro k
    have e1 : ∫ x in A k, (X x - c k) ∂μ
        = ∫ x in A k, X x ∂μ - ∫ x in A k, (c k : ℝ) ∂μ :=
      integral_sub hXint.integrableOn (integrable_const (c k)).integrableOn
    rw [e1, hconst k (c k), hcellmean k, sub_self]
  -- Pythagoras on each cell
  have hcellpyth : ∀ k, (∫ x in A k, (X x - m) ^ 2 ∂μ)
      = (∫ x in A k, (X x - c k) ^ 2 ∂μ) + (c k - m) ^ 2 * μ.real (A k) := by
    intro k
    have e1 : (∫ x in A k, (X x - m) ^ 2 ∂μ)
        = ∫ x in A k, ((X x - c k) ^ 2 + 2 * (c k - m) * (X x - c k) + (c k - m) ^ 2) ∂μ :=
      setIntegral_congr_fun (hA k) fun x _ => by ring
    have t1 : IntegrableOn (fun x => (X x - c k) ^ 2) (A k) μ := (hsq (c k)).integrableOn
    have t2 : IntegrableOn (fun x => 2 * (c k - m) * (X x - c k)) (A k) μ :=
      ((hXint.sub (integrable_const (c k))).const_mul (2 * (c k - m))).integrableOn
    have t3 : IntegrableOn (fun x => (c k - m) ^ 2) (A k) μ := (integrable_const _).integrableOn
    have t12 : IntegrableOn (fun x => (X x - c k) ^ 2 + 2 * (c k - m) * (X x - c k)) (A k) μ :=
      t1.add t2
    have e2 : ∫ x in A k, ((X x - c k) ^ 2 + 2 * (c k - m) * (X x - c k) + (c k - m) ^ 2) ∂μ
        = ((∫ x in A k, (X x - c k) ^ 2 ∂μ) + ∫ x in A k, 2 * (c k - m) * (X x - c k) ∂μ)
          + ∫ x in A k, (c k - m) ^ 2 ∂μ := by
      rw [integral_add t12 t3, integral_add t1 t2]
    have e3 : ∫ x in A k, 2 * (c k - m) * (X x - c k) ∂μ
        = 2 * (c k - m) * ∫ x in A k, (X x - c k) ∂μ :=
      integral_const_mul ..
    rw [e1, e2, e3, hcell k, mul_zero, add_zero, hconst k ((c k - m) ^ 2)]
  -- `Xhat` is bounded, hence in `L²`
  have hcover : ∀ x, ∃ j, x ∈ A j := by
    intro x
    have hx : x ∈ ⋃ k, A k := by rw [hcov]; trivial
    exact Set.mem_iUnion.mp hx
  have hXhatbound : ∀ x, |Xhat x| ≤ ∑ k, |c k| := by
    intro x
    obtain ⟨j, hj⟩ := hcover x
    rw [hXhat_mem j x hj]
    exact Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ j)
  have hXhatmeas : Measurable Xhat := by
    show Measurable (fun x => ∑ k ∈ Finset.univ,
      (A k).indicator (fun _ => (∫ y in A k, X y ∂μ) / μ.real (A k)) x)
    exact Finset.measurable_sum Finset.univ fun k _ => Measurable.indicator measurable_const (hA k)
  have hXhatLp : MemLp Xhat 2 μ :=
    MemLp.of_bound hXhatmeas.aestronglyMeasurable (∑ k, |c k|)
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hXhatbound x)
  have hI1int : Integrable (fun x => (X x - Xhat x) ^ 2) μ :=
    (hX.sub hXhatLp).integrable_sq.congr (Filter.Eventually.of_forall fun x => rfl)
  have hI2int : Integrable (fun x => (Xhat x - m) ^ 2) μ :=
    (hXhatLp.sub (memLp_const m)).integrable_sq.congr (Filter.Eventually.of_forall fun x => rfl)
  -- the three global variances as sums over the cells
  have hI : (∫ x, (X x - m) ^ 2 ∂μ) = ∑ k, ∫ x in A k, (X x - m) ^ 2 ∂μ := hpart _ (hsq m)
  have hI1 : (∫ x, (X x - Xhat x) ^ 2 ∂μ) = ∑ k, ∫ x in A k, (X x - c k) ^ 2 ∂μ := by
    rw [hpart _ hI1int]
    exact Finset.sum_congr rfl fun k _ =>
      setIntegral_congr_fun (hA k) (f := fun x => (X x - Xhat x) ^ 2)
        (g := fun x => (X x - c k) ^ 2) fun x hx => by simp only [hXhat_mem k x hx]
  have hI2 : (∫ x, (Xhat x - m) ^ 2 ∂μ) = ∑ k, (c k - m) ^ 2 * μ.real (A k) := by
    rw [hpart _ hI2int]
    exact Finset.sum_congr rfl fun k _ => by
      rw [setIntegral_congr_fun (hA k) (f := fun x => (Xhat x - m) ^ 2)
        (g := fun x => (c k - m) ^ 2) fun x hx => by simp only [hXhat_mem k x hx],
        hconst k ((c k - m) ^ 2)]
  have hpyth : (∫ x, (X x - m) ^ 2 ∂μ)
      = (∫ x, (X x - Xhat x) ^ 2 ∂μ) + (∫ x, (Xhat x - m) ^ 2 ∂μ) := by
    rw [hI, hI1, hI2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hcellpyth k
  refine ⟨hpyth, ?_⟩
  have h0 : 0 ≤ ∫ x, (X x - Xhat x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith

/-! ## T6. General 2-expert Feynman-PoE Dirichlet normalization -/

/-- The Beta integral for real shape parameters:
`∫₀¹ t^(ν₁-1) (1-t)^(ν₂-1) = Γ(ν₁) Γ(ν₂) / Γ(ν₁ + ν₂)`, read off from
`Complex.betaIntegral` by taking real parts. -/
lemma pilot_integral_rpow_beta (ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (∫ x in (0 : ℝ)..1, x ^ (ν₁ - 1) * (1 - x) ^ (ν₂ - 1))
      = Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂) := by
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((x : ℂ) ^ ((ν₁ : ℂ) - 1) * (1 - (x : ℂ)) ^ ((ν₂ : ℂ) - 1))
        = ((x ^ (ν₁ - 1) * (1 - x) ^ (ν₂ - 1) : ℝ) : ℂ) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx2 : x ≤ 1 := hx.2
    have hx1 : 0 ≤ 1 - x := by linarith
    have e1 : ((ν₁ : ℂ) - 1) = ((ν₁ - 1 : ℝ) : ℂ) := by simp
    have e2 : ((ν₂ : ℂ) - 1) = ((ν₂ - 1 : ℝ) : ℂ) := by simp
    have e3 : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by simp
    rw [e1, e2, e3, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul]
  have h1 : (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ ((ν₁ : ℂ) - 1) * (1 - (x : ℂ)) ^ ((ν₂ : ℂ) - 1)))
      = (∫ x in (0 : ℝ)..1, ((x ^ (ν₁ - 1) * (1 - x) ^ (ν₂ - 1) : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr_ae'
      (Filter.Eventually.of_forall fun x hx => hpoint x ⟨hx.1.le, hx.2⟩)
      (Filter.Eventually.of_forall fun x hx => absurd hx (by simp))
  have h := ProbabilityTheory.beta_eq_betaIntegralReal ν₁ ν₂ hν₁ hν₂
  rw [Complex.betaIntegral, h1, intervalIntegral.integral_of_le zero_le_one,
    integral_complex_ofReal, Complex.ofReal_re, ← intervalIntegral.integral_of_le zero_le_one] at h
  exact h.symm

theorem feynman_poe_dirichlet_norm_two : CascadeVNext.Phase3PilotSpec.feynman_poe_dirichlet_norm_two := by
  intro A₁ A₂ ν₁ ν₂ hA₁ hA₂ hν₁ hν₂
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, ∀ α, S α = α * A₁ + (1 - α) * A₂ := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ α, ψ α = α * A₁ / S α := ⟨_, fun _ => rfl⟩
  -- `S > 0` on `[0, 1]`
  have hSpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < S α := by
    intro α hα
    have hα2 : α ≤ 1 := hα.2
    rw [hS]
    by_cases hα0 : α = 0
    · simp [hα0, hA₂]
    · have h1 : 0 < α * A₁ := mul_pos (lt_of_le_of_ne hα.1 (Ne.symm hα0)) hA₁
      have h2 : 0 ≤ (1 - α) * A₂ := mul_nonneg (by linarith) hA₂.le
      linarith
  have hsne : ∀ α ∈ Set.Icc (0 : ℝ) 1, S α ≠ 0 := fun α hα => (hSpos α hα).ne'
  have hsne' : ∀ α ∈ Set.Icc (0 : ℝ) 1, α * A₁ + (1 - α) * A₂ ≠ 0 := by
    intro α hα
    rw [← hS]
    exact hsne α hα
  -- the Möbius map `ψ` sends `0 ↦ 0` and `1 ↦ 1`
  have hψ0 : ψ 0 = 0 := by rw [hψ, hS]; simp
  have hψ1 : ψ 1 = 1 := by rw [hψ, hS]; simp [hA₁.ne']
  have hcont : ContinuousOn ψ (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), funext hψ]
    simp only [hS]
    refine ((continuousOn_id.mul continuousOn_const).div
      ((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)) ?_)
    intro α hα
    exact hsne' α hα
  have hderiv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (A₁ * A₂ / S α ^ 2) α := by
    intro α hα
    have hsα' : α * A₁ + (1 - α) * A₂ ≠ 0 := hsne' α ⟨hα.1.le, hα.2.le⟩
    have hnum : HasDerivAt (fun y : ℝ => y * A₁) (1 * A₁) α := (hasDerivAt_id α).mul_const A₁
    have hden : HasDerivAt ((fun y : ℝ => y * A₁) + fun y => (1 - y) * A₂) (1 * A₁ + (0 - 1) * A₂) α :=
      HasDerivAt.add (hf := (hasDerivAt_id α).mul_const A₁)
        (hg := ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).mul_const A₂)
    have hd2 : HasDerivAt (fun y : ℝ => y * A₁ / (y * A₁ + (1 - y) * A₂))
        ((1 * A₁ * (α * A₁ + (1 - α) * A₂) - α * A₁ * (1 * A₁ + (0 - 1) * A₂))
          / (α * A₁ + (1 - α) * A₂) ^ 2) α :=
      HasDerivAt.div (hc := hnum) (hd := hden) (hx := hsα')
    have hdeq : (1 * A₁ * (α * A₁ + (1 - α) * A₂) - α * A₁ * (1 * A₁ + (0 - 1) * A₂))
          / (α * A₁ + (1 - α) * A₂) ^ 2
        = A₁ * A₂ / (α * A₁ + (1 - α) * A₂) ^ 2 := by
      field_simp
      ring
    rw [hdeq] at hd2
    rw [funext hψ]
    simp only [hS]
    exact hd2
  have hderiv' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt ψ (A₁ * A₂ / S x ^ 2) x := by
    simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using hderiv
  -- substitution `t = ψ α`
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := ψ)
    (f' := fun α => A₁ * A₂ / S α ^ 2) (g := fun u : ℝ => u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ - 1))
    (a := (0 : ℝ)) (b := 1) hcont hderiv'
    (fun α _ => div_nonneg (mul_nonneg hA₁.le hA₂.le) (sq_nonneg (S α)))
  rw [hψ0, hψ1] at hsub
  -- the substituted integrand is the Feynman-PoE conditional density
  have hident : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ((fun u : ℝ => u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ - 1)) ∘ ψ) α * (A₁ * A₂ / S α ^ 2)
        = α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ / S α ^ (ν₁ + ν₂) := by
    intro α hα
    have hα0 : 0 < α := hα.1
    have hα2 : α < 1 := hα.2
    have hα1 : 0 < 1 - α := by linarith
    have hs : 0 < S α := hSpos α ⟨hα.1.le, hα.2.le⟩
    have hsneα : S α ≠ 0 := hs.ne'
    have hs1 : S α ^ (ν₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs2 : S α ^ (ν₂ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs3 : S α ^ 2 ≠ 0 := pow_ne_zero 2 hsneα
    have hs3' : S α ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hsα' : α * A₁ + (1 - α) * A₂ ≠ 0 := hsne' α ⟨hα.1.le, hα.2.le⟩
    have hψv : ψ α = α * A₁ / S α := hψ α
    have h1ψ : 1 - ψ α = (1 - α) * A₂ / S α := by
      rw [hψv, hS]
      field_simp
      ring
    have hp1 : (α * A₁ / S α) ^ (ν₁ - 1) = α ^ (ν₁ - 1) * A₁ ^ (ν₁ - 1) / S α ^ (ν₁ - 1) := by
      rw [Real.div_rpow (mul_nonneg hα0.le hA₁.le) hs.le, Real.mul_rpow hα0.le hA₁.le]
    have hp2 : ((1 - α) * A₂ / S α) ^ (ν₂ - 1)
        = (1 - α) ^ (ν₂ - 1) * A₂ ^ (ν₂ - 1) / S α ^ (ν₂ - 1) := by
      rw [Real.div_rpow (mul_nonneg hα1.le hA₂.le) hs.le, Real.mul_rpow hα1.le hA₂.le]
    have hA1 : A₁ ^ ν₁ = A₁ ^ (ν₁ - 1) * A₁ := by
      have h := Real.rpow_add_one hA₁.ne' (ν₁ - 1)
      rw [sub_add_cancel] at h
      exact h
    have hA2 : A₂ ^ ν₂ = A₂ ^ (ν₂ - 1) * A₂ := by
      have h := Real.rpow_add_one hA₂.ne' (ν₂ - 1)
      rw [sub_add_cancel] at h
      exact h
    have hSsum : S α ^ (ν₁ + ν₂)
        = S α ^ (ν₁ - 1) * (S α ^ (ν₂ - 1) * S α ^ (2 : ℝ)) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      ring
    simp only [Function.comp_apply]
    rw [h1ψ, hψv, hp1, hp2, hA1, hA2, ← Real.rpow_two, hSsum]
    field_simp
  simp only [← hS]
  rw [intervalIntegral.integral_congr_Ioo_of_le
      (f := fun α => α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ / S α ^ (ν₁ + ν₂))
      (g := fun α => ((fun u : ℝ => u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ - 1)) ∘ ψ) α *
        (A₁ * A₂ / S α ^ 2))
      zero_le_one (fun x hx => (hident x hx).symm),
    hsub, pilot_integral_rpow_beta ν₁ ν₂ hν₁ hν₂]
  have hG1 : Real.Gamma ν₁ ≠ 0 := (Real.Gamma_pos_of_pos hν₁).ne'
  have hG2 : Real.Gamma ν₂ ≠ 0 := (Real.Gamma_pos_of_pos hν₂).ne'
  have hG12 : Real.Gamma (ν₁ + ν₂) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hν₁ hν₂)).ne'
  field_simp

/-! ## Aliases in the module namespace -/

namespace Phase3Pilot

/-- Alias of `CascadeVNext.defensive_ess_floor_general`. -/
theorem defensive_ess_floor_general : CascadeVNext.Phase3PilotSpec.defensive_ess_floor_general :=
  CascadeVNext.defensive_ess_floor_general

/-- Alias of `CascadeVNext.is_kahn_marshall_optimal`. -/
theorem is_kahn_marshall_optimal : CascadeVNext.Phase3PilotSpec.is_kahn_marshall_optimal :=
  CascadeVNext.is_kahn_marshall_optimal

/-- Alias of `CascadeVNext.tv_le_half_sqrt_chi2`. -/
theorem tv_le_half_sqrt_chi2 : CascadeVNext.Phase3PilotSpec.tv_le_half_sqrt_chi2 :=
  CascadeVNext.tv_le_half_sqrt_chi2

/-- Alias of `CascadeVNext.suwa_todo_kernel_invariant`. -/
theorem suwa_todo_kernel_invariant : CascadeVNext.Phase3PilotSpec.suwa_todo_kernel_invariant :=
  CascadeVNext.suwa_todo_kernel_invariant

/-- Alias of `CascadeVNext.stratified_rao_blackwell_pythagoras`. -/
theorem stratified_rao_blackwell_pythagoras : CascadeVNext.Phase3PilotSpec.stratified_rao_blackwell_pythagoras :=
  CascadeVNext.stratified_rao_blackwell_pythagoras

/-- Alias of `CascadeVNext.feynman_poe_dirichlet_norm_two`. -/
theorem feynman_poe_dirichlet_norm_two : CascadeVNext.Phase3PilotSpec.feynman_poe_dirichlet_norm_two :=
  CascadeVNext.feynman_poe_dirichlet_norm_two

end Phase3Pilot

end CascadeVNext

#print axioms CascadeVNext.defensive_ess_floor_general
#print axioms CascadeVNext.is_kahn_marshall_optimal
#print axioms CascadeVNext.tv_le_half_sqrt_chi2
#print axioms CascadeVNext.suwa_todo_kernel_invariant
#print axioms CascadeVNext.stratified_rao_blackwell_pythagoras
#print axioms CascadeVNext.feynman_poe_dirichlet_norm_two
#print axioms CascadeVNext.Phase3Pilot.defensive_ess_floor_general
#print axioms CascadeVNext.Phase3Pilot.is_kahn_marshall_optimal
#print axioms CascadeVNext.Phase3Pilot.tv_le_half_sqrt_chi2
#print axioms CascadeVNext.Phase3Pilot.suwa_todo_kernel_invariant
#print axioms CascadeVNext.Phase3Pilot.stratified_rao_blackwell_pythagoras
#print axioms CascadeVNext.Phase3Pilot.feynman_poe_dirichlet_norm_two
