import CascadeVNext.Phase3CascadeSpec
import CascadeVNext.Phase3Pilot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cascade vNext Phase 3 — Batch A: proofs of the frozen Cascade targets

Proofs of the frozen `Prop` targets of `CascadeVNext.Phase3CascadeSpec`. Each theorem has exactly
the type of its frozen statement.

* `defensive_domination_ess_tv` (A1): pointwise `p² / q_α ≤ (C / (1 - α)) • p`, monotonicity of the
  integral, and the pilot Cauchy–Schwarz bound `(∫ |p - q|)² ≤ ∫ |p - q|² / q` with
  `|p - q|² / q = p² / q - 2p + q`.
* `second_moment_reweight_monotone` (A2): weighted Cauchy–Schwarz on `s_c = λ_c √(∫ (p/q_λ)² q_c)`
  gives `∫ p²/q⁺ ≤ S² ≤ ∫ p²/q_λ` (spec amended per S2 to include the responsibility factor `λ_c`).
* `poe_beta_transform_pushforward` (A3): the same Möbius substitution `t = α A₁ / S (α)` as
  `feynman_poe_dirichlet_norm_two`, applied to `f ∘ φ`, together with `φ (ψ α) = α` on `(0, 1)`.
* `feynman_poe_dirichlet_norm_three` (A4): the triangle is mapped to the unit square by
  `v = (1 - u) w`, the integrand is dominated by a product of two integrable 1-d profiles
  (which is what legitimises Fubini), the order of integration is swapped, and the 2-expert
  identity `feynman_poe_dirichlet_norm_two` is applied twice.
* `coupled_mcmc_unbiased_telescoping` (A5): terms with `t ≥ τ ω` vanish, so the random-length sum
  equals a fixed finite sum, whose expectation telescopes using the marginal hypothesis
  (spec binder order repaired per S1).
* `mh_detailed_balance_invariant` (A6): `a * min 1 (b / a) = min a b` gives symmetric off-diagonal
  flows; row sums and invariance follow.
* `tempering_log_z_convex` (A7): `HasDerivAt` of a finite sum, `HasDerivAt.log`, the quotient
  rule, and the variance expansion `∑ w e (ℓ - m)² = ∑ w e ℓ² - 2 m ∑ w e ℓ + m² ∑ w e`.
* `tempering_path_cauchy_schwarz_optimal` (A8): `∑ (Δ - Λ / L)² = ∑ Δ² - Λ² / L`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## A1. Domination-bound defensive IS ESS & TV envelope -/

theorem defensive_domination_ess_tv : CascadeVNext.Phase3CascadeSpec.defensive_domination_ess_tv := by
  intro Ω _ μ p qCore h α C hα0 hα1 hC hp hq hh hdom hIp hIq hIh hp1 hq1 hh1 q hI2
  show (∫ x, p x ^ 2 / ((1 - α) * qCore x + α * h x) ∂μ) ≤ C / (1 - α) ∧
    (∫ x, |p x - ((1 - α) * qCore x + α * h x)| ∂μ) ^ 2 ≤ C / (1 - α) - 1
  have hI2' : Integrable (fun x => p x ^ 2 / ((1 - α) * qCore x + α * h x)) μ := hI2
  have hα' : 0 < 1 - α := sub_pos.mpr hα1
  -- the defensive mixture
  have hqpos : ∀ x, 0 < (1 - α) * qCore x + α * h x :=
    fun x => add_pos_of_pos_of_nonneg (mul_pos hα' (hq x)) (mul_nonneg hα0 (hh x))
  have hIq' : Integrable (fun x => (1 - α) * qCore x + α * h x) μ :=
    (hIq.const_mul (1 - α)).add (hIh.const_mul α)
  have hq1' : (∫ x, (1 - α) * qCore x + α * h x ∂μ) = 1 := by
    rw [integral_add (hIq.const_mul (1 - α)) (hIh.const_mul α), integral_const_mul,
      integral_const_mul, hq1, hh1]
    ring
  -- the pointwise ESS bound
  have hbound : ∀ x, p x ^ 2 / ((1 - α) * qCore x + α * h x) ≤ C / (1 - α) * p x := by
    intro x
    have hle : p x * p x * (1 - α) ≤ C * p x * ((1 - α) * qCore x + α * h x) := by
      have h1 := mul_le_mul_of_nonneg_right (hdom x) (hp x)
      have h2 := mul_le_mul_of_nonneg_right h1 hα'.le
      have h3 : 0 ≤ C * p x * (α * h x) :=
        mul_nonneg (mul_nonneg (le_trans zero_le_one hC) (hp x)) (mul_nonneg hα0 (hh x))
      have h4 : C * p x * ((1 - α) * qCore x + α * h x)
          = C * qCore x * p x * (1 - α) + C * p x * (α * h x) := by ring
      linarith
    have he : C / (1 - α) * p x = C * p x / (1 - α) := by ring
    rw [he, div_le_iff₀ (hqpos x)]
    have he2 : C * p x / (1 - α) * ((1 - α) * qCore x + α * h x)
        = C * p x * ((1 - α) * qCore x + α * h x) / (1 - α) := by ring
    rw [he2, le_div_iff₀ hα', sq]
    exact hle
  have hI1 : (∫ x, p x ^ 2 / ((1 - α) * qCore x + α * h x) ∂μ) ≤ C / (1 - α) := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
      (hIp.const_mul (C / (1 - α))) (ae_of_all _ hbound)) ?_
    · exact div_nonneg (sq_nonneg _) (hqpos x).le
    · rw [integral_const_mul, hp1, mul_one]
  refine ⟨hI1, ?_⟩
  -- the TV bound, as in `tv_le_half_sqrt_chi2`
  have hfint : Integrable (fun x => |p x - ((1 - α) * qCore x + α * h x)|) μ :=
    (hIp.sub hIq').abs
  have hpt : ∀ x, |p x - ((1 - α) * qCore x + α * h x)| ^ 2 / ((1 - α) * qCore x + α * h x)
      = p x ^ 2 / ((1 - α) * qCore x + α * h x) - 2 * p x
        + ((1 - α) * qCore x + α * h x) := by
    intro x
    have hq0 : (1 - α) * qCore x + α * h x ≠ 0 := (hqpos x).ne'
    rw [sq_abs]
    field_simp
    ring
  have h'sub : Integrable
      (fun x => p x ^ 2 / ((1 - α) * qCore x + α * h x) - 2 * p x) μ :=
    hI2'.sub (hIp.const_mul 2)
  have hf2 : Integrable (fun x => |p x - ((1 - α) * qCore x + α * h x)| ^ 2 /
      ((1 - α) * qCore x + α * h x)) μ :=
    (h'sub.add hIq').congr (Filter.Eventually.of_forall fun x => (hpt x).symm)
  have hcs := pilot_integral_sq_le_integral_div μ hqpos hIq' hq1' hfint hf2
  have hI : (∫ x, |p x - ((1 - α) * qCore x + α * h x)| ^ 2 /
      ((1 - α) * qCore x + α * h x) ∂μ)
      = (∫ x, p x ^ 2 / ((1 - α) * qCore x + α * h x) ∂μ) - 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add h'sub hIq',
      integral_sub hI2' (hIp.const_mul 2), integral_const_mul, hp1, hq1']
    ring
  rw [hI] at hcs
  linarith

/-! ## A2. Monotone second-moment Pathfinder basin reweighting -/

/-- Weighted Cauchy–Schwarz for finite sums with positive weights. -/
lemma weighted_cauchy_schwarz {K : ℕ} (w f : Fin K → ℝ) (hw : ∀ c, 0 < w c) :
    (∑ c, f c) ^ 2 ≤ (∑ c, w c) * ∑ c, f c ^ 2 / w c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c : Fin K => Real.sqrt (w c)) (fun c : Fin K => f c / Real.sqrt (w c))
  have e1 : (∑ c, Real.sqrt (w c) * (f c / Real.sqrt (w c))) = ∑ c, f c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hs : Real.sqrt (w c) ≠ 0 := (Real.sqrt_pos.2 (hw c)).ne'
    field_simp
  have e2 : (∑ c, Real.sqrt (w c) ^ 2) = ∑ c, w c :=
    Finset.sum_congr rfl fun c _ => Real.sq_sqrt (le_of_lt (hw c))
  have e3 : (∑ c, (f c / Real.sqrt (w c)) ^ 2) = ∑ c, f c ^ 2 / w c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [div_pow, Real.sq_sqrt (le_of_lt (hw c))]
  rw [e1, e2, e3] at h
  exact h

/-- Algebraic core of the corrected reweighting: with `S = ∑ c, lam c * √ (a c)` and
`lamPlus c = lam c * √ (a c) / S`, the reweighted second-moment bound is `S ^ 2`, which is at
most the old second moment `∑ c, lam c * a c`. -/
lemma reweight_algebra {K : ℕ} (lam a : Fin K → ℝ) (hlam : ∀ c, 0 < lam c)
    (hsum : ∑ c, lam c = 1) (ha : ∀ c, 0 < a c) (S : ℝ) (hS : 0 < S)
    (hSdef : S = ∑ c, lam c * Real.sqrt (a c))
    (lamPlus : Fin K → ℝ) (hlamPlus : ∀ c, lamPlus c = lam c * Real.sqrt (a c) / S) :
    (∑ c, (lam c) ^ 2 / lamPlus c * a c = S ^ 2) ∧
      (∑ c, lam c * Real.sqrt (a c)) ^ 2 ≤ ∑ c, lam c * a c := by
  have hsqrt : ∀ c, Real.sqrt (a c) ≠ 0 := fun c => (Real.sqrt_pos.2 (ha c)).ne'
  refine ⟨?_, ?_⟩
  · have e : ∀ c : Fin K, (lam c) ^ 2 / lamPlus c * a c = S * (lam c * Real.sqrt (a c)) := by
      intro c
      obtain ⟨t, ht⟩ : ∃ t, Real.sqrt (a c) = t := ⟨_, rfl⟩
      rw [hlamPlus c, ht]
      have h2 : t ^ 2 = a c := by rw [← ht]; exact Real.sq_sqrt (le_of_lt (ha c))
      have htne : t ≠ 0 := by rw [← ht]; exact (Real.sqrt_pos.2 (ha c)).ne'
      rw [← h2]
      field_simp [htne, (hlam c).ne', hS.ne']
    rw [Finset.sum_congr rfl (fun c _ => e c), ← Finset.mul_sum, hSdef, sq]
  · have h := weighted_cauchy_schwarz lam (fun c => lam c * Real.sqrt (a c)) hlam
    have e : (∑ c, (lam c * Real.sqrt (a c)) ^ 2 / lam c) = ∑ c, lam c * a c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (ha c)), div_eq_iff (hlam c).ne']
      ring
    rw [← hSdef, hsum, e, one_mul] at h
    rw [← hSdef]
    exact h

/-- Monotone second-moment reweighting (`Numenomics/numenomics#12`, spec amended
per S2 to include the responsibility factor `lam c`). -/
theorem second_moment_reweight_monotone :
    CascadeVNext.Phase3CascadeSpec.second_moment_reweight_monotone := by
  intro Ω _ μ K q lam p hlam hsum hq _hp qLam s S hS hs _hI hIc lamPlus qPlus hIp
  obtain ⟨a, ha'⟩ : ∃ a : Fin K → ℝ, ∀ c, a c = ∫ x, (p x / qLam x) ^ 2 * (q c x) ∂μ :=
    ⟨_, fun _ => rfl⟩
  -- `K = 0` is vacuous (`S = 0`)
  have hK : K ≠ 0 := by
    intro h0
    subst h0
    have h0' : S = 0 := by
      show (∑ c : Fin 0, s c) = 0
      simp
    rw [h0'] at hS
    exact lt_irrefl _ hS
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  have hqLpos : ∀ x, 0 < qLam x := fun x =>
    Finset.sum_pos (fun c _ => mul_pos (hlam c) (hq c x)) hne
  -- `s c = lam c * √ (a c)`
  have hsval : ∀ c, s c = lam c * Real.sqrt (a c) := by
    intro c
    show Real.sqrt (lam c * (lam c * ∫ x, (p x / qLam x) ^ 2 * (q c x) ∂μ)) = _
    rw [← ha' c, show lam c * (lam c * a c) = lam c ^ 2 * a c from by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (hlam c))]
  have hapos : ∀ c, 0 < a c := by
    intro c
    have h1 := hs c
    rw [hsval c] at h1
    exact Real.sqrt_pos.mp (pos_of_mul_pos_right h1 (hlam c).le)
  have hlamPlus : ∀ c, lamPlus c = lam c * Real.sqrt (a c) / S := by
    intro c
    show s c / S = _
    rw [hsval c]
  have hSdef : S = ∑ c, lam c * Real.sqrt (a c) := by
    show (∑ c, s c) = _
    exact Finset.sum_congr rfl fun c _ => hsval c
  obtain ⟨halg1, halg2⟩ := reweight_algebra lam a hlam hsum hapos S hS hSdef lamPlus hlamPlus
  -- the old second moment
  have hpt : ∀ x, p x ^ 2 / qLam x = ∑ c, lam c * ((p x / qLam x) ^ 2 * q c x) := by
    intro x
    have key : (p x / qLam x) ^ 2 * qLam x = p x ^ 2 / qLam x := by
      rw [sq, mul_assoc, div_mul_cancel₀ _ (hqLpos x).ne']
      ring
    have key2 : (∑ c, lam c * ((p x / qLam x) ^ 2 * q c x))
        = (p x / qLam x) ^ 2 * qLam x := by
      show (∑ c, lam c * ((p x / qLam x) ^ 2 * q c x))
        = (p x / qLam x) ^ 2 * (∑ c, lam c * q c x)
      rw [Finset.sum_congr rfl (fun c _ => show lam c * ((p x / qLam x) ^ 2 * q c x)
        = (p x / qLam x) ^ 2 * (lam c * q c x) from by ring), ← Finset.mul_sum]
    rw [key2, key]
  have hIeq : (∫ x, p x ^ 2 / qLam x ∂μ) = ∑ c, lam c * a c := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_finsetSum _ (fun c _ => (hIc c).const_mul _)]
    exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, ← ha' c]
  -- the pointwise bound for the new second moment
  have hqPpos : ∀ x, 0 < qPlus x := fun x =>
    Finset.sum_pos (fun c _ => mul_pos (div_pos (hs c) hS) (hq c x)) hne
  have hb : ∀ x, p x ^ 2 / qPlus x
      ≤ ∑ c, (lam c) ^ 2 / lamPlus c * ((p x / qLam x) ^ 2 * q c x) := by
    intro x
    have hcsx := weighted_cauchy_schwarz (fun c => lamPlus c * q c x) (fun c => lam c * q c x)
      (fun c => mul_pos (div_pos (hs c) hS) (hq c x))
    have e3 : (∑ c, (lam c * q c x) ^ 2 / (lamPlus c * q c x))
        = ∑ c, (lam c) ^ 2 / lamPlus c * q c x := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_pow, div_eq_iff (mul_pos (div_pos (hs c) hS) (hq c x)).ne']
      have h1 : (lam c) ^ 2 / lamPlus c * q c x * (lamPlus c * q c x)
          = ((lam c) ^ 2 / lamPlus c * lamPlus c) * (q c x * q c x) := by ring
      rw [h1, div_mul_cancel₀ _ (div_pos (hs c) hS).ne', ← sq]
    have e1 : (∑ c, lam c * q c x) = qLam x := rfl
    have e2 : (∑ c, lamPlus c * q c x) = qPlus x := rfl
    rw [e1, e2, e3] at hcsx
    have hdiv : qLam x ^ 2 / qPlus x ≤ ∑ c, (lam c) ^ 2 / lamPlus c * q c x :=
      (div_le_iff₀ (hqPpos x)).mpr
        (by rw [mul_comm (∑ c, (lam c) ^ 2 / lamPlus c * q c x) (qPlus x)]; exact hcsx)
    have key : p x ^ 2 / qPlus x = (p x / qLam x) ^ 2 * (qLam x ^ 2 / qPlus x) := by
      have h : p x ^ 2 / qLam x ^ 2 * (qLam x ^ 2 / qPlus x) = p x ^ 2 / qPlus x :=
        div_mul_div_cancel₀ (pow_ne_zero 2 (hqLpos x).ne')
      rw [← div_pow] at h
      exact h.symm
    have key2 : (∑ c, (lam c) ^ 2 / lamPlus c * ((p x / qLam x) ^ 2 * q c x))
        = (p x / qLam x) ^ 2 * ∑ c, (lam c) ^ 2 / lamPlus c * q c x := by
      rw [Finset.sum_congr rfl (fun c _ => show (lam c) ^ 2 / lamPlus c *
          ((p x / qLam x) ^ 2 * q c x) = (p x / qLam x) ^ 2 * ((lam c) ^ 2 / lamPlus c * q c x) from
        by ring), ← Finset.mul_sum]
    rw [key, key2]
    exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
  have hgb : Integrable
      (fun x => ∑ c, (lam c) ^ 2 / lamPlus c * ((p x / qLam x) ^ 2 * q c x)) μ :=
    MeasureTheory.integrable_finsetSum _ fun c _ => (hIc c).const_mul _
  refine ⟨?_, ?_⟩
  · rw [← halg1]
    have e : ∑ c, (lam c) ^ 2 / lamPlus c * ∫ x, (p x / qLam x) ^ 2 * (q c x) ∂μ
        = ∑ c, (lam c) ^ 2 / lamPlus c * a c :=
      Finset.sum_congr rfl fun c _ => by rw [ha' c]
    rw [← e, Finset.sum_congr rfl (fun c _ => show lam c ^ 2 / lamPlus c *
        ∫ x, (p x / qLam x) ^ 2 * q c x ∂μ
        = ∫ x, lam c ^ 2 / lamPlus c * ((p x / qLam x) ^ 2 * q c x) ∂μ from
      (integral_const_mul _ _).symm),
      ← MeasureTheory.integral_finsetSum _ (fun c _ => (hIc c).const_mul _)]
    exact integral_mono hIp hgb hb
  · rw [hIeq, hSdef]
    exact halg2

/-! ## A3. Beta-transform pushforward sampler for 2-expert PoE -/

theorem poe_beta_transform_pushforward : CascadeVNext.Phase3CascadeSpec.poe_beta_transform_pushforward := by
  intro A₁ A₂ ν₁ ν₂ f hA₁ hA₂ _hν₁ _hν₂ _hf
  dsimp only
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, ∀ α, S α = α * A₁ + (1 - α) * A₂ := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ α, ψ α = α * A₁ / S α := ⟨_, fun _ => rfl⟩
  have hSpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < S α := by
    intro α hα
    rw [hS]
    by_cases hα0 : α = 0
    · simp [hα0, hA₂]
    · have hα2 : α ≤ 1 := hα.2
      have h1 : 0 < α * A₁ := mul_pos (lt_of_le_of_ne hα.1 (Ne.symm hα0)) hA₁
      have h2 : 0 ≤ (1 - α) * A₂ := mul_nonneg (by linarith) hA₂.le
      linarith
  have hsne : ∀ α ∈ Set.Icc (0 : ℝ) 1, S α ≠ 0 := fun α hα => (hSpos α hα).ne'
  have hsne' : ∀ α ∈ Set.Icc (0 : ℝ) 1, α * A₁ + (1 - α) * A₂ ≠ 0 := by
    intro α hα
    rw [← hS]
    exact hsne α hα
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
  -- `ψ` is inverted by the sampler map `t ↦ t A₂ / (t A₂ + (1 - t) A₁)`
  have hinv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ψ α * A₂ / (ψ α * A₂ + (1 - ψ α) * A₁) = α := by
    intro α hα
    have hsα' : α * A₁ + (1 - α) * A₂ ≠ 0 := hsne' α ⟨hα.1.le, hα.2.le⟩
    have hA₁ne : A₁ ≠ 0 := hA₁.ne'
    have hA₂ne : A₂ ≠ 0 := hA₂.ne'
    have hαne : α ≠ 0 := ne_of_gt hα.1
    have h1ψ : 1 - ψ α = (1 - α) * A₂ / S α := by
      rw [hψ α, hS]
      field_simp
      ring
    have hψpos : 0 < ψ α := by
      rw [hψ α]
      exact div_pos (mul_pos hα.1 hA₁) (hSpos α ⟨hα.1.le, hα.2.le⟩)
    have hψle : ψ α ≤ 1 := by
      apply sub_nonneg.mp
      rw [h1ψ]
      exact div_nonneg (mul_nonneg (by linarith [hα.2]) hA₂.le) (hSpos α ⟨hα.1.le, hα.2.le⟩).le
    have hden : ψ α * A₂ + (1 - ψ α) * A₁ ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hψpos hA₂)
        (mul_nonneg (sub_nonneg.mpr hψle) hA₁.le))
    rw [div_eq_iff hden, h1ψ, hψ α, hS]
    field_simp
    ring
  have hident : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ψ α ^ (ν₁ - 1) * (1 - ψ α) ^ (ν₂ - 1) * (A₁ * A₂ / S α ^ 2)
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
    rw [h1ψ, hψv, hp1, hp2, hA1, hA2, ← Real.rpow_two, hSsum]
    field_simp
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := fun α => A₁ * A₂ / S α ^ 2)
    (g := fun t => f (t * A₂ / (t * A₂ + (1 - t) * A₁)) *
      (t ^ (ν₁ - 1) * (1 - t) ^ (ν₂ - 1) /
        (Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂))))
    (a := (0 : ℝ)) (b := 1) hcont hderiv'
    (fun α _ => div_nonneg (mul_nonneg hA₁.le hA₂.le) (sq_nonneg (S α)))
  rw [hψ0, hψ1] at hsub
  rw [hsub.symm]
  simp only [← hS]
  have hId : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (f (ψ α * A₂ / (ψ α * A₂ + (1 - ψ α) * A₁)) *
        (ψ α ^ (ν₁ - 1) * (1 - ψ α) ^ (ν₂ - 1) /
          (Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂))) *
        (A₁ * A₂ / S α ^ 2)) =
      f α * (α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ /
        ((Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂)) * S α ^ (ν₁ + ν₂))) := by
    intro α hα
    rw [hinv α hα, mul_assoc]
    refine congrArg (fun z : ℝ => f α * z) ?_
    rw [div_mul_eq_mul_div₀, hident α hα, div_div, mul_comm (S α ^ (ν₁ + ν₂))]
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (f := fun x => ((fun t => f (t * A₂ / (t * A₂ + (1 - t) * A₁)) *
      (t ^ (ν₁ - 1) * (1 - t) ^ (ν₂ - 1) /
        (Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂)))) ∘ ψ) x *
      (A₁ * A₂ / S x ^ 2))
    (g := fun α => f α * (α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ /
      ((Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂)) * S α ^ (ν₁ + ν₂))))
    (fun α hα => by
      show ((fun t => f (t * A₂ / (t * A₂ + (1 - t) * A₁)) *
        (t ^ (ν₁ - 1) * (1 - t) ^ (ν₂ - 1) /
          (Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂)))) ∘ ψ) α *
          (A₁ * A₂ / S α ^ 2) = _
      rw [Function.comp_apply]
      exact hId α hα)]

/-! ## A4. 3-expert Feynman–PoE Dirichlet normalization -/

/-- Integrand of the 3-expert Feynman–PoE normalization (`feynman_poe_dirichlet_norm_three`). -/
noncomputable def poe3Density (A₁ A₂ A₃ ν₁ ν₂ ν₃ : ℝ) (u v : ℝ) : ℝ :=
  u ^ (ν₁ - 1) * v ^ (ν₂ - 1) * (1 - u - v) ^ (ν₃ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ * A₃ ^ ν₃ /
    (u * A₁ + v * A₂ + (1 - u - v) * A₃) ^ (ν₁ + ν₂ + ν₃)

open scoped Classical in
/-- The image of the 3-expert Feynman–PoE density under the triangle→square substitution
`v = (1 - u) w`, with the Jacobian factor `1 - u`, extended by `0` off the open unit square so
that it is Borel measurable everywhere. -/
noncomputable def poe3Square (A₁ A₂ A₃ ν₁ ν₂ ν₃ : ℝ) : ℝ × ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).piecewise
    (fun p : ℝ × ℝ => poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ p.1 ((1 - p.1) * p.2) * (1 - p.1))
    (fun _ => (0 : ℝ))

/-- Value form of the 2-expert Feynman–PoE normalization (`feynman_poe_dirichlet_norm_two`). -/
lemma poe_two_integral (A₁ A₂ ν₁ ν₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) :
    (∫ α in (0 : ℝ)..1,
      α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ /
        (α * A₁ + (1 - α) * A₂) ^ (ν₁ + ν₂))
      = Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂) := by
  rw [eq_inv_of_mul_eq_one_right (feynman_poe_dirichlet_norm_two A₁ A₂ ν₁ ν₂ hA₁ hA₂ hν₁ hν₂),
    inv_div]

theorem feynman_poe_dirichlet_norm_three : CascadeVNext.Phase3CascadeSpec.feynman_poe_dirichlet_norm_three := by
  intro A₁ A₂ A₃ ν₁ ν₂ ν₃ hA₁ hA₂ hA₃ hν₁ hν₂ hν₃
  show (Real.Gamma (ν₁ + ν₂ + ν₃) / (Real.Gamma ν₁ * Real.Gamma ν₂ * Real.Gamma ν₃)) *
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u v) = 1
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ → ℝ, ∀ w, S' w = w * A₂ + (1 - w) * A₃ := ⟨_, fun _ => rfl⟩
  obtain ⟨Hof, hHof⟩ : ∃ Hof : ℝ → ℝ → ℝ, ∀ c u, Hof c u =
      u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ + ν₃ - 1) * A₁ ^ ν₁ * c ^ (ν₂ + ν₃) /
        (u * A₁ + (1 - u) * c) ^ (ν₁ + ν₂ + ν₃) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Kof, hKof⟩ : ∃ Kof : ℝ → ℝ → ℝ, ∀ c w, Kof c w =
      w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₂ ^ ν₂ * A₃ ^ ν₃ / c ^ (ν₂ + ν₃) := ⟨_, fun _ _ => rfl⟩
  have hmpos : 0 < min A₂ A₃ := lt_min hA₂ hA₃
  -- the "expert 2 + expert 3" precision `S'` on `[0, 1]`
  have hS'pos : ∀ w ∈ Set.Icc (0 : ℝ) 1, 0 < S' w := by
    intro w hw
    rw [hS']
    by_cases hw0 : w = 0
    · simp [hw0, hA₃]
    · have h1 : 0 < w * A₂ := mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hw0)) hA₂
      have h2 : 0 ≤ (1 - w) * A₃ := mul_nonneg (sub_nonneg.mpr hw.2) hA₃.le
      linarith
  have hS'ge : ∀ w ∈ Set.Icc (0 : ℝ) 1, min A₂ A₃ ≤ S' w := by
    intro w hw
    have h1 := mul_le_mul_of_nonneg_left (min_le_left A₂ A₃) hw.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right A₂ A₃) (sub_nonneg.mpr hw.2)
    have h3 : w * min A₂ A₃ + (1 - w) * min A₂ A₃ = min A₂ A₃ := by ring
    rw [hS']
    linarith
  -- the two 1-d integrals
  have hHofint : ∀ c, 0 < c → (∫ u in (0 : ℝ)..1, Hof c u)
      = Real.Gamma ν₁ * Real.Gamma (ν₂ + ν₃) / Real.Gamma (ν₁ + ν₂ + ν₃) := by
    intro c hc
    have h := poe_two_integral A₁ c ν₁ (ν₂ + ν₃) hA₁ hc hν₁ (add_pos hν₂ hν₃)
    rw [show ν₁ + (ν₂ + ν₃) = ν₁ + ν₂ + ν₃ from by ring] at h
    rw [funext (hHof c)]
    exact h
  have hKofS : (∫ w in (0 : ℝ)..1, Kof (S' w) w)
      = Real.Gamma ν₂ * Real.Gamma ν₃ / Real.Gamma (ν₂ + ν₃) := by
    have hk : ∀ w : ℝ, Kof (S' w) w
        = w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₂ ^ ν₂ * A₃ ^ ν₃ /
          (w * A₂ + (1 - w) * A₃) ^ (ν₂ + ν₃) := by
      intro w
      rw [hKof, hS']
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun w => Kof (S' w) w)
      (g := fun w => w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₂ ^ ν₂ * A₃ ^ ν₃ /
        (w * A₂ + (1 - w) * A₃) ^ (ν₂ + ν₃))
      (fun w _ => hk w)]
    exact poe_two_integral A₂ A₃ ν₂ ν₃ hA₂ hA₃ hν₂ hν₃
  have hKofm : (∫ w in (0 : ℝ)..1, Kof (min A₂ A₃) w)
      = (A₂ ^ ν₂ * A₃ ^ ν₃ / (min A₂ A₃) ^ (ν₂ + ν₃)) *
        (Real.Gamma ν₂ * Real.Gamma ν₃ / Real.Gamma (ν₂ + ν₃)) := by
    have hkm : ∀ w : ℝ, Kof (min A₂ A₃) w
        = (A₂ ^ ν₂ * A₃ ^ ν₃ / (min A₂ A₃) ^ (ν₂ + ν₃)) *
          (w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1)) := by
      intro w
      rw [hKof]
      ring
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun w => Kof (min A₂ A₃) w)
      (g := fun w => (A₂ ^ ν₂ * A₃ ^ ν₃ / (min A₂ A₃) ^ (ν₂ + ν₃)) *
        (w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1)))
      (fun w _ => hkm w),
      intervalIntegral.integral_const_mul,
      pilot_integral_rpow_beta ν₂ ν₃ hν₂ hν₃]
  -- integrability of the dominating profiles on `Ioc 0 1`
  have hG1pos : 0 < Real.Gamma ν₁ * Real.Gamma (ν₂ + ν₃) / Real.Gamma (ν₁ + ν₂ + ν₃) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos hν₁) (Real.Gamma_pos_of_pos (add_pos hν₂ hν₃)))
      (Real.Gamma_pos_of_pos (by linarith [hν₁, hν₂, hν₃]))
  have hG1 : Real.Gamma ν₁ * Real.Gamma (ν₂ + ν₃) / Real.Gamma (ν₁ + ν₂ + ν₃) ≠ 0 := hG1pos.ne'
  have hG2pos : 0 < Real.Gamma ν₂ * Real.Gamma ν₃ / Real.Gamma (ν₂ + ν₃) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos hν₂) (Real.Gamma_pos_of_pos hν₃))
      (Real.Gamma_pos_of_pos (add_pos hν₂ hν₃))
  have hG2 : Real.Gamma ν₂ * Real.Gamma ν₃ / Real.Gamma (ν₂ + ν₃) ≠ 0 := hG2pos.ne'
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hg₁I : Integrable (Hof (min A₂ A₃)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply Integrable.of_integral_ne_zero
    rw [← intervalIntegral.integral_of_le h01, hHofint (min A₂ A₃) hmpos]
    exact hG1
  have hg₂I : Integrable (Kof (min A₂ A₃)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply Integrable.of_integral_ne_zero
    rw [← intervalIntegral.integral_of_le h01, hKofm]
    exact ne_of_gt (mul_pos (div_pos
      (mul_pos (Real.rpow_pos_of_pos hA₂ _) (Real.rpow_pos_of_pos hA₃ _))
      (Real.rpow_pos_of_pos hmpos _)) hG2pos)
  -- measurability of the square integrand
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ p.1 ((1 - p.1) * p.2) * (1 - p.1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    show ContinuousOn (fun p : ℝ × ℝ =>
        p.1 ^ (ν₁ - 1) * ((1 - p.1) * p.2) ^ (ν₂ - 1) *
          (1 - p.1 - (1 - p.1) * p.2) ^ (ν₃ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ * A₃ ^ ν₃ /
          (p.1 * A₁ + (1 - p.1) * p.2 * A₂ + (1 - p.1 - (1 - p.1) * p.2) * A₃) ^ (ν₁ + ν₂ + ν₃) *
          (1 - p.1)) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      continuous_fst.continuousOn
    have hsnd : ContinuousOn (fun p : ℝ × ℝ => p.2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      continuous_snd.continuousOn
    have hmem : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        0 < (1 - p.1) * p.2 ∧ 0 < 1 - p.1 - (1 - p.1) * p.2 ∧
          0 < p.1 * A₁ + (1 - p.1) * p.2 * A₂ + (1 - p.1 - (1 - p.1) * p.2) * A₃ := by
      intro p hp
      have ha : 0 < 1 - p.1 := by linarith [hp.1.2]
      have hb : 0 < (1 - p.1) * p.2 := mul_pos ha hp.2.1
      have hc : 0 < 1 - p.1 - (1 - p.1) * p.2 := by
        nlinarith [mul_pos ha (sub_pos.mpr hp.2.2)]
      exact ⟨hb, hc, add_pos (add_pos (mul_pos hp.1.1 hA₁) (mul_pos hb hA₂)) (mul_pos hc hA₃)⟩
    have ca : ContinuousOn (fun p : ℝ × ℝ => 1 - p.1) _ := continuousOn_const.sub hfst
    have cb : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * p.2) _ := ca.mul hsnd
    have cc : ContinuousOn (fun p : ℝ × ℝ => 1 - p.1 - (1 - p.1) * p.2) _ := ca.sub cb
    have cd : ContinuousOn (fun p : ℝ × ℝ =>
        p.1 * A₁ + (1 - p.1) * p.2 * A₂ + (1 - p.1 - (1 - p.1) * p.2) * A₃) _ :=
      ((hfst.mul continuousOn_const).add (cb.mul continuousOn_const)).add (cc.mul continuousOn_const)
    have c1 : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (ν₁ - 1)) _ :=
      hfst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1.1)
    have c2 : ContinuousOn (fun p : ℝ × ℝ => ((1 - p.1) * p.2) ^ (ν₂ - 1)) _ :=
      cb.rpow_const fun p hp => Or.inl (ne_of_gt (hmem p hp).1)
    have c3 : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1 - (1 - p.1) * p.2) ^ (ν₃ - 1)) _ :=
      cc.rpow_const fun p hp => Or.inl (ne_of_gt (hmem p hp).2.1)
    have c4 : ContinuousOn (fun p : ℝ × ℝ =>
        (p.1 * A₁ + (1 - p.1) * p.2 * A₂ + (1 - p.1 - (1 - p.1) * p.2) * A₃) ^ (ν₁ + ν₂ + ν₃)) _ :=
      cd.rpow_const fun p hp => Or.inl (ne_of_gt (hmem p hp).2.2)
    exact (((((c1.mul c2).mul c3).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).div c4 (fun p hp => (Real.rpow_pos_of_pos (hmem p hp).2.2 _).ne') |>.mul ca
  have hGm : Measurable (poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃) := by
    classical
    rw [poe3Square]
    exact ContinuousOn.measurable_piecewise hcont continuousOn_const
      (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo)
  -- the pointwise domination by a product of integrable profiles
  have hnonnegK : ∀ w ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ Kof (min A₂ A₃) w := by
    intro w hw
    rw [hKof]
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _))
          (Real.rpow_nonneg hA₂.le _))
        (Real.rpow_nonneg hA₃.le _))
      (Real.rpow_nonneg hmpos.le _)
  have hnonnegH : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ Hof (min A₂ A₃) u := by
    intro u hu
    have hd : 0 < u * A₁ + (1 - u) * min A₂ A₃ := by
      by_cases hu1 : u = 1
      · subst hu1
        simpa using hA₁
      · have h1 : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
        have h2 : 0 < u * A₁ := mul_pos hu.1 hA₁
        linarith [mul_pos h1 hmpos]
    rw [hHof]
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
          (Real.rpow_nonneg hA₁.le _))
        (Real.rpow_nonneg hmpos.le _))
      (Real.rpow_nonneg (le_of_lt hd) _)
  have hraw_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u ((1 - u) * w) * (1 - u) := by
    intro u hu w hw
    have ha : 0 < 1 - u := sub_pos.mpr hu.2
    have hb : 0 < (1 - u) * w := mul_pos ha hw.1
    have hc : 0 < 1 - u - (1 - u) * w := by nlinarith [mul_pos ha (sub_pos.mpr hw.2)]
    have hd : 0 < u * A₁ + (1 - u) * w * A₂ + (1 - u - (1 - u) * w) * A₃ :=
      add_pos (add_pos (mul_pos hu.1 hA₁) (mul_pos hb hA₂)) (mul_pos hc hA₃)
    unfold poe3Density
    exact mul_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hb.le _))
                (Real.rpow_nonneg hc.le _))
              (Real.rpow_nonneg hA₁.le _))
            (Real.rpow_nonneg hA₂.le _))
          (Real.rpow_nonneg hA₃.le _))
        (Real.rpow_nonneg hd.le _))
      ha.le
  have hexp : ∀ a : ℝ, 0 < a → a ^ (ν₂ - 1) * a ^ (ν₃ - 1) * a = a ^ (ν₂ + ν₃ - 1) := by
    intro a ha
    rw [← Real.rpow_add ha, ← Real.rpow_add_one ha.ne']
    congr 1
    ring
  have hprod : ∀ c : ℝ, 0 < c → ∀ u w : ℝ, 0 < u * A₁ + (1 - u) * c →
      Hof c u * Kof c w =
        (u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ + ν₃ - 1) * A₁ ^ ν₁) *
          (w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₂ ^ ν₂ * A₃ ^ ν₃) /
          (u * A₁ + (1 - u) * c) ^ (ν₁ + ν₂ + ν₃) := by
    intro c hc u w hD
    have hn1 := (Real.rpow_pos_of_pos hc (ν₂ + ν₃)).ne'
    have hn2 := (Real.rpow_pos_of_pos hD (ν₁ + ν₂ + ν₃)).ne'
    rw [hHof, hKof]
    field_simp
  have hfac : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u ((1 - u) * w) * (1 - u) = Hof (S' w) u * Kof (S' w) w := by
    intro u hu w hw
    have ha : 0 < 1 - u := sub_pos.mpr hu.2
    have ha1 : 0 < 1 - w := sub_pos.mpr hw.2
    have hS'w : 0 < S' w := hS'pos w ⟨hw.1.le, hw.2.le⟩
    have haw : 0 < (1 - u) * w := mul_pos ha hw.1
    have hz : 0 < 1 - u - (1 - u) * w := by nlinarith [mul_pos ha ha1]
    have hD : 0 < u * A₁ + (1 - u) * (w * A₂ + (1 - w) * A₃) :=
      add_pos (mul_pos hu.1 hA₁)
        (mul_pos ha (add_pos (mul_pos hw.1 hA₂) (mul_pos (sub_pos.mpr hw.2) hA₃)))
    have hD' : 0 < u * A₁ + (1 - u) * S' w := by
      have h1 : 0 < (1 - u) * S' w := mul_pos ha hS'w
      linarith [mul_pos hu.1 hA₁]
    have hDn : (u * A₁ + (1 - u) * (w * A₂ + (1 - w) * A₃)) ^ (ν₁ + ν₂ + ν₃) ≠ 0 :=
      (Real.rpow_pos_of_pos hD _).ne'
    rw [hprod (S' w) hS'w u w hD', hS']
    unfold poe3Density
    have e2 : u * A₁ + (1 - u) * w * A₂ + (1 - u - (1 - u) * w) * A₃
        = u * A₁ + (1 - u) * (w * A₂ + (1 - w) * A₃) := by ring
    have e1 : 1 - u - (1 - u) * w = (1 - u) * (1 - w) := by ring
    rw [e2, e1, Real.mul_rpow ha.le hw.1.le, Real.mul_rpow ha.le ha1.le,
      div_mul_eq_mul_div₀, div_eq_div_iff hDn hDn]
    linear_combination
      (u * A₁ + (1 - u) * (w * A₂ + (1 - w) * A₃)) ^ (ν₁ + ν₂ + ν₃) *
        (u ^ (ν₁ - 1) * w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ * A₃ ^ ν₃) *
        hexp (1 - u) ha
  have hb2 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u ((1 - u) * w) * (1 - u)
        ≤ Hof (min A₂ A₃) u * Kof (min A₂ A₃) w := by
    intro u hu w hw
    have ha : 0 < 1 - u := sub_pos.mpr hu.2
    have ha1 : 0 ≤ 1 - w := (sub_pos.mpr hw.2).le
    have hS'w : 0 < S' w := hS'pos w ⟨hw.1.le, hw.2.le⟩
    have hD1 : 0 < u * A₁ + (1 - u) * S' w := by
      have h1 : 0 < (1 - u) * S' w := mul_pos ha hS'w
      linarith [mul_pos hu.1 hA₁]
    have hD2 : 0 < u * A₁ + (1 - u) * min A₂ A₃ := by
      have h1 : 0 < (1 - u) * min A₂ A₃ := mul_pos ha hmpos
      linarith [mul_pos hu.1 hA₁]
    rw [hfac u hu w hw, hprod (S' w) hS'w u w hD1, hprod (min A₂ A₃) hmpos u w hD2]
    have hPQ : 0 ≤ (u ^ (ν₁ - 1) * (1 - u) ^ (ν₂ + ν₃ - 1) * A₁ ^ ν₁) *
        (w ^ (ν₂ - 1) * (1 - w) ^ (ν₃ - 1) * A₂ ^ ν₂ * A₃ ^ ν₃) :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hA₁.le _))
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg ha1 _))
            (Real.rpow_nonneg hA₂.le _))
          (Real.rpow_nonneg hA₃.le _))
    have hle : (u * A₁ + (1 - u) * min A₂ A₃) ^ (ν₁ + ν₂ + ν₃)
        ≤ (u * A₁ + (1 - u) * S' w) ^ (ν₁ + ν₂ + ν₃) :=
      Real.rpow_le_rpow hD2.le
        (add_le_add (le_refl (u * A₁))
          (mul_le_mul_of_nonneg_left (hS'ge w ⟨hw.1.le, hw.2.le⟩) ha.le))
        (by linarith [hν₁, hν₂, hν₃])
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hD1 _) (Real.rpow_pos_of_pos hD2 _)).mpr
      (mul_le_mul_of_nonneg_left hle hPQ)
  have hbnd : ∀ z : ℝ × ℝ, z ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 →
      0 ≤ poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ z ∧
        poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ z ≤ Hof (min A₂ A₃) z.1 * Kof (min A₂ A₃) z.2 := by
    intro z hz
    have hg2 : 0 ≤ Hof (min A₂ A₃) z.1 * Kof (min A₂ A₃) z.2 :=
      mul_nonneg (hnonnegH z.1 hz.1) (hnonnegK z.2 hz.2)
    rw [poe3Square]
    by_cases hzU : z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hzU]
      exact ⟨hraw_nonneg z.1 hzU.1 z.2 hzU.2, hb2 z.1 hzU.1 z.2 hzU.2⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ hzU]
      exact ⟨le_refl 0, hg2⟩
  have hnn : ∀ᵐ z ∂(MeasureTheory.volume.prod MeasureTheory.volume).restrict
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1),
      0 ≤ poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ z :=
    (MeasureTheory.ae_restrict_iff'
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)).mpr
      (Filter.Eventually.of_forall fun z hz => (hbnd z hz).1)
  have hle : ∀ᵐ z ∂(MeasureTheory.volume.prod MeasureTheory.volume).restrict
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1),
      poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ z ≤ Hof (min A₂ A₃) z.1 * Kof (min A₂ A₃) z.2 :=
    (MeasureTheory.ae_restrict_iff'
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)).mpr
      (Filter.Eventually.of_forall fun z hz => (hbnd z hz).2)
  have hint : MeasureTheory.IntegrableOn
      (Function.uncurry (fun u w => poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w)))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hg' : Integrable (fun z : ℝ × ℝ => Hof (min A₂ A₃) z.1 * Kof (min A₂ A₃) z.2)
        ((MeasureTheory.volume.prod MeasureTheory.volume).restrict
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) := by
      rw [← MeasureTheory.Measure.prod_restrict]
      exact hg₁I.mul_prod hg₂I
    have hGint : Integrable (poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃)
        ((MeasureTheory.volume.prod MeasureTheory.volume).restrict
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) :=
      hg'.mono_nonneg hGm.aestronglyMeasurable hnn hle
    exact hGint
  -- triangle → square
  have hstep1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..(1 - u), poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u v)
        = ∫ w in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w) := by
    intro u hu
    have hpos : 0 < 1 - u := sub_pos.mpr hu.2
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun w : ℝ => (1 - u) * w) (f' := fun _ => 1 - u)
      (g := poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u) (a := (0 : ℝ)) (b := 1)
      (continuousOn_const.mul continuousOn_id)
      (fun x _ => ((hasDerivAt_id x).const_mul (1 - u)).congr_deriv (mul_one _))
      (fun x _ => hpos.le)
    simp only [mul_zero, mul_one] at hsub
    have h2 : (∫ w in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w))
        = ∫ w in (0 : ℝ)..1, poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u ((1 - u) * w) * (1 - u) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      intro w hw
      exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_prod.mpr ⟨hu, hw⟩)
    rw [h2]
    exact hsub.symm
  -- the inner integral in `u`
  have hC : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w))
        = (Real.Gamma ν₁ * Real.Gamma (ν₂ + ν₃) / Real.Gamma (ν₁ + ν₂ + ν₃)) * Kof (S' w) w := by
    intro w hw
    have hsq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w) = Hof (S' w) u * Kof (S' w) w := by
      intro u hu
      rw [poe3Square, Set.piecewise_eq_of_mem _ _ _ (Set.mem_prod.mpr ⟨hu, hw⟩)]
      exact hfac u hu w hw
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun u => poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w))
      (g := fun u => Hof (S' w) u * Kof (S' w) w)
      hsq,
      intervalIntegral.integral_mul_const,
      hHofint (S' w) (hS'pos w ⟨hw.1.le, hw.2.le⟩)]
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun u => ∫ v in (0 : ℝ)..(1 - u), poe3Density A₁ A₂ A₃ ν₁ ν₂ ν₃ u v)
      (g := fun u => ∫ w in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w))
      hstep1,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  show (Real.Gamma (ν₁ + ν₂ + ν₃) / (Real.Gamma ν₁ * Real.Gamma ν₂ * Real.Gamma ν₃)) *
      (∫ w in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w)) = 1
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun w => ∫ u in (0 : ℝ)..1, poe3Square A₁ A₂ A₃ ν₁ ν₂ ν₃ (u, w))
      (g := fun w =>
        (Real.Gamma ν₁ * Real.Gamma (ν₂ + ν₃) / Real.Gamma (ν₁ + ν₂ + ν₃)) * Kof (S' w) w)
      hC,
    intervalIntegral.integral_const_mul, hKofS]
  field_simp

/-! ## A5. Unbiased coupled MCMC telescoping identity -/

/-- Telescoping sum of first differences over a contiguous range `Ico (m + 1) n`. -/
lemma telescoping_Ico (f : ℕ → ℝ) (m : ℕ) : ∀ n, m + 1 ≤ n →
    ∑ t ∈ Finset.Ico (m + 1) n, (f t - f (t - 1)) = f (n - 1) - f m := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    by_cases hmn : m + 1 = n + 1
    · have hmn0 : m = n := by omega
      subst hmn0
      simp
    · have hmn' : m + 1 ≤ n := by omega
      have hi := ih hmn'
      have hins : Finset.Ico (m + 1) (n + 1) = insert n (Finset.Ico (m + 1) n) :=
        Nat.Ico_succ_right_eq_insert_Ico hmn'
      rw [hins, Finset.sum_insert (by simp), hi]
      have hn1 : n + 1 - 1 = n := by omega
      rw [hn1]
      ring

theorem coupled_mcmc_unbiased_telescoping : CascadeVNext.Phase3CascadeSpec.coupled_mcmc_unbiased_telescoping := by
  -- NOTE: the frozen statement of this target in `Phase3CascadeSpec.lean` does not parse
  -- (`(T k : ℕ), k ≤ T → (hX hY : ℕ → Ω → ℝ) (τ : Ω → ℕ),` puts binders after an arrow).
  -- This proof is written for the statement with the binder list repaired as
  -- `(T k : ℕ) (hX hY : ℕ → Ω → ℝ) (τ : Ω → ℕ), k ≤ T → ...`.
  intro Ω _ μ T k hX hY τ hk hτ hcouple hIX hIY hmarg
  -- the random-length sum equals a fixed finite sum, pointwise
  have hfix : ∀ ω, hX k ω + ∑ t ∈ Finset.Ico (k + 1) (τ ω), (hX t ω - hY (t - 1) ω)
      = hX k ω + ∑ t ∈ Finset.Ico (k + 1) (T + 1), (hX t ω - hY (t - 1) ω) := by
    intro ω
    have hT := hτ ω
    congr 1
    refine Finset.sum_subset (Finset.Ico_subset_Ico (by omega) (by omega)) fun t ht ht' => ?_
    have h1 := (Finset.mem_Ico.mp ht).1
    have hle : τ ω ≤ t := by
      by_contra hcon
      exact ht' (Finset.mem_Ico.mpr ⟨h1, lt_of_not_ge hcon⟩)
    rw [hcouple t ω hle, sub_self]
  have hintsum : ∀ t ∈ Finset.Ico (k + 1) (T + 1), Integrable (fun ω => hX t ω - hY (t - 1) ω) μ := by
    intro t ht
    have htT : t ≤ T := Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2
    exact (hIX t htT).sub (hIY (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT))
  have hint : Integrable
      (fun ω => hX k ω + ∑ t ∈ Finset.Ico (k + 1) (T + 1), (hX t ω - hY (t - 1) ω)) μ :=
    (hIX k hk).add (MeasureTheory.integrable_finsetSum _ hintsum)
  have hsum : ∑ t ∈ Finset.Ico (k + 1) (T + 1), (∫ ω, hX t ω - hY (t - 1) ω ∂μ)
      = ∑ t ∈ Finset.Ico (k + 1) (T + 1), ((∫ ω, hX t ω ∂μ) - ∫ ω, hX (t - 1) ω ∂μ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htT : t ≤ T := Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2
    have ht1 : k + 1 ≤ t := (Finset.mem_Ico.mp ht).1
    rw [integral_sub (hIX t htT) (hIY (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)),
      ← hmarg t ht1 htT]
  have htele : ∑ t ∈ Finset.Ico (k + 1) (T + 1), ((∫ ω, hX t ω ∂μ) - ∫ ω, hX (t - 1) ω ∂μ)
      = (∫ ω, hX T ω ∂μ) - ∫ ω, hX k ω ∂μ := by
    have h := telescoping_Ico (fun j => ∫ ω, hX j ω ∂μ) k (T + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h
  have hcongr : (∫ ω, hX k ω + ∑ t ∈ Finset.Ico (k + 1) (τ ω), (hX t ω - hY (t - 1) ω) ∂μ)
      = ∫ ω, hX k ω + ∑ t ∈ Finset.Ico (k + 1) (T + 1), (hX t ω - hY (t - 1) ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hfix)
  rw [hcongr, integral_add (hIX k hk) (MeasureTheory.integrable_finsetSum _ hintsum),
    MeasureTheory.integral_finsetSum _ hintsum]
  rw [hsum, htele]
  ring

/-! ## A6. Finite-state Metropolis–Hastings detailed balance & invariance -/

/-- For nonnegative `a`, `b`: `a * min 1 (b / a) = min a b`. -/
lemma mul_min_one_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * min 1 (b / a) = min a b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [min_eq_left hb, zero_mul]
  · by_cases h : b / a ≤ 1
    · have hba : b ≤ a := (div_le_one ha).mp h
      rw [min_eq_right h, mul_div_cancel₀ _ ha.ne', min_eq_right hba]
    · have hab : a ≤ b := by
        have h1 := (le_div_iff₀ ha).mp (le_of_not_ge h)
        linarith
      rw [min_eq_left (le_of_not_ge h), mul_one, min_eq_left hab]

theorem mh_detailed_balance_invariant : CascadeVNext.Phase3CascadeSpec.mh_detailed_balance_invariant := by
  intro n target Q ht hQ hQrow _hQsup
  dsimp only
  -- the off-diagonal acceptance flows are symmetric
  have hflow : ∀ i j : Fin n, i ≠ j →
      target i * CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j
        = min (target i * Q i j) (target j * Q j i) := by
    intro i j hij
    rw [CascadeVNext.Phase3CascadeSpec.mhKernel, ite_eq_right hij, ← mul_assoc]
    exact mul_min_one_div _ _ (mul_nonneg (ht i).le (hQ i j)) (mul_nonneg (ht j).le (hQ j i))
  have hPnn : ∀ i j : Fin n, 0 ≤ CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [CascadeVNext.Phase3CascadeSpec.mhKernel, ite_eq_left rfl]
      have h1 : (∑ k ∈ Finset.univ.erase i,
          Q i k * min 1 (target k * Q k i / (target i * Q i k))) ≤ ∑ k ∈ Finset.univ.erase i, Q i k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact (mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) _) (hQ i k)).trans_eq (mul_one _)
      have h2 := Finset.sum_erase_add Finset.univ (fun k => Q i k) (Finset.mem_univ i)
      rw [hQrow i] at h2
      have h3 : 0 ≤ Q i i := hQ i i
      linarith
    · rw [CascadeVNext.Phase3CascadeSpec.mhKernel, ite_eq_right hij]
      exact mul_nonneg (hQ i j)
        (le_min zero_le_one (div_nonneg (mul_nonneg (ht j).le (hQ j i))
          (mul_nonneg (ht i).le (hQ i j))))
  have hDB : ∀ i j : Fin n,
      target i * CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j
        = target j * CascadeVNext.Phase3CascadeSpec.mhKernel target Q j i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hflow i j hij, hflow j i (Ne.symm hij), min_comm]
  have hProw : ∀ i : Fin n, ∑ j, CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j = 1 := by
    intro i
    have h1 := Finset.sum_erase_add Finset.univ
      (fun j => CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j) (Finset.mem_univ i)
    have h2 : ∑ j ∈ Finset.univ.erase i, CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j
        = ∑ j ∈ Finset.univ.erase i, Q i j * min 1 (target j * Q j i / (target i * Q i j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [CascadeVNext.Phase3CascadeSpec.mhKernel, ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
    rw [h2] at h1
    rw [CascadeVNext.Phase3CascadeSpec.mhKernel, ite_eq_left rfl] at h1
    linarith
  refine ⟨hPnn, hProw, hDB, ?_⟩
  intro j
  calc ∑ i, target i * CascadeVNext.Phase3CascadeSpec.mhKernel target Q i j
      = ∑ i, target j * CascadeVNext.Phase3CascadeSpec.mhKernel target Q j i :=
        Finset.sum_congr rfl fun i _ => hDB i j
    _ = target j * ∑ i, CascadeVNext.Phase3CascadeSpec.mhKernel target Q j i := by
        rw [Finset.mul_sum]
    _ = target j := by rw [hProw j, mul_one]

/-! ## A7. Thermodynamic integration derivatives & convexity of log Z -/

/-- Variance expansion for a weighted sum: `∑ c (l - m)²` in terms of the first two moments. -/
lemma sum_sq_sub (n : ℕ) (c l : Fin n → ℝ) (m : ℝ) :
    (∑ i, c i * (l i - m) ^ 2)
      = (∑ i, c i * l i * l i) - 2 * m * (∑ i, c i * l i) + m ^ 2 * (∑ i, c i) := by
  have e : ∀ i : Fin n, c i * (l i - m) ^ 2
      = c i * l i * l i - 2 * m * (c i * l i) + m ^ 2 * c i := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem tempering_log_z_convex : CascadeVNext.Phase3CascadeSpec.tempering_log_z_convex := by
  intro n w ℓ β hw hwex
  obtain ⟨i₀, hi₀⟩ := hwex
  -- the partition function is strictly positive
  have hZpos : 0 < ∑ i, w i * Real.exp (β * ℓ i) := by
    have h3 := Finset.single_le_sum (f := fun i => w i * Real.exp (β * ℓ i))
      (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ i₀)
    by_contra hcon
    have h4 : w i₀ * Real.exp (β * ℓ i₀) ≤ 0 := le_trans h3 (not_lt.mp hcon)
    linarith [mul_pos hi₀ (Real.exp_pos (β * ℓ i₀))]
  have hZn : (∑ i, w i * Real.exp (β * ℓ i)) ≠ 0 := hZpos.ne'
  have dterm : ∀ i : Fin n, HasDerivAt (fun b => w i * Real.exp (b * ℓ i))
      (w i * Real.exp (β * ℓ i) * ℓ i) β := by
    intro i
    have h1 : HasDerivAt (fun b : ℝ => b * ℓ i) (ℓ i) β := by
      simpa using (hasDerivAt_id β).mul_const (ℓ i)
    exact ((hasDerivAt_const β (w i)).mul (h1.exp)).congr_deriv (by ring)
  have dZ : HasDerivAt (fun b => ∑ i, w i * Real.exp (b * ℓ i))
      (∑ i, w i * Real.exp (β * ℓ i) * ℓ i) β :=
    HasDerivAt.fun_sum fun i _ => dterm i
  have dN : HasDerivAt (fun b => ∑ i, w i * Real.exp (b * ℓ i) * ℓ i)
      (∑ i, w i * Real.exp (β * ℓ i) * ℓ i * ℓ i) β :=
    HasDerivAt.fun_sum fun i _ => (dterm i).mul_const (ℓ i)
  refine ⟨HasDerivAt.log dZ hZn, ?_, ?_⟩
  · show HasDerivAt
      (fun b => (∑ i, w i * Real.exp (b * ℓ i) * ℓ i) / ∑ i, w i * Real.exp (b * ℓ i))
      ((∑ i, w i * Real.exp (β * ℓ i) *
        (ℓ i - (∑ i, w i * Real.exp (β * ℓ i) * ℓ i) / ∑ i, w i * Real.exp (β * ℓ i)) ^ 2) /
        ∑ i, w i * Real.exp (β * ℓ i)) β
    refine ((dN.div dZ hZn).congr_deriv ?_)
    rw [sum_sq_sub]
    field_simp
    ring
  · show 0 ≤ (∑ i, w i * Real.exp (β * ℓ i) *
      (ℓ i - (∑ i, w i * Real.exp (β * ℓ i) * ℓ i) / ∑ i, w i * Real.exp (β * ℓ i)) ^ 2) /
      ∑ i, w i * Real.exp (β * ℓ i)
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (sq_nonneg _)) hZpos.le

/-! ## A8. Equal-thermodynamic-length tempering ladder optimality -/

theorem tempering_path_cauchy_schwarz_optimal : CascadeVNext.Phase3CascadeSpec.tempering_path_cauchy_schwarz_optimal := by
  intro L Δ Λ hL hΛ
  have hL0 : (L : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hL
  have hkey : (∑ k, (Δ k - Λ / (L : ℝ)) ^ 2) = (∑ k, (Δ k) ^ 2) - Λ ^ 2 / (L : ℝ) := by
    have e1 : ∀ k : Fin L, (Δ k - Λ / (L : ℝ)) ^ 2
        = (Δ k) ^ 2 - 2 * (Λ / (L : ℝ)) * Δ k + (Λ / (L : ℝ)) ^ 2 := fun k => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hΛ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hnn : 0 ≤ ∑ k, (Δ k - Λ / (L : ℝ)) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    rw [h, sub_self, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at hkey
    intro k
    have h0 := hkey k (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp h0]
  · intro h
    have h0 : (∑ k, (Δ k - Λ / (L : ℝ)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [h k]
    linarith

/-! ## Aliases in the module namespace -/

namespace Phase3Cascade

/-- Alias of `CascadeVNext.defensive_domination_ess_tv`. -/
theorem defensive_domination_ess_tv : CascadeVNext.Phase3CascadeSpec.defensive_domination_ess_tv :=
  CascadeVNext.defensive_domination_ess_tv

/-- Alias of `CascadeVNext.second_moment_reweight_monotone`. -/
theorem second_moment_reweight_monotone :
    CascadeVNext.Phase3CascadeSpec.second_moment_reweight_monotone :=
  CascadeVNext.second_moment_reweight_monotone

/-- Alias of `CascadeVNext.poe_beta_transform_pushforward`. -/
theorem poe_beta_transform_pushforward : CascadeVNext.Phase3CascadeSpec.poe_beta_transform_pushforward :=
  CascadeVNext.poe_beta_transform_pushforward

/-- Alias of `CascadeVNext.feynman_poe_dirichlet_norm_three`. -/
theorem feynman_poe_dirichlet_norm_three :
    CascadeVNext.Phase3CascadeSpec.feynman_poe_dirichlet_norm_three :=
  CascadeVNext.feynman_poe_dirichlet_norm_three

/-- Alias of `CascadeVNext.coupled_mcmc_unbiased_telescoping`. -/
theorem coupled_mcmc_unbiased_telescoping :
    CascadeVNext.Phase3CascadeSpec.coupled_mcmc_unbiased_telescoping :=
  CascadeVNext.coupled_mcmc_unbiased_telescoping

/-- Alias of `CascadeVNext.mh_detailed_balance_invariant`. -/
theorem mh_detailed_balance_invariant : CascadeVNext.Phase3CascadeSpec.mh_detailed_balance_invariant :=
  CascadeVNext.mh_detailed_balance_invariant

/-- Alias of `CascadeVNext.tempering_log_z_convex`. -/
theorem tempering_log_z_convex : CascadeVNext.Phase3CascadeSpec.tempering_log_z_convex :=
  CascadeVNext.tempering_log_z_convex

/-- Alias of `CascadeVNext.tempering_path_cauchy_schwarz_optimal`. -/
theorem tempering_path_cauchy_schwarz_optimal :
    CascadeVNext.Phase3CascadeSpec.tempering_path_cauchy_schwarz_optimal :=
  CascadeVNext.tempering_path_cauchy_schwarz_optimal

end Phase3Cascade

end CascadeVNext

#print axioms CascadeVNext.defensive_domination_ess_tv
#print axioms CascadeVNext.second_moment_reweight_monotone
#print axioms CascadeVNext.poe_beta_transform_pushforward
#print axioms CascadeVNext.feynman_poe_dirichlet_norm_three
#print axioms CascadeVNext.coupled_mcmc_unbiased_telescoping
#print axioms CascadeVNext.mh_detailed_balance_invariant
#print axioms CascadeVNext.tempering_log_z_convex
#print axioms CascadeVNext.tempering_path_cauchy_schwarz_optimal
