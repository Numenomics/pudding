import CascadeVNext.Phase3GpCertSpec
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — GP Marginalization & CertifiedCore Exterior Ceiling Proofs

Proves G1–G4 from `Phase3GpCertSpec.lean`:
- `latent_gaussian_marginal_identity`: exact 1-D latent-Gaussian marginalization `Z(θ)`.
- `matern12_markov_kalman_factorization`: exact 1-D Matérn-1/2 Markov precision & covariance law.
- `geometric_slab_exterior_tail_1d`: soundness of 1-D geometric-slab + exponential-tail bound.
- `quadrant_exponential_tail_2d`: soundness of 2-D quadrant exponential-tail majorization.
-/

noncomputable section

open Real MeasureTheory
open scoped BigOperators ENNReal

namespace CascadeVNext
namespace Phase3GpCert

/-- G1: Exact marginalization identity for a hyperparameter-dependent latent-Gaussian
model `f ~ N(m, k)`, `y | f ~ N(f, sigma^2)`. -/
theorem latent_gaussian_marginal_identity :
    CascadeVNext.Phase3GpCertSpec.LatentGaussianMarginalIdentityProp := by
  intro m k sigma y hk hsigma
  have hk_s : 0 < k + sigma ^ 2 := by positivity
  have hks : 0 < 2 * k * sigma ^ 2 := by positivity
  set v := k + sigma ^ 2
  set μ_post := (sigma ^ 2 * m + k * y) / v
  set a := v / (2 * k * sigma ^ 2)
  have ha : 0 < a := by positivity
  have hcomplete : ∀ f : ℝ,
      -((f - m) ^ 2) / (2 * k) + -((y - f) ^ 2) / (2 * sigma ^ 2) =
        -((y - m) ^ 2) / (2 * v) + (-a) * (f - μ_post) ^ 2 := by
    intro f
    have hv_ne : v ≠ 0 := ne_of_gt hk_s
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hs_ne : sigma ≠ 0 := ne_of_gt hsigma
    simp only [a, μ_post, v]
    field_simp
    ring
  have hfun : (fun f : ℝ =>
      (Real.sqrt (2 * Real.pi * k))⁻¹ * Real.exp (-((f - m) ^ 2) / (2 * k)) *
      ((Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ * Real.exp (-((y - f) ^ 2) / (2 * sigma ^ 2)))) =
      fun f : ℝ =>
        ((Real.sqrt (2 * Real.pi * k))⁻¹ * (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ *
          Real.exp (-((y - m) ^ 2) / (2 * v))) *
        Real.exp ((-a) * (f - μ_post) ^ 2) := by
    ext f
    have hc := hcomplete f
    calc (Real.sqrt (2 * Real.pi * k))⁻¹ * Real.exp (-((f - m) ^ 2) / (2 * k)) *
          ((Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ * Real.exp (-((y - f) ^ 2) / (2 * sigma ^ 2)))
        = (Real.sqrt (2 * Real.pi * k))⁻¹ * (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ *
          (Real.exp (-((f - m) ^ 2) / (2 * k)) * Real.exp (-((y - f) ^ 2) / (2 * sigma ^ 2))) := by
            ring
      _ = (Real.sqrt (2 * Real.pi * k))⁻¹ * (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ *
          Real.exp (-((f - m) ^ 2) / (2 * k) + -((y - f) ^ 2) / (2 * sigma ^ 2)) := by
            rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * k))⁻¹ * (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ *
          Real.exp (-((y - m) ^ 2) / (2 * v) + (-a) * (f - μ_post) ^ 2) := by
            rw [hc]
      _ = ((Real.sqrt (2 * Real.pi * k))⁻¹ * (Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ *
            Real.exp (-((y - m) ^ 2) / (2 * v))) *
          Real.exp ((-a) * (f - μ_post) ^ 2) := by
            rw [Real.exp_add]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ => Real.exp ((-a) * t ^ 2)) μ_post,
    integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 2 * Real.pi * k := by positivity
  have h2 : 0 < 2 * Real.pi * sigma ^ 2 := by positivity
  have h3 : 0 < 2 * Real.pi * v := by positivity
  have h_sqrt : Real.sqrt (Real.pi / a) =
      Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * sigma ^ 2) /
        Real.sqrt (2 * Real.pi * v) := by
    have hprod : Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * sigma ^ 2) =
        Real.sqrt ((2 * Real.pi * k) * (2 * Real.pi * sigma ^ 2)) :=
      (Real.sqrt_mul h1.le _).symm
    rw [hprod, ← Real.sqrt_div (by positivity)]
    congr 1
    simp only [a, v]
    have hv_ne : (k + sigma ^ 2) ≠ 0 := ne_of_gt hk_s
    field_simp
  rw [h_sqrt]
  have hs1 : Real.sqrt (2 * Real.pi * k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hs2 : Real.sqrt (2 * Real.pi * sigma ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2)
  have hs3 : Real.sqrt (2 * Real.pi * v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3)
  field_simp

/-- G2: Exact 1-D Matérn-1/2 Markov / Kalman precision factorization and
stationary covariance invariance. -/
theorem matern12_markov_kalman_factorization :
    CascadeVNext.Phase3GpCertSpec.Matern12MarkovKalmanFactorizationProp := by
  intro α ell dt f0 f1 hα hell hdt
  set a := Real.exp (-dt / ell)
  set q := α ^ 2 * (1 - a ^ 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have hneg : -dt / ell < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hdt) hell
  have ha_lt_one : a < 1 := Real.exp_lt_one_iff.mpr hneg
  have ha2_lt_one : a ^ 2 < 1 := by nlinarith
  have hq_pos : 0 < q := mul_pos (sq_pos_of_pos hα) (sub_pos.mpr ha2_lt_one)
  refine ⟨⟨ha_pos, ha_lt_one, hq_pos⟩, ?_, ?_, ?_⟩
  · dsimp only [a, q]; ring
  · have hα_ne : α ≠ 0 := ne_of_gt hα
    have hα2_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    rw [div_add_div _ _ hα2_ne hq_ne, div_eq_div_iff (mul_ne_zero hα2_ne hq_ne) hq_ne]
    dsimp only [a, q]
    ring
  · dsimp only [a, q]; ring

private lemma lintegral_exp_neg_mul_Ici {R α : ℝ} (hα : 0 < α) :
    (∫⁻ x in Set.Ici R, ENNReal.ofReal (Real.exp (-α * (x - R)))) =
      ENNReal.ofReal (1 / α) := by
  have hshift :
      (∫⁻ x in Set.Ici R, ENNReal.ofReal (Real.exp (-α * (x - R)))) =
        ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) R
    have hcomp := (hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight R).measurableEmbedding
      (fun x => ENNReal.ofReal (Real.exp (-α * (x - R)))) (Set.Ici R)).symm
    have hpre : ((fun t : ℝ => t + R) ⁻¹' Set.Ici R) = Set.Ici (0 : ℝ) := by
      ext t; simp [Set.mem_Ici]
    rw [hpre] at hcomp
    simpa [add_sub_cancel_right] using hcomp
  rw [hshift]
  have hint_eq :
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t))) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) := by
    rw [← setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [hint_eq]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-α * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hval := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) (0 : ℝ)
  have hval' : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x)) = 1 / α := by
    rw [hval]
    simp [mul_zero, Real.exp_zero]
  rw [hval']

/-- G3: Soundness of 1-D geometric-slab + exponential-tail exterior upper bound. -/
theorem geometric_slab_exterior_tail_1d :
    CascadeVNext.Phase3GpCertSpec.GeometricSlabExteriorTail1dProp := by
  intro K s g U gK α hs_mono hg_meas hU hα htail
  have h_sub : Set.Ici (s 0) ⊆
      (⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ)) ∪ Set.Ici (s (Fin.last K)) := by
    intro x hx
    rw [Set.mem_Ici] at hx
    by_cases hlast : s (Fin.last K) ≤ x
    · exact Or.inr hlast
    · push Not at hlast
      have hex : ∀ (K : ℕ) (s : Fin (K + 1) → ℝ),
          (∀ i : Fin K, s i.castSucc ≤ s i.succ) →
          s 0 ≤ x → x < s (Fin.last K) →
          ∃ i : Fin K, s i.castSucc ≤ x ∧ x ≤ s i.succ := by
        intro K'
        induction K' with
        | zero =>
          intro s' _ hx0 hx1
          exact False.elim (not_le_of_gt hx1 hx0)
        | succ n ih =>
          intro s' hs' hx0 hx1
          by_cases hprev : s' (Fin.last n).castSucc ≤ x
          · exact ⟨Fin.last n, hprev, hx1.le⟩
          · push Not at hprev
            have hs_sub : ∀ i : Fin n, s' i.castSucc.castSucc ≤ s' i.succ.castSucc :=
              fun i => hs' i.castSucc
            obtain ⟨j, hj1, hj2⟩ := ih (fun i => s' i.castSucc) hs_sub hx0 hprev
            exact ⟨j.castSucc, hj1, hj2⟩
      obtain ⟨i, hi1, hi2⟩ := hex K s hs_mono hx hlast
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩)
  have h1 : (∫⁻ x in Set.Ici (s 0), ENNReal.ofReal (Real.exp (g x))) ≤
      ∫⁻ x in (⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ)) ∪ Set.Ici (s (Fin.last K)),
        ENNReal.ofReal (Real.exp (g x)) :=
    lintegral_mono' (Measure.restrict_mono h_sub le_rfl) le_rfl
  have h2 := lintegral_union_le (μ := volume) (fun x => ENNReal.ofReal (Real.exp (g x)))
    (⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ)) (Set.Ici (s (Fin.last K)))
  have h3 : (∫⁻ x in ⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ),
      ENNReal.ofReal (Real.exp (g x))) ≤
      ∑ i : Fin K, ∫⁻ x in Set.Icc (s i.castSucc) (s i.succ),
        ENNReal.ofReal (Real.exp (g x)) :=
    (lintegral_iUnion_le (fun i : Fin K => Set.Icc (s i.castSucc) (s i.succ))
      (fun x => ENNReal.ofReal (Real.exp (g x)))).trans_eq (tsum_fintype _)
  have hslab : ∀ i : Fin K,
      (∫⁻ x in Set.Icc (s i.castSucc) (s i.succ), ENNReal.ofReal (Real.exp (g x))) ≤
        ENNReal.ofReal ((s i.succ - s i.castSucc) * Real.exp (U i)) := by
    intro i
    calc (∫⁻ x in Set.Icc (s i.castSucc) (s i.succ), ENNReal.ofReal (Real.exp (g x)))
        ≤ ∫⁻ _ in Set.Icc (s i.castSucc) (s i.succ), ENNReal.ofReal (Real.exp (U i)) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx => ?_)
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hU i x hx))
      _ = ENNReal.ofReal (Real.exp (U i)) * volume (Set.Icc (s i.castSucc) (s i.succ)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((s i.succ - s i.castSucc) * Real.exp (U i)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have htail_bound :
      (∫⁻ x in Set.Ici (s (Fin.last K)), ENNReal.ofReal (Real.exp (g x))) ≤
        ENNReal.ofReal (Real.exp gK / α) := by
    calc (∫⁻ x in Set.Ici (s (Fin.last K)), ENNReal.ofReal (Real.exp (g x)))
        ≤ ∫⁻ x in Set.Ici (s (Fin.last K)),
            ENNReal.ofReal (Real.exp gK * Real.exp (-α * (x - s (Fin.last K)))) := by
          refine setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun x hx => ?_)
          rw [← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [htail x hx]))
      _ = ENNReal.ofReal (Real.exp gK) *
            ∫⁻ x in Set.Ici (s (Fin.last K)),
              ENNReal.ofReal (Real.exp (-α * (x - s (Fin.last K)))) := by
          have hmul : ∀ x, ENNReal.ofReal (Real.exp gK * Real.exp (-α * (x - s (Fin.last K)))) =
              ENNReal.ofReal (Real.exp gK) * ENNReal.ofReal (Real.exp (-α * (x - s (Fin.last K)))) :=
            fun x => ENNReal.ofReal_mul (Real.exp_pos _).le
          simp_rw [hmul]
          rw [lintegral_const_mul _ (by fun_prop)]
      _ = ENNReal.ofReal (Real.exp gK) * ENNReal.ofReal (1 / α) := by
          rw [lintegral_exp_neg_mul_Ici hα]
      _ = ENNReal.ofReal (Real.exp gK / α) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_one_div]
  have hsum_slabs :
      (∑ i : Fin K, ∫⁻ x in Set.Icc (s i.castSucc) (s i.succ),
        ENNReal.ofReal (Real.exp (g x))) ≤
        ENNReal.ofReal (∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i)) := by
    calc (∑ i : Fin K, ∫⁻ x in Set.Icc (s i.castSucc) (s i.succ),
          ENNReal.ofReal (Real.exp (g x)))
        ≤ ∑ i : Fin K, ENNReal.ofReal ((s i.succ - s i.castSucc) * Real.exp (U i)) :=
          Finset.sum_le_sum fun i _ => hslab i
      _ = ENNReal.ofReal (∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i)) := by
          symm
          apply ENNReal.ofReal_sum_of_nonneg
          intro i _
          exact mul_nonneg (sub_nonneg.mpr (hs_mono i)) (Real.exp_pos _).le
  have hsum_nonneg : 0 ≤ ∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hs_mono i)) (Real.exp_pos _).le
  calc (∫⁻ x in Set.Ici (s 0), ENNReal.ofReal (Real.exp (g x)))
      ≤ (∫⁻ x in (⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ)) ∪
          Set.Ici (s (Fin.last K)), ENNReal.ofReal (Real.exp (g x))) := h1
    _ ≤ (∫⁻ x in ⋃ i : Fin K, Set.Icc (s i.castSucc) (s i.succ),
          ENNReal.ofReal (Real.exp (g x))) +
        (∫⁻ x in Set.Ici (s (Fin.last K)), ENNReal.ofReal (Real.exp (g x))) := h2
    _ ≤ (∑ i : Fin K, ∫⁻ x in Set.Icc (s i.castSucc) (s i.succ),
          ENNReal.ofReal (Real.exp (g x))) +
        (∫⁻ x in Set.Ici (s (Fin.last K)), ENNReal.ofReal (Real.exp (g x))) :=
          add_le_add h3 le_rfl
    _ ≤ ENNReal.ofReal (∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i)) +
        ENNReal.ofReal (Real.exp gK / α) := add_le_add hsum_slabs htail_bound
    _ = ENNReal.ofReal ((∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i)) +
          Real.exp gK / α) :=
          (ENNReal.ofReal_add hsum_nonneg (div_nonneg (Real.exp_pos _).le hα.le)).symm

/-- G4: Soundness of 2-D quadrant exponential-tail majorization. -/
theorem quadrant_exponential_tail_2d :
    CascadeVNext.Phase3GpCertSpec.QuadrantExponentialTail2dProp := by
  intro pi_tilde C α β Rx Ry hmeas hC hα hβ hbound
  have hmono :
      (∫⁻ p in Set.Ici Rx ×ˢ Set.Ici Ry, ENNReal.ofReal (pi_tilde p)) ≤
        ∫⁻ p in Set.Ici Rx ×ˢ Set.Ici Ry,
          ENNReal.ofReal (C * Real.exp (-α * (p.1 - Rx)) * Real.exp (-β * (p.2 - Ry))) := by
    refine setLIntegral_mono_ae' (measurableSet_Ici.prod measurableSet_Ici)
      (ae_of_all _ fun p hp => ?_)
    have hmul : C * Real.exp (-α * (p.1 - Rx)) * Real.exp (-β * (p.2 - Ry)) =
        C * Real.exp (-α * (p.1 - Rx) - β * (p.2 - Ry)) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hmul]
    exact ENNReal.ofReal_le_ofReal (hbound p.1 p.2 hp.1 hp.2)
  have hprod :
      (∫⁻ p in Set.Ici Rx ×ˢ Set.Ici Ry,
        ENNReal.ofReal (C * Real.exp (-α * (p.1 - Rx)) * Real.exp (-β * (p.2 - Ry)))) =
        ENNReal.ofReal C *
          ((∫⁻ x in Set.Ici Rx, ENNReal.ofReal (Real.exp (-α * (x - Rx)))) *
           (∫⁻ y in Set.Ici Ry, ENNReal.ofReal (Real.exp (-β * (y - Ry))))) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have hsplit : (fun p : ℝ × ℝ =>
        ENNReal.ofReal (C * Real.exp (-α * (p.1 - Rx)) * Real.exp (-β * (p.2 - Ry)))) =
        fun p : ℝ × ℝ => ENNReal.ofReal C *
          (ENNReal.ofReal (Real.exp (-α * (p.1 - Rx))) *
           ENNReal.ofReal (Real.exp (-β * (p.2 - Ry)))) := by
      ext p
      rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le), ENNReal.ofReal_mul hC, mul_assoc]
    rw [hsplit, lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact lintegral_prod_mul
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (-α * (x - Rx))))
      (g := fun y : ℝ => ENNReal.ofReal (Real.exp (-β * (y - Ry))))
      (by fun_prop) (by fun_prop)
  calc (∫⁻ p in Set.Ici Rx ×ˢ Set.Ici Ry, ENNReal.ofReal (pi_tilde p))
      ≤ ENNReal.ofReal C *
          ((∫⁻ x in Set.Ici Rx, ENNReal.ofReal (Real.exp (-α * (x - Rx)))) *
           (∫⁻ y in Set.Ici Ry, ENNReal.ofReal (Real.exp (-β * (y - Ry))))) :=
        hmono.trans hprod.le
    _ = ENNReal.ofReal C * (ENNReal.ofReal (1 / α) * ENNReal.ofReal (1 / β)) := by
        rw [lintegral_exp_neg_mul_Ici hα, lintegral_exp_neg_mul_Ici hβ]
    _ = ENNReal.ofReal (C / (α * β)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
        congr 1
        ring

end Phase3GpCert
end CascadeVNext
