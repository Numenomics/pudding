import Cascade.Specs.Milestone2Spec
import Cascade.Transforms.Normalization
import Cascade.Transforms.Pullback

/-!
# Slice 4: Delayed-Acceptance Harmonic-Oscillator pCN & Speculative Parallel DA

Proves all 6 frozen target statements in Section 4 of `Cascade.Milestone2Spec`:
1. `ho_rotation_volume_preserving`
2. `ho_rotation_energy_and_reversible`
3. `da_fixed_angle_invariant`
4. `da_random_angle_invariant`
5. `speculative_da_bit_identical`
6. `speculative_da_error_equiv`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.DelayedAcceptance

open Cascade

/-! ## Section 4.1 & 4.2: Harmonic-Oscillator Rotation `hoRot` -/

/-- Linear part of `hoRot center t`:
`(z, p) ↦ (cos t • z + sin t • p, -sin t • z + cos t • p)`. -/
def hoRotLin (d : ℕ) (t : ℝ) : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) :=
  ((Real.cos t • ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) +
      (Real.sin t • ContinuousLinearMap.snd ℝ (Vec d) (Vec d))).prod
    (((-Real.sin t) • ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) +
      (Real.cos t • ContinuousLinearMap.snd ℝ (Vec d) (Vec d)))

/-- Constant offset of `hoRot center t`. -/
def hoRotConst {d : ℕ} (center : Vec d) (t : ℝ) : Vec d × Vec d :=
  (fun j => center j - center j * Real.cos t, fun j => center j * Real.sin t)

private theorem hoRot_eq_affine {d : ℕ} (center : Vec d) (t : ℝ) :
    hoRot center t = fun zp => hoRotConst center t + hoRotLin d t zp := by
  funext ⟨z, p⟩
  ext j <;> simp [hoRot, hoRotConst, hoRotLin] <;> ring

private theorem hoRot_comp_neg {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    hoRot center (-t) (hoRot center t zp) = zp := by
  rcases zp with ⟨z, p⟩
  ext j
  · simp only [hoRot, Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination (z j - center j) * hsc
  · simp only [hoRot, Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination p j * hsc

private theorem hoRot_bijective {d : ℕ} (center : Vec d) (t : ℝ) :
    Function.Bijective (hoRot center t) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hoRot center (-t), hoRot_comp_neg center t, ?_⟩
  intro zp
  simpa only [neg_neg] using hoRot_comp_neg center (-t) zp

private theorem hoRot_contDiff {d : ℕ} (center : Vec d) (t : ℝ) :
    ContDiff ℝ ⊤ (hoRot center t) := by
  rw [hoRot_eq_affine]
  exact contDiff_const.add (hoRotLin d t).contDiff

private theorem hoRot_hasFDerivAt {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    HasFDerivAt (hoRot center t) (hoRotLin d t) zp := by
  rw [hoRot_eq_affine]
  exact (hoRotLin d t).hasFDerivAt.const_add (hoRotConst center t)

/-- Linear equivalence `(Fin 2 × Fin d → ℝ) ≃ₗ[ℝ] (Vec d × Vec d)` grouping each coordinate's
`(z_j, p_j)` pair as a `2 × 2` block. -/
private def pairEquiv (d : ℕ) : (Fin 2 × Fin d → ℝ) ≃ₗ[ℝ] (Vec d × Vec d) where
  toFun v := (fun j => v (0, j), fun j => v (1, j))
  invFun zp := fun ij => if ij.1 = 0 then zp.1 ij.2 else zp.2 ij.2
  map_add' _ _ := by ext j <;> rfl
  map_smul' _ _ := by ext j <;> rfl
  left_inv v := by
    ext ⟨i, j⟩
    fin_cases i <;> simp
  right_inv zp := by
    rcases zp with ⟨z, p⟩
    ext j <;> simp

private theorem hoRotLin_det (d : ℕ) (t : ℝ) : (hoRotLin d t).det = 1 := by
  let b := (Pi.basisFun ℝ (Fin 2 × Fin d)).map (pairEquiv d)
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]
  have hmat : LinearMap.toMatrix b b (hoRotLin d t).toLinearMap =
      Matrix.blockDiagonal (fun _ : Fin d => R) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Module.Basis.map_repr,
      Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.trans_apply, ContinuousLinearMap.coe_coe,
      Matrix.blockDiagonal_apply, pairEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_symm_mk]
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [hoRotLin, R, Pi.single_apply, Prod.mk.injEq, eq_comm]
    split_ifs <;> ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp only [R, Matrix.det_fin_two_of]
  have hsc := Real.sin_sq_add_cos_sq t
  linarith

theorem ho_rotation_volume_preserving : Cascade.Milestone2Spec.ho_rotation_volume_preserving := by
  intro d center t
  refine ⟨hoRot_bijective center t, hoRot_contDiff center t, fun zp => ?_⟩
  rw [(hoRot_hasFDerivAt center t zp).fderiv, hoRotLin_det, abs_one]

private theorem momFlip_hoRot_momFlip {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    momFlip (hoRot center t (momFlip zp)) = hoRot center (-t) zp := by
  rcases zp with ⟨z, p⟩
  ext j
  · simp [momFlip, hoRot, Real.cos_neg, Real.sin_neg]
  · simp [momFlip, hoRot, Real.cos_neg, Real.sin_neg]; ring

theorem ho_rotation_energy_and_reversible :
    Cascade.Milestone2Spec.ho_rotation_energy_and_reversible := by
  intro d center t zp
  refine ⟨?_, ?_⟩
  · rcases zp with ⟨z, p⟩
    simp only [sqn, hoRot, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination ((z j - center j) ^ 2 + p j ^ 2) * hsc
  · rw [momFlip_hoRot_momFlip, hoRot_comp_neg]

/-! ## Section 4.3 & 4.4: Delayed-Acceptance Fixed-Angle & Random-Angle Invariance -/

/-- Continuous linear map for `momFlip (z, p) = (z, -p)`. -/
private def momFlipCLM (d : ℕ) : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) :=
  (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod
    (-ContinuousLinearMap.snd ℝ (Vec d) (Vec d))

private theorem momFlip_eq_clm (d : ℕ) : (momFlip (d := d)) = momFlipCLM d := by
  funext ⟨z, p⟩
  rfl

private theorem momFlipCLM_abs_det (d : ℕ) : |(momFlipCLM d).det| = 1 := by
  have hcomp : (momFlipCLM d).comp (momFlipCLM d) = ContinuousLinearMap.id ℝ (Vec d × Vec d) := by
    apply ContinuousLinearMap.ext
    rintro ⟨z, p⟩
    ext j <;> simp [momFlipCLM]
  have hsq : (momFlipCLM d).det * (momFlipCLM d).det = 1 := by
    rw [← Cascade.Pullback.clm_det_comp, hcomp]
    simp [ContinuousLinearMap.det]
  rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]

/-- The involutive, volume-preserving phase-space map `Ψ(z, p) = momFlip (hoRot center t (z, p))`. -/
private def daInvolution {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    Vec d × Vec d :=
  momFlip (hoRot center t zp)

private theorem daInvolution_involutive {d : ℕ} (center : Vec d) (t : ℝ) :
    Function.Involutive (daInvolution center t) := by
  intro zp
  exact (ho_rotation_energy_and_reversible d center t zp).2

private theorem daInvolution_hasFDerivAt {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    HasFDerivAt (daInvolution center t) ((momFlipCLM d).comp (hoRotLin d t)) zp := by
  have hm : HasFDerivAt (momFlip (d := d)) (momFlipCLM d) (hoRot center t zp) := by
    rw [momFlip_eq_clm]
    exact (momFlipCLM d).hasFDerivAt
  exact hm.comp zp (hoRot_hasFDerivAt center t zp)

private theorem daInvolution_abs_det {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) :
    |(fderiv ℝ (daInvolution center t) zp).det| = 1 := by
  rw [(daInvolution_hasFDerivAt center t zp).fderiv, Cascade.Pullback.clm_det_comp,
    abs_mul, momFlipCLM_abs_det, hoRotLin_det, abs_one, mul_one]

private theorem sqn_neg {d : ℕ} (p : Vec d) : sqn (-p) = sqn p := by
  simp [sqn]

private theorem gaussStd_neg (d : ℕ) (p : Vec d) : gaussStd d (-p) = gaussStd d p := by
  simp [gaussStd, sqn_neg]

/-- Detailed balance algebraic identity for the DA acceptance probability:
`α(z, z') · exp(ℓ(z)) · N(p) = min(exp(ℓ(z)) · N(p), exp(ℓ(z')) · N(p'))`. -/
private theorem daAcceptProb_mul_joint {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (t : ℝ)
    (zp : Vec d × Vec d) :
    daAcceptProb center ℓ zp.1 (daInvolution center t zp).1 *
        (Real.exp (ℓ zp.1) * gaussStd d zp.2) =
      min (Real.exp (ℓ zp.1) * gaussStd d zp.2)
        (Real.exp (ℓ (daInvolution center t zp).1) *
          gaussStd d (daInvolution center t zp).2) := by
  have henergy := (ho_rotation_energy_and_reversible d center t zp).1
  have hpos : 0 < Real.exp (ℓ zp.1) * gaussStd d zp.2 :=
    mul_pos (Real.exp_pos _) (Cascade.Normalization.gaussStd_pos d zp.2)
  have hz' : (daInvolution center t zp).1 = (hoRot center t zp).1 := rfl
  have hp' : gaussStd d (daInvolution center t zp).2 = gaussStd d (hoRot center t zp).2 := by
    exact gaussStd_neg d (hoRot center t zp).2
  rw [daAcceptProb, min_mul_of_nonneg _ _ hpos.le, one_mul, hp', hz']
  congr 1
  simp only [gaussStd, daLogQTilde]
  have hsq : sqn ((hoRot center t zp).1 - center) - sqn (zp.1 - center) =
      sqn zp.2 - sqn (hoRot center t zp).2 := by
    linarith
  calc
    Real.exp ((ℓ (hoRot center t zp).1 - ℓ zp.1) -
        (-0.5 * sqn ((hoRot center t zp).1 - center) - -0.5 * sqn (zp.1 - center))) *
        (Real.exp (ℓ zp.1) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * sqn zp.2)))
      = (2 * π) ^ (-(d : ℝ) / 2) *
          (Real.exp ((ℓ (hoRot center t zp).1 - ℓ zp.1) -
              (-0.5 * sqn ((hoRot center t zp).1 - center) - -0.5 * sqn (zp.1 - center))) *
            Real.exp (ℓ zp.1) * Real.exp (-0.5 * sqn zp.2)) := by ring
    _ = (2 * π) ^ (-(d : ℝ) / 2) *
          Real.exp (((ℓ (hoRot center t zp).1 - ℓ zp.1) -
              (-0.5 * sqn ((hoRot center t zp).1 - center) - -0.5 * sqn (zp.1 - center))) +
            ℓ zp.1 + -0.5 * sqn zp.2) := by
          rw [← Real.exp_add, ← Real.exp_add]
    _ = (2 * π) ^ (-(d : ℝ) / 2) *
          Real.exp (ℓ (hoRot center t zp).1 + -0.5 * sqn (hoRot center t zp).2) := by
          congr 2; linarith
    _ = Real.exp (ℓ (hoRot center t zp).1) *
          ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * sqn (hoRot center t zp).2)) := by
          rw [Real.exp_add]; ring

private theorem daAcceptProb_nonneg {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (z z' : Vec d) :
    0 ≤ daAcceptProb center ℓ z z' :=
  le_min zero_le_one (Real.exp_pos _).le

private theorem daAcceptProb_le_one {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (z z' : Vec d) :
    daAcceptProb center ℓ z z' ≤ 1 :=
  min_le_left _ _

private theorem continuous_hoRot_uncurry {d : ℕ} (center : Vec d) :
    Continuous fun p : (Vec d × ℝ) × Vec d => hoRot center p.1.2 (p.1.1, p.2) := by
  unfold hoRot
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j => ?_
    fun_prop
  · refine continuous_pi fun j => ?_
    fun_prop

private theorem measurable_daAcceptProb_uncurry {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ)
    (hℓ : Measurable ℓ) :
    Measurable fun p : (Vec d × ℝ) × Vec d =>
      daAcceptProb center ℓ p.1.1 (hoRot center p.1.2 (p.1.1, p.2)).1 := by
  unfold daAcceptProb daLogQTilde
  have hrot : Measurable fun p : (Vec d × ℝ) × Vec d => (hoRot center p.1.2 (p.1.1, p.2)).1 :=
    continuous_fst.measurable.comp (continuous_hoRot_uncurry center).measurable
  have hz : Measurable fun p : (Vec d × ℝ) × Vec d => p.1.1 :=
    continuous_fst.measurable.comp continuous_fst.measurable
  have hsqn := (Cascade.Normalization.continuous_sqn d).measurable
  refine Measurable.min measurable_const ?_
  exact Real.measurable_exp.comp
    (((hℓ.comp hrot).sub (hℓ.comp hz)).sub
      ((measurable_const.mul (hsqn.comp (hrot.sub measurable_const))).sub
        (measurable_const.mul (hsqn.comp (hz.sub measurable_const)))))

private theorem measurable_daFixedAngleExpect_joint {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ)
    (hℓ : Measurable ℓ) (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    Measurable (Function.uncurry fun (z : Vec d) (t : ℝ) => daFixedAngleExpect center ℓ t f z) := by
  have hrot1 : Measurable fun p : (Vec d × ℝ) × Vec d => (hoRot center p.1.2 (p.1.1, p.2)).1 :=
    continuous_fst.measurable.comp (continuous_hoRot_uncurry center).measurable
  have hz : Measurable fun p : (Vec d × ℝ) × Vec d => p.1.1 :=
    continuous_fst.measurable.comp continuous_fst.measurable
  have hα : Measurable fun p : (Vec d × ℝ) × Vec d =>
      ENNReal.ofReal (daAcceptProb center ℓ p.1.1 (hoRot center p.1.2 (p.1.1, p.2)).1) :=
    ENNReal.measurable_ofReal.comp (measurable_daAcceptProb_uncurry center ℓ hℓ)
  have hρp : Measurable fun p : (Vec d × ℝ) × Vec d => ENNReal.ofReal (gaussStd d p.2) :=
    (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal.comp measurable_snd
  have hbody : Measurable (Function.uncurry fun (zt : Vec d × ℝ) (p : Vec d) =>
      ENNReal.ofReal (daAcceptProb center ℓ zt.1 (hoRot center zt.2 (zt.1, p)).1) *
          f (hoRot center zt.2 (zt.1, p)).1 +
        (1 - ENNReal.ofReal (daAcceptProb center ℓ zt.1 (hoRot center zt.2 (zt.1, p)).1)) *
          f zt.1) :=
    (hα.mul (hf.comp hrot1)).add ((measurable_const.sub hα).mul (hf.comp hz))
  have hint : Measurable fun p : (Vec d × ℝ) × Vec d =>
      ENNReal.ofReal (gaussStd d p.2) *
        (ENNReal.ofReal (daAcceptProb center ℓ p.1.1 (hoRot center p.1.2 (p.1.1, p.2)).1) *
            f (hoRot center p.1.2 (p.1.1, p.2)).1 +
          (1 - ENNReal.ofReal (daAcceptProb center ℓ p.1.1 (hoRot center p.1.2 (p.1.1, p.2)).1)) *
            f p.1.1) :=
    hρp.mul hbody
  have hEq : (Function.uncurry fun (z : Vec d) (t : ℝ) => daFixedAngleExpect center ℓ t f z) =
      fun zt => ∫⁻ p, ENNReal.ofReal (gaussStd d p) *
        (ENNReal.ofReal (daAcceptProb center ℓ zt.1 (hoRot center zt.2 (zt.1, p)).1) *
            f (hoRot center zt.2 (zt.1, p)).1 +
          (1 - ENNReal.ofReal (daAcceptProb center ℓ zt.1 (hoRot center zt.2 (zt.1, p)).1)) *
            f zt.1) := by
    funext ⟨z, t⟩
    unfold daFixedAngleExpect stdGaussMeasure
    exact lintegral_withDensity_eq_lintegral_mul volume
      (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
      (hbody.of_uncurry_left)
  rw [hEq]
  exact hint.lintegral_prod_right'

theorem da_fixed_angle_invariant : Cascade.Milestone2Spec.da_fixed_angle_invariant := by
  intro d center ℓ hℓ t f hf
  set ρz : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (ℓ z)) with hρz_def
  set ρp : Vec d → ℝ≥0∞ := fun p => ENNReal.ofReal (gaussStd d p) with hρp_def
  set Ψ : Vec d × Vec d → Vec d × Vec d := daInvolution center t with hΨ_def
  set α : Vec d × Vec d → ℝ≥0∞ :=
    fun zp => ENNReal.ofReal (daAcceptProb center ℓ zp.1 (Ψ zp).1) with hα_def
  have hρz_m : Measurable ρz := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hℓ)
  have hρp_m : Measurable ρp :=
    (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  have hΨ_cont : Continuous Ψ :=
    (momFlip_eq_clm d ▸ (momFlipCLM d).continuous).comp (hoRot_contDiff center t).continuous
  have hΨ_m : Measurable Ψ := hΨ_cont.measurable
  have hα_m : Measurable α := by
    unfold α daAcceptProb daLogQTilde
    have hrot : Measurable fun zp : Vec d × Vec d => (Ψ zp).1 :=
      measurable_fst.comp hΨ_m
    have hsqn := (Cascade.Normalization.continuous_sqn d).measurable
    refine ENNReal.measurable_ofReal.comp (Measurable.min measurable_const ?_)
    exact Real.measurable_exp.comp
      (((hℓ.comp hrot).sub (hℓ.comp measurable_fst)).sub
        ((measurable_const.mul (hsqn.comp (hrot.sub measurable_const))).sub
          (measurable_const.mul (hsqn.comp (measurable_fst.sub measurable_const)))))
  have hExp_m : Measurable (daFixedAngleExpect center ℓ t f) :=
    (measurable_daFixedAngleExpect_joint center ℓ hℓ f hf).of_uncurry_right
  -- Step 1: Unfold `targetMeasure` and `stdGaussMeasure` into a product integral on `Vec d × Vec d`.
  rw [targetMeasure, lintegral_withDensity_eq_lintegral_mul volume hρz_m hExp_m,
    lintegral_withDensity_eq_lintegral_mul volume hρz_m hf]
  simp only [Pi.mul_apply]
  have h_inner : ∀ z : Vec d,
      ρz z * daFixedAngleExpect center ℓ t f z =
        ∫⁻ p, ρz z * (ρp p * (α (z, p) * f (Ψ (z, p)).1 + (1 - α (z, p)) * f z)) := by
    intro z
    have hslice : Measurable fun p : Vec d => (z, p) := measurable_const.prodMk measurable_id
    have h_integrand_m : Measurable fun p : Vec d =>
        α (z, p) * f (Ψ (z, p)).1 + (1 - α (z, p)) * f z :=
      ((hα_m.comp hslice).mul (hf.comp (measurable_fst.comp (hΨ_m.comp hslice)))).add
        ((measurable_const.sub (hα_m.comp hslice)).mul measurable_const)
    change ρz z *
      ∫⁻ p, α (z, p) * f (Ψ (z, p)).1 + (1 - α (z, p)) * f z ∂(volume.withDensity ρp) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume hρp_m h_integrand_m,
      ← lintegral_const_mul _ (hρp_m.mul h_integrand_m)]
    simp only [Pi.mul_apply]
  simp_rw [h_inner]
  have hprod_m : Measurable fun zp : Vec d × Vec d =>
      ρz zp.1 * (ρp zp.2 * (α zp * f (Ψ zp).1 + (1 - α zp) * f zp.1)) :=
    (hρz_m.comp measurable_fst).mul ((hρp_m.comp measurable_snd).mul
      ((hα_m.mul (hf.comp (measurable_fst.comp hΨ_m))).add
        ((measurable_const.sub hα_m).mul (hf.comp measurable_fst))))
  rw [← lintegral_prod _ hprod_m.aemeasurable]
  -- Step 2: Split into accepted and rejected terms.
  have hacc_m : Measurable fun zp : Vec d × Vec d =>
      (ρz zp.1 * ρp zp.2) * α zp * f (Ψ zp).1 :=
    (((hρz_m.comp measurable_fst).mul (hρp_m.comp measurable_snd)).mul hα_m).mul
      (hf.comp (measurable_fst.comp hΨ_m))
  have hsplit : (fun zp : Vec d × Vec d =>
      ρz zp.1 * (ρp zp.2 * (α zp * f (Ψ zp).1 + (1 - α zp) * f zp.1))) =
      fun zp => (ρz zp.1 * ρp zp.2) * α zp * f (Ψ zp).1 +
        (ρz zp.1 * ρp zp.2) * (1 - α zp) * f zp.1 := by
    funext zp; ring
  rw [hsplit, lintegral_add_left hacc_m]
  -- Step 3: Change variables on the accepted integral using the volume-preserving involution `Ψ`.
  set g : Vec d × Vec d → ℝ≥0∞ :=
    fun zp => ENNReal.ofReal (min (Real.exp (ℓ zp.1) * gaussStd d zp.2)
      (Real.exp (ℓ (Ψ zp).1) * gaussStd d (Ψ zp).2)) * f zp.1 with hg_def
  have h_prod_α : ∀ zp : Vec d × Vec d,
      (ρz zp.1 * ρp zp.2) * α zp =
        ENNReal.ofReal (min (Real.exp (ℓ zp.1) * gaussStd d zp.2)
          (Real.exp (ℓ (Ψ zp).1) * gaussStd d (Ψ zp).2)) := by
    intro zp
    rw [hρz_def, hρp_def, hα_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Cascade.Normalization.gaussStd_pos d _)).le,
      mul_comm (Real.exp (ℓ zp.1) * gaussStd d zp.2), daAcceptProb_mul_joint center ℓ t zp]
  have h_acc_eq_comp : ∀ zp : Vec d × Vec d,
      (ρz zp.1 * ρp zp.2) * α zp * f (Ψ zp).1 = g (Ψ zp) := by
    intro zp
    have hmin : min (Real.exp (ℓ zp.1) * gaussStd d zp.2)
          (Real.exp (ℓ (Ψ zp).1) * gaussStd d (Ψ zp).2) =
        min (Real.exp (ℓ (Ψ zp).1) * gaussStd d (Ψ zp).2)
          (Real.exp (ℓ (Ψ (Ψ zp)).1) * gaussStd d (Ψ (Ψ zp)).2) := by
      rw [hΨ_def, daInvolution_involutive center t zp, min_comm]
    rw [h_prod_α zp, hmin]
  have h_change : ∫⁻ zp : Vec d × Vec d, (ρz zp.1 * ρp zp.2) * α zp * f (Ψ zp).1 ∂(volume.prod volume) =
      ∫⁻ zp : Vec d × Vec d, (ρz zp.1 * ρp zp.2) * α zp * f zp.1 ∂(volume.prod volume) := by
    have hbij : Function.Bijective Ψ := (daInvolution_involutive center t).bijective
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
    have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) MeasurableSet.univ
      (fun zp _ => (daInvolution_hasFDerivAt center t zp).hasFDerivWithinAt) hbij.1.injOn g
    rw [Set.image_univ_of_surjective hbij.2, Measure.restrict_univ] at key
    have hd : |((momFlipCLM d).comp (hoRotLin d t)).det| = 1 := by
      rw [← (daInvolution_hasFDerivAt center t 0).fderiv]
      exact daInvolution_abs_det center t 0
    simp only [hd, ENNReal.ofReal_one, one_mul] at key
    calc
      ∫⁻ zp : Vec d × Vec d, (ρz zp.1 * ρp zp.2) * α zp * f (Ψ zp).1 ∂(volume.prod volume)
        = ∫⁻ zp : Vec d × Vec d, g (Ψ zp) ∂(volume.prod volume) := by simp_rw [h_acc_eq_comp]
      _ = ∫⁻ zp : Vec d × Vec d, g zp ∂(volume.prod volume) := key.symm
      _ = ∫⁻ zp : Vec d × Vec d, (ρz zp.1 * ρp zp.2) * α zp * f zp.1 ∂(volume.prod volume) := by
            simp_rw [hg_def, ← h_prod_α]
  rw [h_change]
  -- Step 4: Recombine accepted and rejected terms via `α + (1 - α) = 1`, then integrate out `p`.
  have hacc_self_m : Measurable fun zp : Vec d × Vec d =>
      (ρz zp.1 * ρp zp.2) * α zp * f zp.1 :=
    (((hρz_m.comp measurable_fst).mul (hρp_m.comp measurable_snd)).mul hα_m).mul
      (hf.comp measurable_fst)
  rw [← lintegral_add_left hacc_self_m]
  have hcombine : (fun zp : Vec d × Vec d =>
      (ρz zp.1 * ρp zp.2) * α zp * f zp.1 + (ρz zp.1 * ρp zp.2) * (1 - α zp) * f zp.1) =
      fun zp => (ρz zp.1 * f zp.1) * ρp zp.2 := by
    funext zp
    have hα_le : α zp ≤ 1 := by
      rw [hα_def, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (daAcceptProb_le_one center ℓ zp.1 (Ψ zp).1)
    calc
      (ρz zp.1 * ρp zp.2) * α zp * f zp.1 + (ρz zp.1 * ρp zp.2) * (1 - α zp) * f zp.1
        = (ρz zp.1 * f zp.1) * ρp zp.2 * (α zp + (1 - α zp)) := by ring
      _ = (ρz zp.1 * f zp.1) * ρp zp.2 * 1 := by rw [add_tsub_cancel_of_le hα_le]
      _ = (ρz zp.1 * f zp.1) * ρp zp.2 := mul_one _
  have hcomb_m : Measurable fun zp : Vec d × Vec d => (ρz zp.1 * f zp.1) * ρp zp.2 :=
    ((hρz_m.comp measurable_fst).mul (hf.comp measurable_fst)).mul (hρp_m.comp measurable_snd)
  rw [hcombine, lintegral_prod _ hcomb_m.aemeasurable]
  simp_rw [lintegral_const_mul _ hρp_m, hρp_def, Cascade.Normalization.lintegral_gaussStd d,
    mul_one]

theorem da_random_angle_invariant : Cascade.Milestone2Spec.da_random_angle_invariant := by
  intro d center ℓ hℓ μ_t hprob f hf
  set ρz : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (ℓ z)) with hρz_def
  have hρz_m : Measurable ρz := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hℓ)
  have hjoint_m : Measurable (Function.uncurry fun (z : Vec d) (t : ℝ) =>
      daFixedAngleExpect center ℓ t f z) :=
    measurable_daFixedAngleExpect_joint center ℓ hℓ f hf
  have hrand_m : Measurable (daRandomAngleExpect center ℓ μ_t f) :=
    hjoint_m.lintegral_prod_right'
  rw [targetMeasure, lintegral_withDensity_eq_lintegral_mul volume hρz_m hrand_m]
  simp only [Pi.mul_apply]
  have hpull : ∀ z : Vec d,
      ρz z * daRandomAngleExpect center ℓ μ_t f z =
        ∫⁻ t, ρz z * daFixedAngleExpect center ℓ t f z ∂μ_t := by
    intro z
    unfold daRandomAngleExpect
    rw [← lintegral_const_mul _ hjoint_m.of_uncurry_left]
  simp_rw [hpull]
  rw [lintegral_lintegral_swap ((hρz_m.comp measurable_fst).mul hjoint_m).aemeasurable]
  have hfixed : ∀ t : ℝ,
      ∫⁻ z, ρz z * daFixedAngleExpect center ℓ t f z = ∫⁻ z, f z ∂(targetMeasure ℓ) := by
    intro t
    have ht_m : Measurable (daFixedAngleExpect center ℓ t f) := hjoint_m.of_uncurry_right
    have h1 := lintegral_withDensity_eq_lintegral_mul volume hρz_m ht_m
    simp only [Pi.mul_apply] at h1
    rw [← h1]
    exact da_fixed_angle_invariant d center ℓ hℓ t f hf
  simp_rw [hfixed, lintegral_const, measure_univ, mul_one]
  rfl

/-! ## Section 4.5 & 4.6: Speculative Parallel-in-Time DA Equivalence -/

private theorem daCommitBatch_pos' {α : Type*} (cur : α) (hd : α × Bool)
    (tl : List (α × Bool)) : 0 < (daCommitBatch cur (hd :: tl)).2.2 := by
  simp only [daCommitBatch]
  split <;> exact Nat.succ_pos _

private theorem daCommitBatch_le' {α : Type*} (cur : α) (l : List (α × Bool)) :
    (daCommitBatch cur l).2.2 ≤ l.length := by
  induction l with
  | nil => simp [daCommitBatch]
  | cons hd tl ih =>
    simp only [daCommitBatch]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

private theorem daCommitBatch_spec {α : Type*} (stepFn : ℕ → α → α × Bool) :
    ∀ (k step n : ℕ) (cur : α), k ≤ n →
      let batch := (List.range k).map fun off => stepFn (step + off) cur
      let c := daCommitBatch cur batch
      daSeqRun stepFn step n cur =
        (c.1 ++ (daSeqRun stepFn (step + c.2.2) (n - c.2.2) c.2.1).1,
         (daSeqRun stepFn (step + c.2.2) (n - c.2.2) c.2.1).2) := by
  intro k
  induction k with
  | zero =>
    intro step n cur _
    simp [daCommitBatch]
  | succ k ih =>
    intro step n cur hkn
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hkn
      have hbatch :
          (List.range (k + 1)).map (fun off => stepFn (step + off) cur) =
            stepFn step cur ::
              (List.range k).map (fun off => stepFn ((step + 1) + off) cur) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 1
        refine List.map_congr_left fun off _ => ?_
        simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]
      dsimp only
      rw [hbatch]
      cases hres : stepFn step cur with
      | mk cand acc =>
        cases acc with
        | true =>
          simp [daSeqRun, daCommitBatch, hres]
        | false =>
          have hih := ih (step + 1) m cur hkm
          dsimp only at hih
          simp only [daSeqRun, daCommitBatch, hres, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          set sub := daCommitBatch cur
            ((List.range k).map fun off => stepFn ((step + 1) + off) cur)
          have hstep : step + (sub.2.2 + 1) = (step + 1) + sub.2.2 := by omega
          have hrem : m + 1 - (sub.2.2 + 1) = m - sub.2.2 := by omega
          rw [hih, hstep, hrem]

theorem speculative_da_bit_identical : Cascade.Milestone2Spec.speculative_da_bit_identical := by
  intro α stepFn b hb step n cur
  induction n using Nat.strong_induction_on generalizing step cur with
  | ind n ih =>
    cases n with
    | zero =>
      simp [daSpecRun, daSeqRun]
    | succ rem =>
      simp only [daSpecRun]
      set batchLen := min b (rem + 1)
      set batch := (List.range batchLen).map fun off => stepFn (step + off) cur
      set committed := daCommitBatch cur batch
      set consumed := committed.2.2
      have hpos : 0 < consumed := by
        have hbl : 0 < batchLen := Nat.lt_min.2 ⟨hb, Nat.succ_pos rem⟩
        cases hbl_eq : batchLen with
        | zero => omega
        | succ k =>
          simpa only [consumed, committed, batch, hbl_eq, List.range_succ_eq_map, List.map_cons,
            List.map_map]
            using daCommitBatch_pos' cur (stepFn (step + 0) cur)
              ((List.range k).map ((fun off => stepFn (step + off) cur) ∘ Nat.succ))
      have hlt : rem + 1 - consumed < rem + 1 := Nat.sub_lt (Nat.succ_pos rem) hpos
      have hspec := daCommitBatch_spec stepFn batchLen step (rem + 1) cur (Nat.min_le_right b _)
      dsimp only at hspec
      rw [ih (rem + 1 - consumed) hlt (step + consumed) committed.2.1]
      exact hspec.symm

private theorem daCommitBatchErr_pos' {α ε : Type*} (cur : α)
    (hd : Except ε (α × Bool)) (tl : List (Except ε (α × Bool)))
    (out : List α × α × ℕ) (h : daCommitBatchErr cur (hd :: tl) = .ok out) :
    0 < out.2.2 := by
  cases hd with
  | error e => simp [daCommitBatchErr, bind, Except.bind] at h
  | ok p =>
    simp only [daCommitBatchErr, bind, Except.bind] at h
    by_cases ha : p.2 = true
    · simp only [ha, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact Nat.zero_lt_one
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : daCommitBatchErr cur tl with
      | error e => simp [hsub] at h
      | ok sub =>
        simp only [hsub, pure, Except.pure, Except.ok.injEq] at h
        subst h; exact Nat.succ_pos _

private theorem daCommitBatchErr_spec {α ε : Type*} (stepFn : ℕ → α → Except ε (α × Bool)) :
    ∀ (k step n : ℕ) (cur : α), k ≤ n →
      let batch := (List.range k).map fun off => stepFn (step + off) cur
      daSeqRunErr stepFn step n cur =
        match daCommitBatchErr cur batch with
        | .error e => .error e
        | .ok c =>
          match daSeqRunErr stepFn (step + c.2.2) (n - c.2.2) c.2.1 with
          | .error e => .error e
          | .ok tail => .ok (c.1 ++ tail.1, tail.2) := by
  intro k
  induction k with
  | zero =>
    intro step n cur _
    simp only [List.range_zero, List.map_nil, daCommitBatchErr, Nat.add_zero, Nat.sub_zero,
      List.nil_append]
    cases daSeqRunErr stepFn step n cur <;> rfl
  | succ k ih =>
    intro step n cur hkn
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hkn
      have hbatch :
          (List.range (k + 1)).map (fun off => stepFn (step + off) cur) =
            stepFn step cur ::
              (List.range k).map (fun off => stepFn ((step + 1) + off) cur) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 1
        refine List.map_congr_left fun off _ => ?_
        simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]
      dsimp only
      rw [hbatch]
      cases hres : stepFn step cur with
      | error e =>
        simp [daSeqRunErr, daCommitBatchErr, hres, bind, Except.bind]
      | ok p =>
        rcases p with ⟨cand, acc⟩
        cases acc with
        | true =>
          simp only [daSeqRunErr, daCommitBatchErr, hres, ↓reduceIte, bind, Except.bind,
            pure, Except.pure, Nat.add_sub_cancel, List.singleton_append]
          cases daSeqRunErr stepFn (step + 1) m cand <;> rfl
        | false =>
          have hih := ih (step + 1) m cur hkm
          dsimp only at hih
          simp only [daSeqRunErr, daCommitBatchErr, hres, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, pure, Except.pure]
          rw [hih]
          cases hsub : daCommitBatchErr cur
              ((List.range k).map fun off => stepFn ((step + 1) + off) cur) with
          | error e => rfl
          | ok sub =>
            have hstep : step + (sub.2.2 + 1) = (step + 1) + sub.2.2 := by omega
            have hrem : m + 1 - (sub.2.2 + 1) = m - sub.2.2 := by omega
            simp only [hstep, hrem]
            cases daSeqRunErr stepFn ((step + 1) + sub.2.2) (m - sub.2.2) sub.2.1 with
            | error e => rfl
            | ok tail => simp

theorem speculative_da_error_equiv : Cascade.Milestone2Spec.speculative_da_error_equiv := by
  intro α ε stepFn b hb step n cur
  induction n using Nat.strong_induction_on generalizing step cur with
  | ind n ih =>
    cases n with
    | zero =>
      simp [daSpecRunErr, daSeqRunErr]
    | succ rem =>
      simp only [daSpecRunErr]
      have hspec := daCommitBatchErr_spec stepFn (min b (rem + 1)) step (rem + 1) cur
        (Nat.min_le_right b _)
      dsimp only at hspec
      rw [hspec]
      split
      · rename_i e hcom
        simp only [hcom]
      · rename_i committed hcom
        simp only [hcom]
        have hpos : 0 < committed.2.2 := by
          have hbl : 0 < min b (rem + 1) := Nat.lt_min.2 ⟨hb, Nat.succ_pos rem⟩
          cases hbl_eq : min b (rem + 1) with
          | zero => omega
          | succ k =>
            have hcom' : daCommitBatchErr cur
                (stepFn (step + 0) cur ::
                  (List.range k).map ((fun off => stepFn (step + off) cur) ∘ Nat.succ)) =
                  .ok committed := by
              simpa only [hbl_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
                using hcom
            exact daCommitBatchErr_pos' cur _ _ committed hcom'
        have hlt : rem + 1 - committed.2.2 < rem + 1 := Nat.sub_lt (Nat.succ_pos rem) hpos
        rw [ih (rem + 1 - committed.2.2) hlt (step + committed.2.2) committed.2.1]
        rfl

end Cascade.DelayedAcceptance
