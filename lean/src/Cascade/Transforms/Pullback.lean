import Cascade.Specs.PilotSpec

/-!
# Pullback measure theorem for the frozen composite `T = T_nc ∘ T_aff ∘ T_qtm`

* `pullback_generic`: change of variables for a differentiable bijection of `ℝ^d`.
* `frozen_diffeo_of`: the composite is a `C²` bijection whose Rust `log_det` is
  `log |det DT|`, given the component facts about `T_nc` and `T_qtm`.
* `pullback_measure_of`, `evidence_invariant_of`: the pulled-back measure pushes forward to
  the target, so the evidence is invariant.
-/

noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace Cascade.Pullback

/-! ### Generic change of variables -/

theorem pullback_generic : Cascade.Spec.pullback_generic := by
  intro d T T' hT hbij f _
  have hTm : Measurable T :=
    (continuous_iff_continuousAt.2 fun z => (hT z).continuousAt).measurable
  ext A hA
  rw [Measure.map_apply hTm hA, withDensity_apply _ (hTm hA), withDensity_apply _ hA]
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTm hA)
    (fun z _ => (hT z).hasFDerivWithinAt) hbij.1.injOn f
  rw [Set.image_preimage_eq A hbij.2] at key
  rw [key]
  simp_rw [mul_comm]

/-! ### The affine stage -/

variable {d : ℕ}

/-- `T_aff` as a constant plus a continuous linear map. -/
theorem affApply_eq_clm (shift : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) :
    affApply shift S = fun w => shift + (Matrix.toLin' S).toContinuousLinearMap w := by
  funext w
  simp [affApply, Matrix.toLin'_apply]

theorem affApply_hasFDerivAt (shift : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) :
    HasFDerivAt (affApply shift S) (Matrix.toLin' S).toContinuousLinearMap w := by
  rw [affApply_eq_clm]
  exact ((Matrix.toLin' S).toContinuousLinearMap.hasFDerivAt).const_add shift

theorem affApply_contDiff (shift : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (affApply shift S) := by
  rw [affApply_eq_clm]
  exact contDiff_const.add (Matrix.toLin' S).toContinuousLinearMap.contDiff

theorem affApply_bijective (shift : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.det ≠ 0) :
    Function.Bijective (affApply shift S) := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => S⁻¹ *ᵥ (u - shift), fun w => ?_, fun u => ?_⟩
  · simp [affApply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
  · simp [affApply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]

theorem det_toContinuousLinearMap_toLin' (S : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.toLin' S).toContinuousLinearMap.det = S.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_toLin']

theorem clm_det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_comp]

/-! ### Derivative of the composite -/

theorem frozen_hasFDerivAt (h3 : Cascade.Spec.tnc_contDiff)
    (h7 : Cascade.Spec.tqtm_volume_preserving) (T : FrozenTransform d) (hT : T.Valid)
    (z : Vec d) :
    HasFDerivAt T.apply
      ((fderiv ℝ T.funnel.apply (affApply T.shift T.S (T.shear.apply z))).comp
        ((Matrix.toLin' T.S).toContinuousLinearMap.comp (fderiv ℝ T.shear.apply z))) z := by
  have hnc := ((h3 d T.funnel hT.funnel).1.differentiable (by norm_num))
    (affApply T.shift T.S (T.shear.apply z)) |>.hasFDerivAt
  have hsh := ((h7 d T.shear hT.shear).1.differentiable (by norm_num)) z |>.hasFDerivAt
  exact hnc.comp z ((affApply_hasFDerivAt T.shift T.S _).comp z hsh)

/-- `det DT(z) = det DT_nc(T_aff(T_qtm z)) · det S` (the shear contributes `1`). -/
theorem frozen_det (h3 : Cascade.Spec.tnc_contDiff)
    (h7 : Cascade.Spec.tqtm_volume_preserving) (T : FrozenTransform d) (hT : T.Valid)
    (z : Vec d) :
    (fderiv ℝ T.apply z).det =
      (fderiv ℝ T.funnel.apply (affApply T.shift T.S (T.shear.apply z))).det * T.S.det := by
  rw [(frozen_hasFDerivAt h3 h7 T hT z).fderiv, clm_det_comp, clm_det_comp,
    det_toContinuousLinearMap_toLin', (h7 d T.shear hT.shear).2.2 z, mul_one]

theorem frozen_det_ne_zero (h3 : Cascade.Spec.tnc_contDiff) (h4 : Cascade.Spec.tnc_det)
    (h7 : Cascade.Spec.tqtm_volume_preserving) (T : FrozenTransform d) (hT : T.Valid)
    (z : Vec d) : (fderiv ℝ T.apply z).det ≠ 0 := by
  rw [frozen_det h3 h7 T hT z]
  exact mul_ne_zero (h4 d T.funnel hT.funnel _).2.ne' hT.S_det_ne

theorem frozen_diffeo_of (h1 : Cascade.Spec.tnc_left_inverse)
    (h2 : Cascade.Spec.tnc_right_inverse) (h3 : Cascade.Spec.tnc_contDiff)
    (h4 : Cascade.Spec.tnc_det) (h5 : Cascade.Spec.tnc_logDet)
    (h6 : Cascade.Spec.tqtm_inverse) (h7 : Cascade.Spec.tqtm_volume_preserving) :
    Cascade.Spec.frozen_diffeo := by
  intro d T hT
  have hnc : Function.Bijective T.funnel.apply :=
    Function.bijective_iff_has_inverse.2
      ⟨T.funnel.inverse, h1 d T.funnel hT.funnel, h2 d T.funnel hT.funnel⟩
  have hsh : Function.Bijective T.shear.apply :=
    Function.bijective_iff_has_inverse.2
      ⟨T.shear.inverse, (h6 d T.shear hT.shear).1, (h6 d T.shear hT.shear).2⟩
  refine ⟨hnc.comp ((affApply_bijective T.shift T.S hT.S_det_ne).comp hsh), ?_, fun z => ?_⟩
  · exact (h3 d T.funnel hT.funnel).1.comp
      ((affApply_contDiff T.shift T.S).comp (h7 d T.shear hT.shear).1)
  · rw [frozen_det h3 h7 T hT z, FrozenTransform.logDetRust, h5 d T.funnel hT.funnel, abs_mul,
      Real.log_mul (abs_pos.2 (h4 d T.funnel hT.funnel _).2.ne').ne'
        (abs_pos.2 hT.S_det_ne).ne']

/-! ### Pullback measure and evidence invariance -/

/-- On a valid frozen `T`, the pulled-back density is `exp(ℓ(T z)) · |det DT(z)|`. -/
theorem pulledDensity_eq (h : Cascade.Spec.frozen_diffeo) (h3 : Cascade.Spec.tnc_contDiff)
    (h4 : Cascade.Spec.tnc_det) (h7 : Cascade.Spec.tqtm_volume_preserving)
    (T : FrozenTransform d) (hT : T.Valid) (ℓ : Vec d → ℝ) :
    pulledDensity ℓ T = fun z =>
      ENNReal.ofReal (Real.exp (ℓ (T.apply z))) * ENNReal.ofReal |(fderiv ℝ T.apply z).det| := by
  funext z
  rw [pulledDensity, (h d T hT).2.2 z, Real.exp_add,
    Real.exp_log (abs_pos.2 (frozen_det_ne_zero h3 h4 h7 T hT z)),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem pullback_measure_of (h : Cascade.Spec.frozen_diffeo) (h3 : Cascade.Spec.tnc_contDiff)
    (h4 : Cascade.Spec.tnc_det) (h7 : Cascade.Spec.tqtm_volume_preserving) :
    Cascade.Spec.pullback_measure := by
  intro d T hT ℓ hℓ
  obtain ⟨hbij, hcd, -⟩ := h d T hT
  have hdiff := hcd.differentiable (by norm_num)
  have hf : Measurable fun θ => ENNReal.ofReal (Real.exp (ℓ θ)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hℓ)
  have hmain : Measure.map T.apply (pulledMeasure ℓ T) = targetMeasure ℓ := by
    rw [pulledMeasure, pulledDensity_eq h h3 h4 h7 T hT, targetMeasure]
    exact pullback_generic d T.apply (fderiv ℝ T.apply) (fun z => (hdiff z).hasFDerivAt) hbij
      (fun θ => ENNReal.ofReal (Real.exp (ℓ θ))) hf
  refine ⟨hmain, fun Z _ => ?_⟩
  rw [Measure.map_smul (R := ℝ≥0∞) Z⁻¹ hcd.continuous.measurable.aemeasurable, hmain]

theorem evidence_invariant_of (h : Cascade.Spec.frozen_diffeo) (h3 : Cascade.Spec.tnc_contDiff)
    (h4 : Cascade.Spec.tnc_det) (h7 : Cascade.Spec.tqtm_volume_preserving) :
    Cascade.Spec.evidence_invariant := by
  intro d T hT ℓ hℓ
  have hm := congrArg (fun μ : Measure (Vec d) => μ Set.univ)
    (pullback_measure_of h h3 h4 h7 d T hT ℓ hℓ).1
  simpa only [Measure.map_apply (h d T hT).2.1.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, pulledMeasure, targetMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using hm

end Cascade.Pullback
