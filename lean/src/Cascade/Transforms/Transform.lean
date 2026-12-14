import Cascade.Transforms.FunnelBasic
import Cascade.Transforms.FunnelDeriv
import Cascade.Transforms.Affine
import Cascade.Transforms.Shear
import Cascade.Transforms.Pullback

/-!
# Track 1 — bijective pullback `T = T_nc ∘ T_aff ∘ T_qtm`

Assembles the frozen `Cascade.Spec` statements for the transform stack from the
component modules. Every theorem has exactly the type of its `Spec` counterpart.
-/

namespace Cascade.Transform

open Cascade

/-! ### Scalars -/

theorem logAddExp_eq : Spec.logAddExp_eq := FunnelBasic.logAddExp_eq
theorem sigmoid_eq : Spec.sigmoid_eq := FunnelBasic.sigmoid_eq
theorem logSigma_closed_form : Spec.logSigma_closed_form := FunnelBasic.logSigma_closed_form
theorem logSigma_hasDerivAt : Spec.logSigma_hasDerivAt := FunnelBasic.logSigma_hasDerivAt

/-! ### `T_nc` -/

theorem tnc_left_inverse : Spec.tnc_left_inverse := FunnelBasic.tnc_left_inverse
theorem tnc_right_inverse : Spec.tnc_right_inverse := FunnelBasic.tnc_right_inverse
theorem tnc_contDiff : Spec.tnc_contDiff := FunnelBasic.tnc_contDiff
theorem tnc_jacobian_triangular : Spec.tnc_jacobian_triangular :=
  FunnelDeriv.tnc_jacobian_triangular_of logSigma_hasDerivAt
theorem tnc_det : Spec.tnc_det := FunnelDeriv.tnc_det_of logSigma_hasDerivAt
theorem tnc_logDet : Spec.tnc_logDet := FunnelDeriv.tnc_logDet_of logSigma_hasDerivAt
theorem tnc_vjp : Spec.tnc_vjp := FunnelDeriv.tnc_vjp_of logSigma_hasDerivAt

/-! ### `T_aff` -/

theorem dense_whitening : Spec.dense_whitening := Affine.dense_whitening
theorem dplr_forward_eq : Spec.dplr_forward_eq := Affine.dplr_forward_eq
theorem dplr_inverseRust_eq : Spec.dplr_inverseRust_eq := Affine.dplr_inverseRust_eq
theorem dplr_det_lemma : Spec.dplr_det_lemma := Affine.dplr_det_lemma
theorem dplr_woodbury : Spec.dplr_woodbury := Affine.dplr_woodbury
theorem dplr_orthonormal : Spec.dplr_orthonormal := Affine.dplr_orthonormal
theorem dplr_rust_inverse_needs_orthonormal : Spec.dplr_rust_inverse_needs_orthonormal :=
  Affine.dplr_rust_inverse_needs_orthonormal

/-! ### `T_qtm` -/

theorem tqtm_origin : Spec.tqtm_origin := Shear.tqtm_origin
theorem tqtm_inverse : Spec.tqtm_inverse := Shear.tqtm_inverse
theorem tqtm_volume_preserving : Spec.tqtm_volume_preserving := Shear.tqtm_volume_preserving
theorem tqtm_square_form : Spec.tqtm_square_form := Shear.tqtm_square_form

/-! ### Composite and pullback measure -/

theorem frozen_diffeo : Spec.frozen_diffeo :=
  Pullback.frozen_diffeo_of tnc_left_inverse tnc_right_inverse tnc_contDiff tnc_det tnc_logDet
    tqtm_inverse tqtm_volume_preserving
theorem pullback_generic : Spec.pullback_generic := Pullback.pullback_generic
theorem pullback_measure : Spec.pullback_measure :=
  Pullback.pullback_measure_of frozen_diffeo tnc_contDiff tnc_det tqtm_volume_preserving
theorem evidence_invariant : Spec.evidence_invariant :=
  Pullback.evidence_invariant_of frozen_diffeo tnc_contDiff tnc_det tqtm_volume_preserving

end Cascade.Transform
