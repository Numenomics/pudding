import Cascade.Transform
import Cascade.DefensiveIS
import Cascade.Rng
import Cascade.Sanity

/-!
# Axiom audit

Imports every theorem module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No
`sorryAx`, no custom axiom, and no `Lean.ofReduceBool` (native code) may appear.
Each audited theorem has exactly the type of its frozen `Cascade.Spec` statement.
-/

#print axioms Cascade.Transform.logAddExp_eq
#print axioms Cascade.Transform.sigmoid_eq
#print axioms Cascade.Transform.logSigma_closed_form
#print axioms Cascade.Transform.logSigma_hasDerivAt
#print axioms Cascade.Transform.tnc_left_inverse
#print axioms Cascade.Transform.tnc_right_inverse
#print axioms Cascade.Transform.tnc_contDiff
#print axioms Cascade.Transform.tnc_jacobian_triangular
#print axioms Cascade.Transform.tnc_det
#print axioms Cascade.Transform.tnc_logDet
#print axioms Cascade.Transform.tnc_vjp
#print axioms Cascade.Transform.dense_whitening
#print axioms Cascade.Transform.dplr_forward_eq
#print axioms Cascade.Transform.dplr_inverseRust_eq
#print axioms Cascade.Transform.dplr_det_lemma
#print axioms Cascade.Transform.dplr_woodbury
#print axioms Cascade.Transform.dplr_orthonormal
#print axioms Cascade.Transform.dplr_rust_inverse_needs_orthonormal
#print axioms Cascade.Transform.tqtm_origin
#print axioms Cascade.Transform.tqtm_inverse
#print axioms Cascade.Transform.tqtm_volume_preserving
#print axioms Cascade.Transform.tqtm_square_form
#print axioms Cascade.Transform.frozen_diffeo
#print axioms Cascade.Transform.pullback_generic
#print axioms Cascade.Transform.pullback_measure
#print axioms Cascade.Transform.evidence_invariant
#print axioms Cascade.DefensiveIS.components_normalized
#print axioms Cascade.DefensiveIS.q0_density
#print axioms Cascade.DefensiveIS.zhat_unbiased_conditional
#print axioms Cascade.DefensiveIS.zhat_unbiased_tower
#print axioms Cascade.DefensiveIS.ess_floor_gaussian
#print axioms Cascade.DefensiveIS.chi2_finite_elliptical
#print axioms Cascade.DefensiveIS.chi2_finite_product
#print axioms Cascade.DefensiveIS.chi2_finite_product_std
#print axioms Cascade.RngProofs.philox_round_bijective
#print axioms Cascade.RngProofs.philox_block_bijective
#print axioms Cascade.RngProofs.stage_tags_distinct
#print axioms Cascade.RngProofs.stage_chain_id_injective
#print axioms Cascade.RngProofs.stage_separation
#print axioms Cascade.RngProofs.stage_chain_id_boundary
#print axioms Cascade.RngProofs.counter_collision_free
#print axioms Cascade.RngProofs.substream_word_stream
#print axioms Cascade.RngProofs.substream_period

-- Anti-vacuity witnesses (Cascade/Sanity.lean)
#print axioms Cascade.Sanity.funnel_valid
#print axioms Cascade.Sanity.funnel_nontrivial
#print axioms Cascade.Sanity.shear_valid
#print axioms Cascade.Sanity.frozen_valid
#print axioms Cascade.Sanity.dplr_pos
#print axioms Cascade.Sanity.charts_valid
