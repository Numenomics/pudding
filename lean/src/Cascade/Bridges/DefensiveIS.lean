import Cascade.Transforms.Transform
import Cascade.Transforms.Normalization
import Cascade.Bridges.Chi2
import Cascade.Bridges.Unbiased

/-!
# Track 1 — Route A (`Tier0DefensiveIS`) and the phase split

Assembles the frozen `Cascade.Spec` statements for the 5-component defensive
mixture `q_0`: normalisation, unbiasedness of the raw evidence `Ẑ` (conditional on
the frozen plan and, by the tower property, unconditionally), the exact `0.50`
Gaussian ESS floor, and `χ²` finiteness for elliptical and product tails.
-/

namespace Cascade.DefensiveIS

open Cascade

theorem components_normalized : Spec.components_normalized := Normalization.components_normalized
theorem q0_density : Spec.q0_density := Normalization.q0_density

theorem zhat_unbiased_conditional : Spec.zhat_unbiased_conditional :=
  Unbiased.zhat_unbiased_conditional_of q0_density
theorem zhat_unbiased_tower : Spec.zhat_unbiased_tower :=
  Unbiased.zhat_unbiased_tower_of q0_density Transform.evidence_invariant

theorem ess_floor_gaussian : Spec.ess_floor_gaussian := Chi2.ess_floor_gaussian
theorem chi2_finite_elliptical : Spec.chi2_finite_elliptical := Chi2.chi2_finite_elliptical
theorem chi2_finite_product : Spec.chi2_finite_product := Chi2.chi2_finite_product
theorem chi2_finite_product_std : Spec.chi2_finite_product_std := Chi2.chi2_finite_product_std

end Cascade.DefensiveIS
