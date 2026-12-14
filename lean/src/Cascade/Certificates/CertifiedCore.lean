import Cascade.Certificates.CertTv
import Cascade.Certificates.CertAllocation

/-!
# `CertifiedCore` (`numenomics-cert-pdmp/src/{enclosure,cert_core}.rs`)

The certified core of Cascade vNext, assembled from its two proof modules:

* `CascadeVNext.CertTv`: the cell-mass enclosure, Astra's all-events `T1` total-variation
  certificate `TV ≤ U / (M + U)` (test functions, events, the per-cell form
  `run_certified_core` reports, non-expansion under exact conditional restoration);
* `CascadeVNext.CertAllocation`: Fable's Theorem A (Neyman allocation with cell-local
  method selection), Theorem B (stratified Popoviciu/Hoeffding bounds) and the
  `2p : d_c` enclosure-to-sampling work ratio of `assess_cost_admission`.

Every theorem below has exactly the type of its frozen `CascadeVNext.Spec` statement.
-/

namespace CascadeVNext.CertifiedCore

open CascadeVNext

/-! ## Enclosure and total-variation certificate -/

theorem cell_mass_enclosure : Spec.cell_mass_enclosure := CertTv.cell_mass_enclosure
theorem tv_test_functions : Spec.tv_test_functions := CertTv.tv_test_functions
theorem tv_all_events : Spec.tv_all_events := CertTv.tv_all_events
theorem tv_cells : Spec.tv_cells := CertTv.tv_cells
theorem tv_restoration : Spec.tv_restoration := CertTv.tv_restoration
theorem tv_bound_range : Spec.tv_bound_range := CertTv.tv_bound_range

/-! ## Allocation theorems and the work-ratio law -/

theorem theoremA_lower : Spec.theoremA_lower := CertAllocation.theoremA_lower
theorem theoremA_attained : Spec.theoremA_attained := CertAllocation.theoremA_attained
theorem theoremA_cell_local_lower : Spec.theoremA_cell_local_lower :=
  CertAllocation.theoremA_cell_local_lower
theorem theoremA_cell_local_attained : Spec.theoremA_cell_local_attained :=
  CertAllocation.theoremA_cell_local_attained
theorem theoremB_popoviciu : Spec.theoremB_popoviciu := CertAllocation.theoremB_popoviciu
theorem theoremB_unbiased : Spec.theoremB_unbiased := CertAllocation.theoremB_unbiased
theorem theoremB_stratified : Spec.theoremB_stratified := CertAllocation.theoremB_stratified
theorem theoremB_proportional : Spec.theoremB_proportional := CertAllocation.theoremB_proportional
theorem theoremB_hoeffding : Spec.theoremB_hoeffding := CertAllocation.theoremB_hoeffding
theorem work_ratio_h : Spec.work_ratio_h := CertAllocation.work_ratio_h
theorem work_ratio_clamp : Spec.work_ratio_clamp := CertAllocation.work_ratio_clamp
theorem work_ratio_N : Spec.work_ratio_N := CertAllocation.work_ratio_N

end CascadeVNext.CertifiedCore
