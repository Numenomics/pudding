import NumenomicsPlan.Core
import NumenomicsPlan.InferencePlan
import NumenomicsPlan.RewriteWitness
import NumenomicsPlan.ContractCore
import NumenomicsPlan.DiffRef
import NumenomicsPlan.SbiDiffRef
import NumenomicsPlan.SbiEncoderRef
import NumenomicsPlan.SbiMafRqsRef
import NumenomicsPlan.SbiAdvancedRef
import NumenomicsPlan.SbiGpuArtifactRef
import NumenomicsPlan.SbiSymmetryChartRef
import NumenomicsPlan.SbiDagFlowRef
import NumenomicsPlan.SbiHighDRef
import NumenomicsPlan.SbiSpinorNonFmRef
import NumenomicsPlan.SbiMaskCondRef
import NumenomicsPlan.SbiEscalationRef
import NumenomicsPlan.SbiConformalMobiusRef
import NumenomicsPlan.SbiUltraHighDRef
import NumenomicsPlan.Audit

/-!
# NumenomicsPlan

Production zero-runtime-cost `InferencePlan` (`inference-plan/v3`), rewrite/lowering trace
checker (`inference-rewrite-trace/v3`), Tier-2 arena/freeze contract checker
(`contract-program/v3`), Layer 2 executable differential reference checkers (`DiffRef` and
the zero-Mathlib `Sbi*Ref` SBI/amortized inference contracts), and `plan_validator` offline CI
executable.
-/
