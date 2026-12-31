import NumenomicsPlan.Core
import NumenomicsPlan.InferencePlan
import NumenomicsPlan.RewriteWitness
import NumenomicsPlan.ContractCore
import NumenomicsPlan.DiffRef
import NumenomicsPlan.Audit

/-!
# NumenomicsPlan

Production zero-runtime-cost `InferencePlan` (`inference-plan/v3`), rewrite/lowering trace
checker (`inference-rewrite-trace/v3`), Tier-2 arena/freeze contract checker
(`contract-program/v3`), Layer 2 executable differential reference checker (`DiffRef`),
and `plan_validator` offline CI executable.
-/
