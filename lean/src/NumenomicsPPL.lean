import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.IR
import NumenomicsPPL.LogQuad
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.LogQuadNonCentered
import NumenomicsPPL.LogQuadMultiObsMasked
import NumenomicsPPL.NonCenter
import NumenomicsPPL.HmmMarginal
import NumenomicsPPL.FpRewrite
import NumenomicsPPL.BijectorStability
import NumenomicsPPL.PassCerts
import NumenomicsPPL.ResidualComposition
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.DenseGp
import NumenomicsPPL.DependentBijector
import NumenomicsPPL.SoaReversibility
import NumenomicsPPL.OrderedSoftplus
import NumenomicsPPL.NumericalKernels
import NumenomicsPPL.WienerSurvival
import NumenomicsPPL.AlgRewrite
import NumenomicsPPL.HoistedGramHsgp
import NumenomicsPPL.WoodburyMatVecDot
import NumenomicsPPL.TridiagonalSsm
import NumenomicsPPL.HmmTimeVarying
import NumenomicsPPL.LoweringAlgebraV09
import NumenomicsPPL.V010MixtureImhSuwaTodo
import NumenomicsPPL.V010MamsGuard
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.Audit

/-!
# NumenomicsPPL

Denotational semantics and sound rewrites for Numenomics PPL, including Gaussian and
discrete marginalization, non-centering, and grouped sufficient statistics.
-/
