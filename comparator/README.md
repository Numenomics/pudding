# Comparator checks for Cascade, NumenomicsPPL, Sbi, and the referee

The 58 JSON files list 1,789 proved theorem names (104 original Cascade and
Referee v2 theorems, 196 Cascade v0.6/v0.6.3 theorems, 27 Cascade v0.7.0
theorems, 42 on basin evidence, 24 on coordinate symmetries, 2 on windows
that the draws chose, 23 on children with a scale each, 12 on
straight-line programs in batches, 14 on hidden Markov chains, 120 on
skipping randomized WALNUTS and variable-depth stopped doubling trees, 46 on
general-metric SPD and palindromic `OmelyanMn2` skipping WALNUTS, 990 across
`NumenomicsPPL` modules — `LogQuad` (25), `DenseGp` (8), `AlgRewrite` (39),
`HmmMarginal` (16), `HoistedGramHsgp` (24), `WoodburyMatVecDot` (17),
`TridiagonalSsm` (33), `HmmTimeVarying` (10), `LoweringAlgebraV09` (43),
`V010MixtureImhSuwaTodo` (22), `V010MamsGuard` (26), `V010EllipticalAsis`
(34), `BijectorsV010` (83), `TruncCensSoundness` (39), `DistributionsV010`
(45), `V010StructuralPasses` (55), `KroneckerGpV010` (32),
`V010OmelyanSymplectic` (32), `V011TargetEssStopping` (57),
`V011CirculantSkewT` (56), `V011ConformalMobius` (78), `V011NeuralMcmc` (79),
`V011IftOtsu` (70), and `V011PfnV2SchurMesa` (67) — plus 189
across all standalone `Sbi` modules —
`Calibration` (17), `Pfn.Core` (15), `Pfn.V2` (11), `Pfn.ArSufficientStats` (12),
`Pfn.FastRuntimeIdentities` (6), `Prism.SupportBijection` (25),
`Prism.ChartMixtureFlow` (46), `Prism.StructuredSummary` (16),
`Prism.StackingAndPriorShift` (17), and `Prism.ExactRuntimeIdentities` (24)). Across the full `lean/src/` audit manifest, these 1,789 pinned theorems sit inside **5,322 audited `lean/src/` declarations** (`Cascade` 3,058, `Foundations` 690, `Sbi` 131 + 61, `NumenomicsPPL` 1,382; **3,533** outside comparator coverage); alongside `lean/src/`, [`../lean/plan/NumenomicsPlan/Audit.lean`](../lean/plan/NumenomicsPlan/Audit.lean) audits **324 declarations** (`37` `--require-decl`, `122` `plan_validator` fixture checks in `.github/workflows/verify-ppl.yml`, and 6-kernel replay in `.github/workflows/paranoid.yml`), for **5,646** combined audited declarations. Every
spec pairs a separate statement-only challenge
module (`ComparatorChallenges.<Name>` under
[`../lean/challenges/ComparatorChallenges/`](../lean/challenges/ComparatorChallenges/))
with its proved `solution_module` under `lean/src/`:

1. **Direct `lake comparator`** (`lake comparator --config=../comparator/<Name>.json`
   from `lean/`) builds and compares `solution_module` against the distinct
   statement-only `ComparatorChallenges.<Name>` module (matching `openai/math`'s
   separate-challenge layout). Keeping challenge files in `lean/challenges/`
   (outside `lean/src/`) preserves zero `sorry` / zero forbidden tokens across
   all of `lean/src/` and keeps `lake build Cascade Foundations Sbi` untouched.
2. **Pinned base-ref verification ([`verify.py`](verify.py))** compares the
   working tree's `solution_module` against an immutable export built from a
   clean temporary git worktree at the base revision pinned in
   [`baseline.json`](baseline.json) (or the pull request's base SHA in CI), so a
   single PR cannot silently co-modify `ComparatorChallenges/` and `lean/src/`
   together.

In Lean `v4.37.0`:

- **8 of 58** challenge files (`DiscoveryScreen`, `IntraLogSumExpAndTreeV06`,
  `RefereeRisk`, `SbiPrismChartMixtureFlow`, `SbiPrismExactRuntimeIdentities`,
  `SbiPrismStackingAndPriorShift`, `SbiPrismStructuredSummary`,
  `SbiPrismSupportBijection`) use `module` + `public import` +
  `@[expose] public section`.
- **5 of 58** (`MultiChartTailBridge`, `MultiDriverCgtt`, `SbiCalibration`,
  `SplitHarmonicWindow`, `WalnutsNutsBridge`) use legacy `import` because
  `Cascade.Specs.*` are not yet Lean `module` files (`cannot import non-module
  ... from module`).
- **45 of 58** (`AdaptiveWalnutsV06`, `AntitheticDefensiveV06`, `BasinEvidence`,
  `CascadeV070`, `ChildFunnels`, `CoordinateSymmetry`,
  `FactorizedLiftAndFrozenIsV06`, `HiddenMarkov`, `MultiParentFunnelAndBasinV06`,
  `PplAlgRewrite`, `PplBijectorsV010`, `PplDenseGp`, `PplDistributionsV010`,
  `PplHmmMarginal`, `PplHmmTimeVarying`, `PplHoistedGramHsgp`,
  `PplKroneckerGpV010`, `PplLogQuad`, `PplLoweringAlgebraV09`,
  `PplTridiagonalSsm`, `PplTruncCensSoundness`, `PplV010EllipticalAsis`,
  `PplV010MamsGuard`, `PplV010MixtureImhSuwaTodo`, `PplV010OmelyanSymplectic`,
  `PplV010StructuralPasses`, `PplV011CirculantSkewT`, `PplV011ConformalMobius`,
  `PplV011IftOtsu`, `PplV011NeuralMcmc`, `PplV011PfnV2SchurMesa`, `PplV011TargetEssStopping`,
  `PplWoodburyMatVecDot`, `PrincipledFixesV063`,
  `SbiPfnArSufficientStats`, `SbiPfnCore`, `SbiPfnFastRuntimeIdentities`,
  `SbiPfnV2`, `SchurCollapseV06`, `SelectedWindow`, `SharpTruncatedTvV06`,
  `SkippingWalnuts`, `SkippingWalnutsGeneralMetric`, `StraightLine`,
  `StructuralPassAndContractV06`) use
  legacy `import`, either because Lean `v4.37.0` computes a different
  `ReducibilityHints.regular` height under `module` vs non-`module` (e.g.,
  `peel`: `22` vs `23`, `signVec`: `5` vs `23`, which `Lake/Check/Compare.lean`'s
  strict `ConstantInfo` equality rejects even when `type` and `value` are
  bit-for-bit identical) or because they import non-`module` `Cascade.*`,
  `NumenomicsPPL.*`, `Sbi.*`, or Mathlib modules.
- **Direct `lake comparator` note for `MultiDriverCgtt.json`, `PplDenseGp.json`,
  `PplHmmMarginal.json`, `PplHoistedGramHsgp.json`, `PplTridiagonalSsm.json`,
  and `PplWoodburyMatVecDot.json`**: `52/58` specs pass direct comparison against
  `ComparatorChallenges.*`. These six specs pass pinned base-ref verification
  (`verify.py`), while direct comparison against `ComparatorChallenges.*` fails
  solely because a `def`'s `Prop` field or theorem statement calls a `private lemma`
  (which Lean mangles with the module name): `vecDotCLM` → `vecDot_add_right` in
  `MultiDriverCgtt.lean`, `reconstruct` → `conditional_meas` in
  `NumenomicsPPL/DenseGp.lean`, `discretePosteriorKernel` →
  `measurable_discretePosteriorProb` in `NumenomicsPPL/HmmMarginal.lean`,
  `posDefGaussKernel` / `hsgp_*_collapse_sound` → `measurable_hsgp*` in
  `NumenomicsPPL/HoistedGramHsgp.lean`, `ssm_*_collapse_sound` →
  `measurable_ssm*` in `NumenomicsPPL/TridiagonalSsm.lean`, and
  `woodburyMatheronKernel` → `measurable_woodbury*` in
  `NumenomicsPPL/WoodburyMatVecDot.lean`.
  Making those helper lemmas public or inlining their proofs in a reviewed
  commit that bumps `baseline.json` resolves direct comparison cleanly.

The three [open challenges](#open-statements_only-community-challenges) are
proposals without compiled statements, shipped JSON files or accepted proofs.

## Pinned base-ref verification

The pinned [Lean toolchain](../lean/lean-toolchain) includes `lake comparator`
and its matching exporter. On Linux, install [Bubblewrap](https://github.com/containers/bubblewrap)
and put `bwrap` on `PATH` or set `COMPARATOR_BWRAP` to its path. Run the checks
as an unprivileged user from `pudding/` with the committed [manifest](../lean/lake-manifest.json):

```bash
# Fast offline check of baseline pins, spec policies, challenge files, and Audit.lean coverage
python3 -B comparator/verify.py --check-manifest-only

# Direct lake comparator against local ComparatorChallenges.* modules (also works per spec from lean/)
python3 -B comparator/verify.py --check-local-challenges

# Full sandboxed comparison against the pinned base commit in baseline.json
python3 -B comparator/verify.py

# Compare against an explicit trusted base revision (used by CI on pull requests)
python3 -B comparator/verify.py --base-ref origin/main

# Run a single spec
python3 -B comparator/verify.py --spec DiscoveryScreen

# Independent multi-kernel replay (--paranoid: leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron)
python3 -B comparator/verify.py --paranoid --spec DiscoveryScreen

# Independently replay all audited declarations in Foundations, Sbi, NumenomicsPPL, Cascade, and NumenomicsPlan
python3 -B comparator/verify.py --replay-audits --paranoid

# Run the negative-control mutation test suite (add --with-lean for live lake comparator mutants)
python3 -B comparator/test_gates.py
```

When `--base-ref` is passed, `verify.py` loads `comparator/baseline.json` from
`--base-ref` (not the working tree) and resolves every spec whose challenge file
exists at `--base-ref` from that base commit SHA — `"challenge_ref": "local"` is
permitted only for brand-new specs that do not yet exist at `--base-ref`. On PRs,
CI executes `verify.py` and [`scan_tokens.py`](scan_tokens.py) from the base
revision outside the PR checkout; see [`../TRUSTED.md`](../TRUSTED.md) for the
explicit TCB.

To pre-export challenges from a trusted tree for repeated or air-gapped checks:

```bash
# Export once from the pinned base revision into a trusted directory
python3 -B comparator/verify.py --export-challenges-to /path/to/trusted-exports

# Reuse the pre-built exports in later runs
python3 -B comparator/verify.py --challenge-export-dir /path/to/trusted-exports
```

A manual `lake comparator --challenge-from-export=<ref.ndjson>` call in Lean
`v4.37.0` requires the challenge export to include all 26 kernel primitive
constants (`Nat.add` ... `outParam`) and the `Quot` builtins in addition to
`theorem_names` and `permitted_axioms`; `verify.py` passes the exact list from
`Lake/CLI/Check.lean`.

## Replay every audited proof

From `pudding/lean/` in a trusted checkout, use Bash to export the declarations
listed in the six CI audits along with their dependencies. The exporter loads
local build artifacts. `lake check --from-export` checks the resulting proof
terms and axioms. It skips the build and makes no comparison to a reference.

```bash
(
  set -eu
  lake build Cascade Foundations Sbi NumenomicsPPL NumenomicsPlan
  audits=(src/Cascade/Audit.lean src/Foundations/Audit.lean src/Sbi/Prism/Audit.lean src/Sbi/PfnAudit.lean src/NumenomicsPPL/Audit.lean plan/NumenomicsPlan/Audit.lean)
  names=$(awk '$1 == "#print" && $2 == "axioms" {print $3}' "${audits[@]}")
  test -n "$names"
  mapfile -t targets <<< "$names"
  proofs=$(mktemp)
  trap 'rm -f -- "$proofs"' EXIT
  printf 'Exporting %d audited declarations\n' "${#targets[@]}"
  lake env leanexport Cascade Foundations Sbi NumenomicsPPL NumenomicsPlan -- Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" > "$proofs"
  lake check --from-export="$proofs"
)
```

## Independent review of a replacement proof

1. Build and export the original challenge from the trusted tree before compiling
   any submitted code (`python3 -B comparator/verify.py --export-challenges-to <dir>`).
   Record the revision and the reference export.
2. Stage the replacement in an isolated solution tree. Compare the source with the
   reference. Only proof bodies may change. The specs set `definition_names: []`
   and allow no definition holes.
3. Compare the sandboxed solution export against the independently prepared reference
   using `verify.py --challenge-export-dir <dir>` (which invokes `lake comparator`
   inside `bwrap` with `enable_nanoda: false`). Check the fully qualified names,
   types, universe and safety levels, and Lean kernel replay.
4. Run `lake env lean src/Cascade/Audit.lean` and check that dependencies stay within
   `propext`, `Quot.sound` and `Classical.choice`. The `apin` `lean_verified` badge
   requires both the independent sandboxed comparison and the axiom audit.

## Shipped specifications

Each spec sets `"challenge_module": "ComparatorChallenges.<Name>"` (distinct
from `"solution_module"`) and is pinned in [`baseline.json`](baseline.json).

| Spec | `solution_module` | Theorems | Role |
| --- | --- | ---: | --- |
| [`MultiDriverCgtt.json`](MultiDriverCgtt.json) | `Cascade.Transforms.MultiDriverCgtt` ([source](../lean/src/Cascade/Transforms/MultiDriverCgtt.lean)) | 24 | Multi-driver CGTT bijectivity, `logaddexp` precision interpolation, nested pullback factorization, Hessian commutator transverse cancellation/kernel, Gaussian-fiber score second differences |
| [`DiscoveryScreen.json`](DiscoveryScreen.json) | `Cascade.Transforms.DiscoveryScreen` ([source](../lean/src/Cascade/Transforms/DiscoveryScreen.lean)) | 8 | Individual and stacked commutator rank bounds, Gram matrix accumulation, an exact example separating the tests, and early stopping |
| [`SplitHarmonicWindow.json`](SplitHarmonicWindow.json) | `Cascade.Kernels.SplitHarmonicWindow` ([source](../lean/src/Cascade/Kernels/SplitHarmonicWindow.lean)) | 29 | Exact 1D/`d`-D harmonic energy conservation, unit Jacobian, split-harmonic reversibility, antithetic window kernel positivity/stochasticity/detailed balance/variance dominance, fixed-origin counterexample & random-origin restoration |
| [`MultiChartTailBridge.json`](MultiChartTailBridge.json) | `Cascade.Bridges.MultiChartTailBridge` ([source](../lean/src/Cascade/Bridges/MultiChartTailBridge.lean)) | 24 | Genuine $C^2$ Johnson–Geyer radial tail-lightening map, fixed-`z` mode-jump detailed balance, zero-weight floor counterexample, pushforward Stein unbiasedness & Rademacher Jensen gap |
| [`RefereeRisk.json`](RefereeRisk.json) | `Cascade.Certificates.RefereeRisk` ([source](../lean/src/Cascade/Certificates/RefereeRisk.lean)) | 11 | `apin` Referee v2 split-reference MSE unbiasedness vs single-reference $\operatorname{Var}(A)$ bias, cross-replicate U-statistic squared-bias isolation, shared-reference contamination counterexample |
| [`WalnutsNutsBridge.json`](WalnutsNutsBridge.json) | `Cascade.Kernels.WalnutsNutsBridge` ([source](../lean/src/Cascade/Kernels/WalnutsNutsBridge.lean)) | 8 | WALNUTS partial-involution bijection, partial-orbit stochasticity, partial/combined WALNUTS–NUTS orbit invariance, Rust-order selection, low-rank kinetic evenness, target-marginal invariance |
| [`SchurCollapseV06.json`](SchurCollapseV06.json) | `Cascade.Transforms.SchurCollapseV06` ([source](../lean/src/Cascade/Transforms/SchurCollapseV06.lean)) | 15 | Stabilized Schur quadratic decomposition, Cholesky determinant/log-det, CPR Hessian coloring & HVP recovery, affine peel bijection/scaling |
| [`AntitheticDefensiveV06.json`](AntitheticDefensiveV06.json) | `Cascade.Bridges.AntitheticDefensiveV06` ([source](../lean/src/Cascade/Bridges/AntitheticDefensiveV06.lean)) | 13 | Antithetic unbiasedness/variance dominance/ESS bounds, Schur antithetic conditional & joint unbiasedness, defensive mixture shrinkage, Kish ESS & bridge eligibility gate |
| [`IntraLogSumExpAndTreeV06.json`](IntraLogSumExpAndTreeV06.json) | `Cascade.Transforms.IntraLogSumExpAndTreeV06` ([source](../lean/src/Cascade/Transforms/IntraLogSumExpAndTreeV06.lean)) | 13 | Tempered log-sum-exp bounds, weight order preservation & ratio lifting, signed logistic/cosh identities, evidence & composite TV error bounds |
| [`FactorizedLiftAndFrozenIsV06.json`](FactorizedLiftAndFrozenIsV06.json) | `Cascade.Bridges.FactorizedLiftAndFrozenIsV06` ([source](../lean/src/Cascade/Bridges/FactorizedLiftAndFrozenIsV06.lean)) | 17 | Lift TV/KL invariance, Gaussian diagonal marginalization, frozen-dependent unbiasedness, SNIS MSE/bias bounds, factorized lift product variance & log budget |
| [`SharpTruncatedTvV06.json`](SharpTruncatedTvV06.json) | `Cascade.Certificates.SharpTruncatedTvV06` ([source](../lean/src/Cascade/Certificates/SharpTruncatedTvV06.lean)) | 12 | Sharp truncated TV & log-evidence ratio bounds with 3-point attainment, leave-one-spare marginal TV bound, Rademacher probe miss bounds & tightness |
| [`AdaptiveWalnutsV06.json`](AdaptiveWalnutsV06.json) | `Cascade.Kernels.AdaptiveWalnutsV06` ([source](../lean/src/Cascade/Kernels/AdaptiveWalnutsV06.lean)) | 33 | Fisher geometric-mean diagonal positivity/clamping/log-shrinkage, DPLR metric conditioning & whitening, adaptive WALNUTS continuation ratios |
| [`MultiParentFunnelAndBasinV06.json`](MultiParentFunnelAndBasinV06.json) | `Cascade.Transforms.MultiParentFunnelAndBasinV06` ([source](../lean/src/Cascade/Transforms/MultiParentFunnelAndBasinV06.lean)) | 21 | Multi-parent bounded-log-scale triangular funnel diffeomorphism bijectivity/Jacobian and entropy-adjusted basin escape bounds |
| [`StructuralPassAndContractV06.json`](StructuralPassAndContractV06.json) | `Cascade.Transforms.StructuralPassAndContractV06` ([source](../lean/src/Cascade/Transforms/StructuralPassAndContractV06.lean)) | 34 | Structural hierarchical non-centering & Finnish horseshoe bijection, Pass 0 peel composition, structural-support CPR superset admission & `OutputContract` |
| [`PrincipledFixesV063.json`](PrincipledFixesV063.json) | `Cascade.Transforms.PrincipledFixesV063` ([source](../lean/src/Cascade/Transforms/PrincipledFixesV063.lean)) | 38 | Composed affine peel, additive target splitting, scale-equivariant Fisher shrinkage, funnel log-scale identity, separating-hyperplane scout barrier |
| [`CascadeV070.json`](CascadeV070.json) | `Cascade.Transforms.CascadeV070` ([source](../lean/src/Cascade/Transforms/CascadeV070.lean)) | 27 | Score-subspace intersection & conditional-Gaussian transport, Householder frame & block-norm log-scale, elliptical-mixture score span & constant-Hessian uniqueness, partial non-centering, plate-shared SPD metric, matrix geometric mean Riccati, Woodbury inverse & determinant lemma, v0.6 schedule gates |
| [`BasinEvidence.json`](BasinEvidence.json) | `Cascade.Transforms.BasinEvidence` ([source](../lean/src/Cascade/Transforms/BasinEvidence.lean)) | 42 | Shape bias of the per-coordinate basin score (zero in the plane, unbounded in three dimensions), bridge identity for the log mass, two e-value tests for the total mass and for the mass of one basin at any sample size, no bound from pooled draws of chains that did not mix, probability of a wrong drop, mass and expectation error from dropped basins, overlap at least `exp(-KL)` |
| [`CoordinateSymmetry.json`](CoordinateSymmetry.json) | `Cascade.Transforms.CoordinateSymmetry` ([source](../lean/src/Cascade/Transforms/CoordinateSymmetry.lean)) | 24 | Signed permutations that preserve a density: gradients move with them, the search commutes with them and determines them, false candidates are exposed at almost every point of a line, moving draws by a random symmetry keeps the posterior, and gives it exactly if the draws agree with it on all sets that no symmetry changes, products of symmetries that form a group, count of the symmetries that keep a basin, mass of the copies of a basin and the rule that drops it, spread of chains pooled over copies |
| [`SelectedWindow.json`](SelectedWindow.json) | `Cascade.Transforms.SelectedWindow` ([source](../lean/src/Cascade/Transforms/SelectedWindow.lean)) | 2 | Evidence from a window of draws that the draws themselves chose, levels that fall geometrically with every cut |
| [`ChildFunnels.json`](ChildFunnels.json) | `Cascade.Transforms.ChildFunnels` ([source](../lean/src/Cascade/Transforms/ChildFunnels.lean)) | 23 | Transport for many children with a scale each: bijection and change of variables in any frame for any fitted scales, exactness of finite-difference probes of the precisions and of their derivatives in the drivers, children identified by Hessians at several points, leaks between estimated children, drift of centers, probes deep in one neck at a time and their error, bounds on a floor plus an exponential, pulled-back gradient |
| [`StraightLine.json`](StraightLine.json) | `Cascade.Transforms.StraightLine` ([source](../lean/src/Cascade/Transforms/StraightLine.lean)) | 12 | Straight-line programs run in batches: every schedule in which no operation reads its own or a later batch gives the same values, among them one operation at a time and level by level; the reverse sweep over the batches solves the adjoint equations, does not depend on the schedule and is the derivative; log-Jacobian of a nested non-centering as a weighted sum over the different log-scales |
| [`HiddenMarkov.json`](HiddenMarkov.json) | `Cascade.Transforms.HiddenMarkov` ([source](../lean/src/Cascade/Transforms/HiddenMarkov.lean)) | 14 | Likelihood of a hidden Markov chain: the recursion on logarithms, with weights that may be `-∞`, equals the rescaled recursion on probabilities; the backward sweep gives the posterior of states and transitions, which is the gradient in the log weights; range checks under which no product of a step underflows or overflows |
| [`SkippingWalnuts.json`](SkippingWalnuts.json) | `Cascade.Kernels.SkippingWalnuts` ([source](../lean/src/Cascade/Kernels/SkippingWalnuts.lean)) | 120 | Non-finite trial skipping 1-step PMF, coarse-only log-ratio, and macro-step detailed balance; partial-domain dyadic micro-step trials and measurability; nonnegative-weight doubling and abstract `Stopped` terminal-tree detailed balance and restricted-support invariance; variable-depth stopped doubling tree growth law (`Growth`) with exact depth-telescoping `gen_total`, root invariance, measurability, and `log_path` ratio; concrete `ℝ^n × ℝ^n` total-leapfrog restricted-support phase-space and marginal invariance plus asymmetric-finiteness and early-stopping witnesses |
| [`SkippingWalnutsGeneralMetric.json`](SkippingWalnutsGeneralMetric.json) | `Cascade.Kernels.SkippingWalnutsGeneralMetric` ([source](../lean/src/Cascade/Kernels/SkippingWalnutsGeneralMetric.lean)) | 46 | General SPD inverse-mass drift shears and 5-stage palindromic `OmelyanMn2` micro-stepping reversibility, volume preservation, and midpoint symmetry; general-metric `Law`, U-turn guard, and `log_path` ratio; discharged multivariate correlated Gaussian momentum partition function and `IsProbabilityMeasure` for every `invMass.PosDef`; restricted-support phase-space and correlated-Gaussian marginal invariance plus a non-diagonal `2 × 2` `OmelyanMn2` witness |
| [`PplLogQuad.json`](PplLogQuad.json) | `NumenomicsPPL.LogQuad` ([source](../lean/src/NumenomicsPPL/LogQuad.lean)) | 25 | Sufficient-statistic Gaussian collapse, heteroscedastic centered scatter and West online recurrence equivalence, conditional Gaussian observation/prior anchoring, exact 1D Bochner/Lebesgue `LogQuad` marginalization, and `FiberwiseSoundRewrite` soundness for 1D and `BlockDiag` finite-plate Gaussian elimination |
| [`PplDenseGp.json`](PplDenseGp.json) | `NumenomicsPPL.DenseGp` ([source](../lean/src/NumenomicsPPL/DenseGp.lean)) | 8 | Dense Gaussian process `Model` prior/noise SPD, joint-evidence-conditional factorization, exact log-marginal and tangent derivative, Matheron posterior reconstruction kernel, and `FiberwiseSoundRewrite` soundness (`denseGp_sound`, `denseGp_fiberwise`) |
| [`PplAlgRewrite.json`](PplAlgRewrite.json) | `NumenomicsPPL.AlgRewrite` ([source](../lean/src/NumenomicsPPL/AlgRewrite.lean)) | 39 | Proof-carrying equational rewrite certificates (`AlgStep`, `AlgCert`, `AlgShiftCert`) lifting a.e. log-density rewrites to `SoundRewrite` and `SoundRewritePipeline` evidence preservation; distributive heteroscedastic group-quadratic SICM hoisting; hoisted Gram sufficient statistics and Jacobian-corrected `σ`-cancellation reparameterization; concrete non-vacuity witnesses |
| [`PplHmmMarginal.json`](PplHmmMarginal.json) | `NumenomicsPPL.HmmMarginal` ([source](../lean/src/NumenomicsPPL/HmmMarginal.lean)) | 16 | Exact HMM forward DP equivalence, finite discrete marginalization `FiberwiseSoundRewrite` and posterior reconstruction kernel, sequential FFBS backward-sampling factorization, and single-sweep forward-backward (`α_pred · β`) deletion/LOO-CV marginal identities |
| [`PplHoistedGramHsgp.json`](PplHoistedGramHsgp.json) | `NumenomicsPPL.HoistedGramHsgp` ([source](../lean/src/NumenomicsPPL/HoistedGramHsgp.lean)) | 24 | General `PosDef` `LogQuadMv` marginalization and conditional Gaussian kernel; static hoisted-Gram `O(M²)` HSGP sufficient-statistic collapse, unconditional SPD precision, singularity-free whitened primal equivalence (`β = diag(s) *ᵥ z`), and `FiberwiseSoundRewrite` evidence preservation |
| [`PplWoodburyMatVecDot.json`](PplWoodburyMatVecDot.json) | `NumenomicsPPL.WoodburyMatVecDot` ([source](../lean/src/NumenomicsPPL/WoodburyMatVecDot.lean)) | 17 | Dynamic-scale low-rank Woodbury `MatVecDot` (`P ≫ N`) strict SPD, Sherman–Morrison–Woodbury inverse/determinant/log-det/quadratic-form and mode identities, rectangular Matheron conditional Gaussian simulation law, and `FiberwiseSoundRewrite` equivalence to dense-precision marginal |
| [`PplTridiagonalSsm.json`](PplTridiagonalSsm.json) | `NumenomicsPPL.TridiagonalSsm` ([source](../lean/src/NumenomicsPPL/TridiagonalSsm.lean)) | 33 | Tridiagonal Gaussian SSM precision with arbitrary missing-observation mask, unit-lower-bidiagonal congruence and unconditional SPD, exact `O(T)` lower-bidiagonal Cholesky / Thomas factorization with zero fill-in, `O(T)` Takahashi selected-inverse recursion and `HasDerivAt` log-marginal derivative, and masked `FiberwiseSoundRewrite` |
| [`PplHmmTimeVarying.json`](PplHmmTimeVarying.json) | `NumenomicsPPL.HmmTimeVarying` ([source](../lean/src/NumenomicsPPL/HmmTimeVarying.lean)) | 10 | Time-inhomogeneous discrete HMM forward DP equivalence, reduction to time-homogeneous HMM, `FiberwiseSoundRewrite` marginalization and posterior kernel, and sequential time-inhomogeneous FFBS backward-sampling factorization |
| [`PplLoweringAlgebraV09.json`](PplLoweringAlgebraV09.json) | `NumenomicsPPL.LoweringAlgebraV09` ([source](../lean/src/NumenomicsPPL/LoweringAlgebraV09.lean)) | 43 | Branchless guard hoisting, `Stage::Data` hoisting, and SIMD plate-batch tiling; branchless `softplus`/`logAddExp`, `Log1pSq` VJP/HVP, `Beta` mean–precision `log Γ` cancellation and upward recurrence, and `LogNormal` QR sufficient-statistic reduction; ranged plated `select()` partition, indicator-blend, branch-local `fderiv`, and `Option ℝ` input-masking soundness + counterexample |
| [`PplV010MixtureImhSuwaTodo.json`](PplV010MixtureImhSuwaTodo.json) | `NumenomicsPPL.V010MixtureImhSuwaTodo` ([source](../lean/src/NumenomicsPPL/V010MixtureImhSuwaTodo.lean)) | 22 | Frozen multi-component defensive mixture IMH detailed balance, component-density counterexample, Doeblin minorization, and Dobrushin `(1 - δ)^k` `L1` contraction; exact non-reversible Suwa–Todo cyclic geometric allocation global balance, rejection-free optimality, and 3-state non-reversible witness |
| [`PplV010MamsGuard.json`](PplV010MamsGuard.json) | `NumenomicsPPL.V010MamsGuard` ([source](../lean/src/NumenomicsPPL/V010MamsGuard.lean)) | 26 | Adjusted MAMS isokinetic spherical momentum kick unit-norm preservation, `δ = 0` tangential generator, time-reversibility, `DKD`/`KDK` unit-norm & reversibility and `L`-step `KDK` rollout log-Jacobian/`ΔH` antisymmetry, and Jacobian-weighted MH detailed balance; symmetric `|ΔH| ≤ B` divergence guard invariance vs asymmetric `ΔH ≤ B` counterexample |
| [`PplV010EllipticalAsis.json`](PplV010EllipticalAsis.json) | `NumenomicsPPL.V010EllipticalAsis` ([source](../lean/src/NumenomicsPPL/V010EllipticalAsis.lean)) | 34 | Shifted elliptical rotation group law, unit determinant, Lebesgue/Gaussian/precision-GMRF measure invariance; Murray–Adams–MacKay slice-bracket shrinkage reverse-angle equivariance and discrete-orbit detailed balance; ASIS centered↔non-centered pushforward/interweaving `SoundRewrite` and affine non-centering invariance |
| [`PplBijectorsV010.json`](PplBijectorsV010.json) | `NumenomicsPPL.BijectorsV010` ([source](../lean/src/NumenomicsPPL/BijectorsV010.lean)) | 83 | `PositiveOrdered` cumulative-exp bijection and lower-triangular log-Jacobian; orthonormal Helmert `ZeroSum` and plated `zero_sum` isometry/surjectivity; rectangular/square `SpdChol` and exact composite Bartlett `Spd` (`L Lᵀ`) Fréchet derivative and log-Jacobian; `UnitVector` `O(K)`-invariant Gaussian pushforward; vector `LowerExp`, `UpperNegExp`, and `IntervalLogit` bijections and log-Jacobians |
| [`PplTruncCensSoundness.json`](PplTruncCensSoundness.json) | `NumenomicsPPL.TruncCensSoundness` ([source](../lean/src/NumenomicsPPL/TruncCensSoundness.lean)) | 39 | Truncated measure normalization, density representation, support-aware clamping, `brms` lower-truncation product shift, and `HasDerivAt`; `ExactNorm` vs `UpToConstant` counterexample and parameter-dependent truncation ratio bias; right/left/interval censoring `FiberwiseSoundRewrite` marginalization; incomplete gamma complement and incomplete beta reflection identities |
| [`PplDistributionsV010.json`](PplDistributionsV010.json) | `NumenomicsPPL.DistributionsV010` ([source](../lean/src/NumenomicsPPL/DistributionsV010.lean)) | 45 | `MvStudentT` vs `MvStudentTChol` determinant, Mahalanobis, and log-density equivalence; `BetaProportion` log-density, mean, and variance; `Logistic`, `Gumbel`, and `Pareto` exact CDF/CCDF, unit integrals, and tail-stable log-densities; zero-inflated and hurdle PMF normalization plus untruncated-hurdle counterexample |
| [`PplV010StructuralPasses.json`](PplV010StructuralPasses.json) | `NumenomicsPPL.V010StructuralPasses` ([source](../lean/src/NumenomicsPPL/V010StructuralPasses.lean)) | 55 | Non-Gaussian conjugacy (`Beta–Binomial` plated `FiberwiseSoundRewrite`, single/plated `Gamma–Poisson` `NegBin` `FiberwiseSoundRewrite`, `Dirichlet–Multinomial` Bayes and log-density factorization); automatic thin-QR and Stan scaled-QR orthogonalization (`SoundRewrite`, upper-triangular `log |det R⁻¹|`); Helmert intercept-mean collapse (`FiberwiseSoundRewrite`) and data-informed partial centering (`α : Fin G → ℝ`, hierarchical `SoundRewrite`) |
| [`PplKroneckerGpV010.json`](PplKroneckerGpV010.json) | `NumenomicsPPL.KroneckerGpV010` ([source](../lean/src/NumenomicsPPL/KroneckerGpV010.lean)) | 32 | Separable 2D Kronecker GP (`K₁ ⊗ₖ K₂ + σ² • 1`) spectral diagonalization, strict SPD, exact inverse, `det`, `log det`, spectral quadratic form, and `O(n₁ n₂ (n₁ + n₂))` matrix-sandwich contraction; periodic kernel PSD/PD; Gaussian scale-mixture integral identities and Matérn-1/2 (OU), Matérn-3/2, and Matérn-5/2 kernel PSD/PD in arbitrary dimension `d` and 1D |
| [`PplV010OmelyanSymplectic.json`](PplV010OmelyanSymplectic.json) | `NumenomicsPPL.V010OmelyanSymplectic` ([source](../lean/src/NumenomicsPPL/V010OmelyanSymplectic.lean)) | 32 | Palindromic 5-stage Omelyan–Mryglod–Folk (`MN2`) integrator momentum-flip time-reversibility, Lebesgue volume preservation, canonical symplectic 2-form preservation (`HasFDerivAt`), and pointwise + phase-space integral Boltzmann skew detailed balance under the symmetric `|ΔH| ≤ B` divergence guard; warmup-only sharpness-gate (`ESS + ASIS` vs `WALNUTS`) stationarity preservation vs state-dependent switching counterexample |
| [`PplV011TargetEssStopping.json`](PplV011TargetEssStopping.json) | `NumenomicsPPL.V011TargetEssStopping` ([source](../lean/src/NumenomicsPPL/V011TargetEssStopping.lean)) | 57 | Naive optional-stopping and symmetric variance/ESS-peeking counterexamples; two-phase independent-pilot `target_ess` horizon sizing, constructive Markov trajectory law marginal invariance and conditional/unconditional zero bias, and warmup-selected `AutoTopology` invariance vs mid-production switching counterexample; `DiscardAndDouble` fresh-block extension zero bias and measure-theoretic finite-horizon martingale optional stopping + nonlinear ratio-bias covariance identity; `W`-lane (`W=4`) lockstep product invariance (`K^{\otimes W}`), 5-stage palindromic `MN2` isokinetic MAMS rollout reversibility/log-Jacobian/`ΔH`/symmetric-guard detailed balance, and Margossian et al. (2024) nested-$\widehat{R}$ 2- and 3-level ANOVA variance decomposition and $\widehat{R}_{\text{nested}}^2 = 1 \iff$ equal superchain means |
| [`PplV011CirculantSkewT.json`](PplV011CirculantSkewT.json) | `NumenomicsPPL.V011CirculantSkewT` ([source](../lean/src/NumenomicsPPL/V011CirculantSkewT.lean)) | 56 | Exact 1D & 2D circulant-embedding spectral whitening (`C = Q diag(λ) Qᵀ` SPD, inverse, `det`, `log det`, `A Aᵀ = P C Pᵀ = K`, adjoint pullback, general `D ≤ M` Gaussian pushforward and `SoundRewrite` posterior equivalence, 2D BCCB/BTTB factorization), periodic FAHMC diagonal Gram & Hessian mass congruence (`Aᵀ (C⁻¹ + h̄ I) A = I + h̄ diag(λ)`), non-Toeplitz and padded `D = 2, M = 4` real-DFT negative controls; Wang–Boyer–Genton Student-t-dominated 3rd-order skew-t Edgeworth proposal reflection symmetry, dimension-free unit normalization, heavy-tail envelope and `1 / δ` IS second-moment bound, `O(1)` sign-flip sampling law, 0th/1st/2nd/3rd-order mode jet derivatives and `O(s^5)` Taylor remainder (1D and directional `ℝ^d`), naive polynomial Edgeworth negative-density counterexample, and multivariate Student-t / normalized Cauchy non-vacuity witnesses |
| [`PplV011ConformalMobius.json`](PplV011ConformalMobius.json) | `NumenomicsPPL.V011ConformalMobius` ([source](../lean/src/NumenomicsPPL/V011ConformalMobius.lean)) | 78 | Exact `O(D)` cancellation-free `Spin+(D, 1)` conformal Möbius bijection (`poincarePhi`/`poincarePhiInv`, Poincaré-ball Möbius addition hyperbolic identity, Cauchy–Schwarz denominator bounds, reciprocal denominator identity `Δ(-a, a ⊕ x) Δ(a, x) = (1 - ‖a‖²)²`, exact analytical inverse, rank-1 determinant lemma, genuine `HasFDerivAt` for `φ`, `φ⁻¹`, `a ⊕ ·`, and `T_a`, orthogonal factor `Qᵀ Q = 1` with `det Q = 1`, closed-form `log |det DT_a(u)| = ((D - 2) / 2)(log(1 - ‖a‖²) - log Δ(a, φ(u)))`, exact `D = 2` volume preservation, inverse log-Jacobian cancellation, sharp uniform regularity bound, strict `ballVector` parameterization, Lebesgue change of variables, pushforward normalization, and `SoundRewrite`); stereographic `Spin+(D, 1)` conformal MAMS (`ℝ^D ↔ S^D \ {N}` bijection, genuine `HasFDerivAt` conformal metric, Student-`t_ν` North-Pole `ν ≥ D` uniform bound and exact limits `0` / `D^D` vs `0 < ν < D` divergence to `+∞`, great-circle geodesic drift + rational spherical Möbius kick + palindromic 5-stage `MN2` rollout unit-tangent-bundle preservation, velocity-flip time-reversibility, log-Jacobian/`ΔH` antisymmetry, and unguarded/`symGuardAccept` MH detailed balance), plus `D = 2`/`D = 3`/Student-t concrete witnesses |
| [`PplV011NeuralMcmc.json`](PplV011NeuralMcmc.json) | `NumenomicsPPL.V011NeuralMcmc` ([source](../lean/src/NumenomicsPPL/V011NeuralMcmc.lean)) | 79 | `H1` `EpistemicBarker1NFE`: exact Householder-rotated preconditioner `L = Q(V) diag(d)` (single/product involution, orthogonality, `det = -1` / `(-1)^r`, inverse, transpose, SPD `L Lᵀ`, `log |det L| = ∑ log d_j`), 1D & `D`-D Barker normalization, log-density, and sign-flip sampling law, marginalized `M`-member ensemble + global mixture + state-dependent epistemic gate `ε(θ) ∈ (0, 1)` uniform OOD defensive floor, pointwise/integral detailed balance, `mhKernel` `π`-stationarity and `SoundRewrite`, and asymmetric-`ε(θ)` / unmarginalized negative controls; `H5a` `Indep-MTM` `K`-try reuse: slot-replacement sum & log-sum-exp identity, exact pointwise swapped-pool detailed balance, finite-state & general measure-theoretic `imtmKernel` `π`-stationarity and `SoundRewrite` for all `K ≥ 1`, `K = 1` IMH reduction, conditional auxiliary-pool acceptance dominance, and `K w(x)` negative control; `H4` `FreezeGuard` & Householder-rotated HMC: leapfrog reversibility, volume preservation, whitened conjugacy, canonical & `L`-adapted symplecticity, full `rotHmcKernel` `π`-marginal invariance, conditional/unconditional `FreezeGuard` `T`-step stationarity and unbiasedness, post-freeze adaptation-leakage counterexample, and concrete `H1`/`H5a`/`H4` non-vacuity witnesses |
| [`PplV011IftOtsu.json`](PplV011IftOtsu.json) | `NumenomicsPPL.V011IftOtsu` ([source](../lean/src/NumenomicsPPL/V011IftOtsu.lean)) | 70 | Implicit Function Theorem (IFT) forward tangent (`J_y D_y* + J_θ = 0`), inverse Jacobian, reverse-mode VJP (`D_y*ᵀ g_y = -J_θᵀ (J_yᵀ)⁻¹ g_y` and adjoint-solve form), JVP–VJP duality, zero initial-guess sensitivity, and genuine `HasFDerivAt` Newton–Armijo strict descent (`⟨∇φ, d⟩ = -‖F‖² < 0`); BDF harmonic coefficients `γ_1..γ_5`/`α_1..α_5`, BDF1 & BDF2 A-stability, strict left-half-plane damping, Dahlquist zero-stability roots (`{1, 1/3}`), L-stability at infinity, order-1/order-2 polynomial consistency and exact truncation constants (`-h²/2`, `-h³/3`, `-2h³/9`), plus Forward Euler (`z = -3`) and BDF3 (`w = 1/2 + (17/20) i`) non-A-stability negative controls; exact 1D Otsu Law of Total Variance (`σ_B² + σ_W² = σ_T²`), `η² ∈ [0, 1]` and `η² = 1` characterization, affine/sign-flip invariance of `η²` and positive-affine invariance of valley gap `Δ_gap`, universal equispaced bound `η² ≤ 3 n² / (4(n² - 1))`, and `n = 20` unimodal vs bimodal witnesses matching `#455` (`0.85`, `0.80`); `HoistedMultiGroup` packed `Rank1Batch` SYRK/GEMM Gram PSD, energy, coordinate-scaled congruence, `HasFDerivAt` gradient, `BatchPrec::ExpAffine` `gemv_t` chain-rule/gradient, and `SoundRewrite` equivalence, plus concrete non-vacuity witnesses |
| [`PplV011PfnV2SchurMesa.json`](PplV011PfnV2SchurMesa.json) | `NumenomicsPPL.V011PfnV2SchurMesa` ([source](../lean/src/NumenomicsPPL/V011PfnV2SchurMesa.lean)) | 67 | PFN v2 (`numenomics#448`): row-permutation-invariant Mesa-Newton operator (`mesaRobustScale`, `mesaPrecision`, `mesaScoreGrad`, damped `mesaStep`, `mesaIterate K`), exact row-masking semantics for precision/score, strict SPD of prior/Mesa precision, Cholesky whitening `L⁻¹ P L⁻ᵀ = 1` / `log det P = 2 ∑ log L_ii`, and position-weighted negative control; `asinh`-bounded bijective affine coupling layers (`boundedCouplingFwd`/`Inv`, orthogonal `Q`, multi-layer `List` composition), genuine `HasFDerivAt`, two-block triangular determinant `det J = exp(∑ s_j) > 0`, inverse log-det cancellation, Lebesgue change of variables, pushforward normalization, `SoundRewrite`, uniform `|log |det J|| ≤ D s_max`, two-sided coordinate/norm linear growth envelopes, and unbounded linear-scale blowup counterexample; Schur-complement LDU congruence, `PosDef`, block determinant, rank-`k`/rank-1 Sherman–Morrison–Woodbury inverse & determinant lemma, `SchurStudentTLaw` finite scale-mixture MVN normalization (`∫⁻ = 1`) and 1D coordinate marginal-mixture properties (integral `1`, mean `μ_j`, exact positive variance), exact dyadic split-conformal rank ceiling, finite-sample rank-ratio bound, and `InsufficientData` boundary, plus concrete Mesa/coupling/Schur+conformal witnesses |
| [`SbiCalibration.json`](SbiCalibration.json) | `Sbi.Calibration` ([source](../lean/src/Sbi/Calibration.lean)) | 17 | Split conformal calibration order-statistic equivalence, rank bounds, and exchangeable finite-sample coverage; CAP defensive importance sampling weight bounds, unbiased evidence estimation, and second-moment bound; exact square-root allocation law and integer step optimality |
| [`SbiPfnCore.json`](SbiPfnCore.json) | `Sbi.Pfn.Core` ([source](../lean/src/Sbi/Pfn/Core.lean)) | 15 | Prior-fitted network conditional log-score optimality, set-prediction equivariance, epistemic projectivity and covariance sum, bar-distribution density/CDF/quantile law, partition log-regret, CRPS linear/Lomax wings, positive-affine predictive invariance, dyadic anchor simplex/ticket/rank, integer TV, omitted-family TV, and balanced coupling marginal preservation |
| [`SbiPfnV2.json`](SbiPfnV2.json) | `Sbi.Pfn.V2` ([source](../lean/src/Sbi/Pfn/V2.lean)) | 11 | Predictive mixture moments and affine equivariance, antithetic orthonormal cubature moments, variance-split discarded covariance bound, duplicate-latent independent emission gap, scale-mixture second/fourth moments, Gaussian Schur projectivity, AR(1) whitening and conditional forecast covariance, continuous rank-coupling marginal preservation, protected mixture log-regret bound, AR(1) covariance spectral floor, and degree-two polynomial kernel PSD |
| [`SbiPfnArSufficientStats.json`](SbiPfnArSufficientStats.json) | `Sbi.Pfn.ArSufficientStats` ([source](../lean/src/Sbi/Pfn/ArSufficientStats.lean)) | 12 | Stationary AR(1) energy sufficient-statistic telescoping (`Q₀ - 2 ρ Q₁ + ρ² Q₂`) and non-negativity, symmetric Gram/lag-1/interior/combined matrices, exact `O(d²)` quadratic-form expansions of `Q₀`/`Q₁`/`Q₂`/combined AR(1) energy in regression coefficients `β`, and cached diagonal multivariate Student-t log-density equivalence |
| [`SbiPfnFastRuntimeIdentities.json`](SbiPfnFastRuntimeIdentities.json) | `Sbi.Pfn.FastRuntimeIdentities` ([source](../lean/src/Sbi/Pfn/FastRuntimeIdentities.lean)) | 6 | Closed-form Student-t(`ν = 3`) CDF derivative, symmetry, strict monotonicity, and far-tail `arctan(1/t)` identity; Cauchy (`ν = 1`) CDF derivative and properties; CAP Block CSIR context-masking & caching soundness; and factorized bilinear-input layer forward/backward identities for `TailFlowSbi` |
| [`SbiPrismSupportBijection.json`](SbiPrismSupportBijection.json) | `Sbi.Prism.SupportBijection` ([source](../lean/src/Sbi/Prism/SupportBijection.lean)) | 25 | Smooth support coordinate `Chart` monotonicity, bijectivity, inverse derivative, and normalized density pushforward; logistic-box, exp-shift, upper-shift, and affine charts with log-Jacobians and stable softplus; clamping non-injectivity, unnormalized truncation bias, raw evidence bias, common-factor cancellation, and Gaussian/chart witnesses |
| [`SbiPrismChartMixtureFlow.json`](SbiPrismChartMixtureFlow.json) | `Sbi.Prism.ChartMixtureFlow` ([source](../lean/src/Sbi/Prism/ChartMixtureFlow.lean)) | 46 | Gregory–Delbourgo rational-quadratic spline `Bin` positivity, `C¹` smoothness, strict monotonicity, exact quadratic inverse (including `b < 0` root), `C¹` linear tails and wrong-slope counterexample; `logSumExp` shift invariance, softmax gate simplex, normalized mixtures; regularized shrinkage covariance strict SPD, Cholesky determinant, and affine Cholesky whitening bijectivity and log-determinant |
| [`SbiPrismStructuredSummary.json`](SbiPrismStructuredSummary.json) | `Sbi.Prism.StructuredSummary` ([source](../lean/src/Sbi/Prism/StructuredSummary.lean)) | 16 | Coordinatewise DeepSet++ `countFeatures` positivity, permutation invariance of sample `mean`, `variance`, `std`, `covariance`, and `pool`, variance strict positivity, scale separation and two-moment collision counterexample; positive-gated subpopulation mass, normalized weights, permutation-invariant `gatedMean`, and mirrored choice-conditioned RT separation |
| [`SbiPrismStackingAndPriorShift.json`](SbiPrismStackingAndPriorShift.json) | `Sbi.Prism.StackingAndPriorShift` ([source](../lean/src/Sbi/Prism/StackingAndPriorShift.lean)) | 17 | Finite Gibbs inequality, responsibility and EM simplex preservation, monotone EM log-score stacking, and held-out selection counterexample; zero-retrain `prior_shift` identity and support-gap counterexample; defensive mixture bridge bounds, mode-collapse counterexample, convex defensive-floor simplex preservation, quadratic mixture Energy Score expansion, tempered SMC log-weight telescoping, and MH detailed balance |
| [`SbiPrismExactRuntimeIdentities.json`](SbiPrismExactRuntimeIdentities.json) | `Sbi.Prism.ExactRuntimeIdentities` ([source](../lean/src/Sbi/Prism/ExactRuntimeIdentities.lean)) | 24 | Smooth `sigmoid`/`SiLU` derivatives, exact 2-layer ResMLP partial derivative and Jacobian trace divergence, and `O(H²)` bilinear trace factorization; `LocalBankKde` bandwidth-scaling whitening, Mahalanobis, log-determinant, and component log-density identities; conditional pair-swap `pairSwapFn` involution, Gram invariance, IRLS iteration-0 permutation-invariant SPD Hessian and signed gradient; row/column-major GEMM transpose identities |

The [Cascade audit](../lean/src/Cascade/Audit.lean) also covers the seven theorems in
[Walnuts](../lean/src/Cascade/Kernels/Walnuts.lean), which the bridge imports. There is no separate
`Walnuts.json`.

### Keeping the specs in sync

When a theorem is added to or removed from a covered `Cascade`, `NumenomicsPPL`,
or `Sbi` module: regenerate that module's `theorem_names` from its `#print axioms`
block in the corresponding `*Audit.lean` file
([`Cascade/Audit.lean`](../lean/src/Cascade/Audit.lean),
[`NumenomicsPPL/Audit.lean`](../lean/src/NumenomicsPPL/Audit.lean),
[`Sbi/Prism/Audit.lean`](../lean/src/Sbi/Prism/Audit.lean), or
[`Sbi/PfnAudit.lean`](../lean/src/Sbi/PfnAudit.lean); source declarations and
audit lines must agree exactly), update [`baseline.json`](baseline.json) and the
table above in a human-reviewed commit, and re-run `python3 -B comparator/verify.py`.
Never widen `permitted_axioms` to admit `sorryAx`/`Lean.ofReduceBool`, never set
`challenge_module == solution_module`, and never add a definition hole without
the human-review step described above.

---

## Open `statements_only` community challenges

All three conjectures remain open. The Lean and JSON blocks below are sketches.
Before accepting a proof, a maintainer must pin the definitions and theorem in a
statement-only module, register the library in [lakefile.toml](../lean/lakefile.toml)
and issue a separate JSON spec. Review any unavoidable definition holes explicitly.
The solution must prove the same fully qualified name from the pinned definitions
without importing the challenge theorem.

### 1. `RowMhmcGeneralL` — general-$L$ random-origin antithetic windowed HMC

**Proposed theorem:** `rowMhmcGeneralL` in namespace
`Cascade.Kernels.SplitHarmonicWindow` (composed Random-Origin Antithetic Windowed HMC
measure-preservation).

#### Existing results

- General-$L$ finite antithetic kernel already proved for every window length
  `L`: `Cascade.SplitHarmonicWindow.antitheticKernel_nonneg` ($\eta\in[0,1]$),
  `antitheticKernel_row_sum`, `antitheticKernel_detailed_balance`,
  `antitheticKernel_quadForm_eq`, `antitheticKernel_variance_dominance`,
  `antitheticKernel_lag1_cov_nonpos`, with
  `Cascade.SplitHarmonicWindow.inner_abs_le_one` (Cauchy–Schwarz).
- The $L=2$ random-origin window is proved:
  `Cascade.SplitHarmonicWindow.randomOriginWindow2_detailed_balance`
  ($J\sim\mathrm{Unif}\{0,1\}$ over windows $\{z,\Phi z\}$ and
  $\{\Phi^{-1}z,z\}$ restores exact Boltzmann detailed balance), and
  fixed origin is disproved:
  `Cascade.SplitHarmonicWindow.fixedOriginWindow2_violates_detailed_balance`,
  `Cascade.SplitHarmonicWindow.fixedOriginWindow2_concrete_counterexample`.
- Trajectory reversibility ingredients are proved:
  `Cascade.SplitHarmonicWindow.splitHarmonicStepVec_reversible`,
  `Cascade.SplitHarmonicWindow.harmonicStepVec_energy_invariant`,
  `Cascade.SplitHarmonicWindow.splitHarmonicStep_iterate_reversible`.

#### Conjecture

Let $\Phi$ be a bijective trajectory map with
inverse $\Phi\mathrm{Inv}$ (in the application
$\Phi=(\mathrm{splitHarmonicStepVec}\ g\ \omega\ h)^{[n]}$), $H$ an energy,
$L\ge 2$ a window length, $\eta\in[0,1)$. Define the general-$L$ fixed-origin
window kernel by Boltzmann selection from
$\{z,\Phi z,\dots,\Phi^{L-1}z\}$ with weights $e^{-H(\Phi^j z)}$, and the
**random-origin** window kernel by averaging the fixed-origin kernel anchored
at $\Phi^{-J}z$ over $J\sim\mathrm{Unif}\{0,\dots,L-1\}$ (the $L$ windows
containing $z$; for $L=2$ this is exactly the proved
`randomOriginWindow2`). Within a window, replace Boltzmann selection by the
antithetic selection
$P^{\eta}_{ab}=w_b\bigl(1-\eta\langle u_a,u_b\rangle\bigr)$ with unit-ball
features $u$ centered under the window weights ($\sum_b w_b u_b=0$). Claim:

1. the random-origin antithetic window kernel is well defined (nonnegative,
   row-stochastic) for $\eta\in[0,1)$ — strict positivity follows from
   $1-\eta\langle u_a,u_b\rangle\ge 1-\eta>0$ — and satisfies exact Boltzmann
   detailed balance for every $L\ge 2$; and
2. the composed kernel (windowed selection composed with the
   Metropolis–Hastings kernel of the reversible, volume-preserving
   split-harmonic proposal) **preserves** $\pi\propto e^{-H}$:
   $\pi K_{L,\eta}=\pi$. (Composition of $\pi$-invariant factors is
   $\pi$-invariant; detailed balance of the composition itself is *not*
   claimed.)

The $L\ge2$ and random-origin hypotheses are essential in light of the
proved fixed-origin counterexample; $\eta<1$ is required for the strict
positivity/irreducibility form of the claim (the shipped finite-kernel
results allow $\eta=1$ for mere nonnegativity).

#### Possible proof

Extend the $L=2$ symmetrization to a counting argument over
the $L$ windows containing a pair $(z,y)$: both directions sum
$e^{-H(z)}e^{-H(y)}/(L\,Z_W)$ over the same windows $W$; then lift the finite
antithetic identities, and compose invariant kernels on the continuous state
space (including measurability of the iterates).

#### Proposed statement and configuration

```lean
def RowMhmcGeneralL : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (Φ ΦInv : α → α) (hΦ : ∀ z, ΦInv (Φ z) = z) (hΦ' : ∀ z, Φ (ΦInv z) = z)
    (H : α → ℝ) (L : ℕ), 2 ≤ L →
    ∀ (w : Fin L → ℝ) (u : Fin L → Fin L → ℝ) (η : ℝ),
      0 ≤ η → η < 1 → (∀ i, 0 < w i) → (∀ m, ∑ j, w j * u j m = 0) →
      (∀ i, ∑ m, (u i m)^2 ≤ 1) →
      -- randomOriginWindowL / composed kernel: definitions to pin in the
      -- challenge file; conclusion is π-invariance of the composition
      πInvariance composedMH (e^{-H} density) := by sorry
```

```json
{
  "challenge_module": "ComparatorChallenges.RowMhmcGeneralL",
  "solution_module": "Cascade.SplitHarmonicWindow",
  "theorem_names": ["Cascade.SplitHarmonicWindow.rowMhmcGeneralL"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "enable_nanoda": false
}
```

### 2. `MultiChartDeoRoundTrip` — multi-chart DEO round-trip rate under a defensive floor

**Proposed theorem:** `multiChartDeoRoundTrip_rate_ge` in namespace
`Cascade.Bridges.MultiChartTailBridge` (non-asymptotic multi-chart DEO round-trip
rate).

#### Existing results

- Fixed-$z$ multi-chart mode-jump kernel is reversible and invariant:
  `Cascade.MultiChartTailBridge.modeJump_detailed_balance`,
  `modeJumpKernel_detailed_balance`, `modeJumpKernel_invariant`,
  `modeJumpKernel_row_sum`; and the defensive floor is proved necessary:
  `Cascade.MultiChartTailBridge.modeJump_zero_weight_flux_zero`
  ($w_k=0$ ⇒ identically zero flux into basin $k$).
- DEO (even/odd adjacent-swap) composition preserves the product tempered
  law, and the Syed et al. (2022) round-trip bound
  $(2+2\Lambda)^{-1}$ (with $\Lambda=\sum_k r_k$ the total per-edge rejection,
  $r_k\in[0,1)$) is proved in `Foundations`:
  `Foundations.deo_swap_preserves_product_measure`,
  `Foundations.syed_round_trip_rate_bound`
  ([source](../lean/src/Foundations/SymmetryNrpt.lean)).

#### Conjecture (requires revision before pinning)

Let there be $B\ge 2$ charts, chart weights
$w_j>0$ with $\sum_j w_j=1$, and a distinguished **broad chart** $0$ satisfying
the defensive floor
$$w_0 \ge \frac{1}{2(B+1)}.$$
Let the chart-index process be driven by DEO even/odd sweeps over a $T$-level
temperature ladder composed with the fixed-$z$ mode-jump kernel (integrated
against the target). Note that positive defensive weight $w_0$ alone does not
lower-bound accepted mode-jump flux, and a single saturated ladder edge
$r_k\to 1$ can stall transport while $\Lambda=\sum_k r_k$ remains bounded (the
exact communication barrier scales with $E=\sum_k r_k/(1-r_k)$, and the Rust
kernel proposes uniformly among other charts while using $w_j$ in the defensive
mixture; furthermore `Foundations.syed_round_trip_rate_bound` currently proves
two numerical convexity inequalities rather than a Markov-chain stationary rate).

Before issuing a JSON spec, the challenge statement must therefore separate the
chart count $B$ from the temperature-edge count $T-1$ and include explicit
accepted-flow / minorization ($\alpha_{\mathrm{broad}}\ge c_0 > 0$) and
non-saturation / regeneration hypotheses so that the stationary round-trip rate
$\mathrm{rate}_{rt}$ admits a sound non-asymptotic lower bound of the form
$$\mathrm{rate}_{rt}\ \ge\ \frac{\alpha_{\mathrm{broad}}}{2+2E}$$
(reducing to $(2+2\Lambda)^{-1}$ in the ideal unit-flow, non-saturated
regeneration limit).

#### Possible proof (once revised hypotheses are pinned)

Establish the lifted-index DEO round-trip rate under explicit regeneration and
edge-barrier hypotheses using `deo_swap_preserves_product_measure` and the
convexity barrier $E=\sum_k r_k/(1-r_k)$, then compose with the integrated
fixed-$z$ `modeJumpKernel_detailed_balance` under the accepted-flow minorization
bound $\alpha_{\mathrm{broad}}$ onto the broad chart.

#### Draft skeleton (requires pinning revised definitions & hypotheses)

```lean
def MultiChartDeoRoundTrip : Prop :=
  ∀ (B : ℕ), 2 ≤ B →
    ∀ (w : Fin B → ℝ) (w0 : ℝ),
      (∀ j, 0 < w j) → (∑ j, w j) = 1 → w 0 = w0 →
      (1 : ℝ) / (2 * (B + 1)) ≤ w0 →
    ∀ (r : Fin B → ℝ) (Λ : ℝ),
      (∀ k, 0 ≤ r k ∧ r k < 1) → (∑ k, r k) = Λ → Λ < B →
      -- roundTripRate: definition to pin in the challenge file
      (2 * (B + 1) * (2 + 2 * Λ))⁻¹ ≤ w0 * (2 + 2 * Λ)⁻¹ ∧
      (2 + 2 * Λ)⁻¹ * w0 ≤ roundTripRate := by sorry
```

```json
{
  "challenge_module": "ComparatorChallenges.MultiChartDeoRoundTrip",
  "solution_module": "Cascade.MultiChartTailBridge",
  "theorem_names": ["Cascade.MultiChartTailBridge.multiChartDeoRoundTrip_rate_ge"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "enable_nanoda": false
}
```

### 3. SplitHarmonicFp64 Perturbation — finite-precision $f64$ bound

**Proposed theorem:** `splitHarmonicFp64_perturbation_bound` in namespace
`Cascade.Kernels.SplitHarmonicWindow` (finite-precision $f64$ perturbation bound for
mode-centered split-harmonic / smoothed-Picard proximal transitions).

#### Existing results

- Exact-oracle identities: `Cascade.SplitHarmonicWindow.harmonicStepVec_energy_invariant`,
  `Cascade.SplitHarmonicWindow.splitHarmonicStepVec_reversible`,
  `Cascade.SplitHarmonicWindow.harmonicStepLin_det` ($=1$): in exact
  arithmetic the split-harmonic proposal map is reversible, conserves the
  *harmonic* reference energy, and is volume-preserving (an unadjusted split step
  with nonzero residual force $g$ does not conserve total energy on its own;
  exact target invariance $\delta_{\mathrm{inv}}=0$ holds once composed with the
  exact Metropolis–Hastings / random-origin window correction, or when $g\equiv 0$).
  Note also that in `openai/math` Family 139
  (`../comparator/LogConcaveQuery.lean`), $\gamma_*=0$ denotes the
  optimal dimension exponent $\inf\{\gamma:\mathrm{ExponentBound}(\gamma)\}$ of
  exact-oracle query complexity ($Q(d)\le C_\varepsilon d^\varepsilon$), not a
  transition's invariance defect; both results hold in exact real arithmetic
  rather than finite-precision floating-point arithmetic.
- Rounding infrastructure: `Cascade.CertFloatingPoint.outwardRoundedIntervalSound`
  and `Cascade.CertFloatingPoint.dyadicWideMantissaTruncSound`
  ([source](../lean/src/Cascade/Certificates/CertFloatingPoint.lean)). Note the standing convention
  in [`../lean/src/Cascade/Specs/PilotSpec.lean`](../lean/src/Cascade/Specs/PilotSpec.lean): floating point is
  modelled by exact real arithmetic — an $f64$ claim must therefore be
  formalized as a perturbation bound around the exact transition, not by
  pretending Lean `Float` execution *is* the transition.

#### Conjecture

Work in mode-centered (whitened) coordinates
$z-z_\star$ with frozen eigenfrequencies $\omega_i\ne0$ on a bounded set
$\|z-z_\star\|\le R$ (no overflow/underflow). Let $\Phi$ be the exact
mode-centered split-harmonic map
(`Cascade.SplitHarmonicWindow.splitHarmonicStepVec`) inside its Metropolis-corrected
(or $g\equiv 0$ harmonic) $\pi$-invariant kernel $K$, or a smoothed-Picard
proximal map $\Psi$ that is $\kappa$-Lipschitz with $\kappa<1$ inside an assumed
exact-arithmetic $\pi$-invariant kernel (definitions to pin). Let $\mathrm{fl}$
be a componentwise rounding model (definition to pin; **not** a definition hole)
satisfying $|\mathrm{fl}(x)-x|\le u(1+|x|)$ with unit roundoff $u\le 2^{-53}$
for $f64$, applied after each elementary operation, giving $\hat\Phi,\hat\Psi$
and rounded kernel $\hat K$. Let $\delta_{\mathrm{inv}}$ denote a
smooth-test-function / Wasserstein invariance perturbation defect of the kernel
(definition to pin; exact-kernel case $\delta_{\mathrm{inv}}=0$ by the
exact-invariance hypothesis, noting that a discrete rounded grid map is
many-to-one and singular w.r.t. Lebesgue measure).
Claim, with **explicit** constants $C_1,C_2,C_3$ given as formulas in
$(d,\omega,h,\mathrm{Lip}(g),\kappa,R)$ (a bare existential constant with no
dependence specification is not acceptable):

1. one-step perturbation: $\|\hat\Phi(z)-\Phi(z)\|\le C_1(1+R)\,u$ on the ball;
2. Picard accumulation: $\| \hat z_t-z_\star^\Psi\|\le
   \kappa^t\|\hat z_0-z_\star^\Psi\| + C_2(1+R)\,u/(1-\kappa)$, hence
   $\limsup_t\|\hat z_t-z_\star^\Psi\|\le C_2(1+R)\,u/(1-\kappa)$;
3. finite-precision defect: $\delta_{\mathrm{inv}}^{f64}\le C_3\,u/(1-\kappa)\to0$ as
   $u\to0$, while $\delta_{\mathrm{inv}}^{f64}=0$ cannot hold for all admissible rounding
   realizations — i.e. exact-arithmetic invariance $\delta_{\mathrm{inv}}=0$ does not
   transfer to finite precision. The hypothesis $\kappa<1$ is essential (the bound
   blows up exactly through the factor $1/(1-\kappa)$).

#### Possible proof

One-step rounding-error propagation through the explicit
harmonic/kick formulas (using harmonic energy invariance, reversibility, unit
determinant, and Metropolis correction for exact-kernel invariance);
geometric-series accumulation for the $\kappa$-contractive Picard iteration;
transfer of the one-step trajectory/energy perturbation bound to the bounded-Lipschitz
/ Wasserstein kernel invariance defect $\delta_{\mathrm{inv}}^{f64}$.
Any instantiation of the abstract rounding model by IEEE-754 binary64
semantics must be proved as a separate lemma — it may not be assumed.

#### Proposed statement and configuration

```lean
def SplitHarmonicFp64Perturbation : Prop :=
  ∀ (d : ℕ) (ω : Vec d) (hω : ∀ i, ω i ≠ 0) (κ u R : ℝ),
    0 ≤ κ → κ < 1 → 0 < u → u ≤ 2⁻⁵³ → 0 < R →
    ∀ (fl : ℝ → ℝ), (∀ x, |fl x - x| ≤ u * (1 + |x|)) →
    -- exact π-invariant kernel / Picard map, rounding points, and δ_inv : to pin
    (∃ C1 C2 C3 : ℝ, C1 = explicitFormula1 ∧ C2 = explicitFormula2 ∧
      C3 = explicitFormula3 ∧ oneStepBound ∧ picardBound ∧ defectBound) := by sorry
```

```json
{
  "challenge_module": "ComparatorChallenges.SplitHarmonicFp64Perturbation",
  "solution_module": "Cascade.SplitHarmonicWindow",
  "theorem_names": ["Cascade.SplitHarmonicWindow.splitHarmonicFp64_perturbation_bound"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "enable_nanoda": false
}
```

---

## References

- `openai/math`, `lean/../comparator/README.md` and `*.json` specs;
  `history.md` (`statements_only` workflow).
- [Validating a Lean proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
  and `lake help comparator` describe the trust assumptions and configuration format.
- [`../lean/src/Cascade/Audit.lean`](../lean/src/Cascade/Audit.lean) and
  [`../lean/src/Foundations/Audit.lean`](../lean/src/Foundations/Audit.lean) — axiom audits
  (`lake env lean src/Cascade/Audit.lean`).
- Syed et al. (2022) round-trip rate bound, as formalized in
  [`../lean/src/Foundations/SymmetryNrpt.lean`](../lean/src/Foundations/SymmetryNrpt.lean).
