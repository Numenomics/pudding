# Comparator Challenges — Cascade Sampler Invariance & Referee Proofs

This directory pins the already-verified Lean 4 declarations in
[`../Cascade/`](../Cascade/MultiDriverCgtt.lean) as machine-checkable
[Comparator](https://github.com/leanprover/comparator) specifications, in the
same style as `openai/math`'s `lean/ComparatorChallenges/` (read-only JSON
specs checked with `comparator` + `landrun` + `lean4export`).

Each JSON spec fixes, for one `Cascade` module:

- the `challenge_module` and `solution_module` (the pinned `Cascade.*` module),
- the exact fully-qualified `theorem_names` proved in that module,
- `definition_names: []` — no definition holes; definitions are pinned by the
  module itself, so a submission cannot weaken a definition and still match,
- `"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]` — exactly
  the standard axioms every audited `Cascade` theorem already uses, and
- `"enable_nanoda": false` — builtin Lean kernel only (no external kernel).

Untrusted community / AI Lean proofs submitted to the `apin` flywheel (the
`lean_verified` badge) can therefore be checked inside the `landrun` sandbox by
`lake env comparator` against these pinned theorem signatures — without
allowing `#eval`/FFI escapes, metaprogramming spoofing, custom axioms, or
weakened definitions to pass as a proof of sampler invariance or of a referee
identity.

Toolchain pinned by this repository: Lean `v4.36.0`, Mathlib `v4.36.0`
([`../lean-toolchain`](../lean-toolchain), [`../lakefile.toml`](../lakefile.toml)).

---

## Quick start

Install [`comparator`](https://github.com/leanprover/comparator),
[`landrun`](https://github.com/Zouuup/landrun), and
[`lean4export`](https://github.com/leanprover/lean4export) and make them
available on `PATH` (or set `COMPARATOR_LANDRUN`, `COMPARATOR_LEAN4EXPORT`,
and — only if nanoda is ever enabled — `COMPARATOR_NANODA`). Then, from
`pudding/lean/`:

```sh
lake update
lake exe cache get
lake env comparator ComparatorChallenges/MultiDriverCgtt.json
lake env comparator ComparatorChallenges/SplitHarmonicWindow.json
lake env comparator ComparatorChallenges/MultiChartTailBridge.json
lake env comparator ComparatorChallenges/RefereeRisk.json
lake env comparator ComparatorChallenges/WalnutsNutsBridge.json
```

A successful run prints `Your solution is okay!` and exits `0`. (Upstream
`comparator` notes it has been merged into core Lean as `lake comparator` /
`lake check` from Lean v4.35.0; the commands above follow the
`openai/math` / standalone-`comparator` convention used for these JSON specs.)

> Trust note, following upstream: `lake exe cache get` downloads the Mathlib
> cache before checking. Only do this from a cache you trust, and never
> compile an untrusted submission in the checking tree before the challenge
> side has been built and exported from the trusted pinned tree.

## How a check works, and what a pass guarantees

For each spec, `comparator` (all builds/exports sandboxed by `landrun`:
read-only filesystem, write access only to `.lake/` and `/dev`, no network):

1. builds the `challenge_module` in the sandbox and exports it with
   `lean4export`, restricted to the listed theorem names, definition names,
   permitted axioms, and kernel primitives;
2. builds the `solution_module` in the sandbox (the untrusted side) and
   exports it the same way;
3. compares the two exports: every listed theorem must have the **same name
   and the same type** (including universe and safety levels) on both sides;
4. checks that every listed theorem (and any definition hole) depends only on
   axioms in `permitted_axioms` — so `sorryAx` (from `sorry`/`admit`),
   `Lean.ofReduceBool` (from `native_decide`/`bv_decide`-style native code),
   and any custom `axiom` are all rejected; and
5. replays the exported solution proof term in the Lean kernel
   (`enable_nanoda: false` ⇒ no external kernel is involved).

A pass therefore guarantees: the solution proves **exactly the pinned
statements**, uses **no axioms beyond** `propext`, `Quot.sound`,
`Classical.choice`, and is **accepted by the Lean kernel**, even though the
solution was built as untrusted code. Metaprogramming/`#eval`/FFI tricks
cannot forge this, because only the kernel-checked exported proof term and
its axiom dependencies are compared.

A pass does **not** by itself guarantee that a *new* definition introduced by
a submission means what its name suggests. That is why the shipped specs use
`definition_names: []`: there are no definition holes. For community
re-proofs of shipped theorems, maintainers must also diff the submission
against the pinned module and confirm that only proof bodies changed (see
"Submitting a community re-proof" below). Definition-hole challenges in
general always need this kind of human review.

## Shipped specs (pinned, already proved)

In the shipped JSONs, `challenge_module` and `solution_module` are the same
pinned `Cascade.*` module. That makes each spec a ready-to-run self-check /
regression check (challenge built and exported from the trusted module,
solution side identical): it fails if the module stops building, if a listed
theorem's statement drifts, or if any listed theorem acquires a non-standard
axiom. The same file, with only `solution_module` repointed (or the module
file replaced by a proof-body-only submission, see below), is the community
check.

| Spec | Module (`challenge_module` = `solution_module`) | Theorems | Role |
| --- | --- | ---: | --- |
| [`MultiDriverCgtt.json`](MultiDriverCgtt.json) | `Cascade.MultiDriverCgtt` ([source](../Cascade/MultiDriverCgtt.lean)) | 24 | Multi-driver CGTT bijectivity, `logaddexp` precision interpolation, B1-T2 pullback factorization, Hessian commutator transverse cancellation/kernel, Gaussian-fiber score second differences |
| [`SplitHarmonicWindow.json`](SplitHarmonicWindow.json) | `Cascade.SplitHarmonicWindow` ([source](../Cascade/SplitHarmonicWindow.lean)) | 29 | Exact 1D/`d`-D harmonic energy conservation, unit Jacobian, split-harmonic reversibility, antithetic window kernel positivity/stochasticity/detailed balance/variance dominance, fixed-origin counterexample & random-origin restoration |
| [`MultiChartTailBridge.json`](MultiChartTailBridge.json) | `Cascade.MultiChartTailBridge` ([source](../Cascade/MultiChartTailBridge.lean)) | 24 | Genuine $C^2$ Johnson–Geyer radial tail-lightening map, fixed-`z` mode-jump detailed balance, zero-weight floor counterexample, pushforward Stein unbiasedness & Rademacher Jensen gap |
| [`RefereeRisk.json`](RefereeRisk.json) | `Cascade.RefereeRisk` ([source](../Cascade/RefereeRisk.lean)) | 11 | `apin` Referee v2 split-reference MSE unbiasedness vs single-reference $\operatorname{Var}(A)$ bias, cross-replicate U-statistic squared-bias isolation, shared-reference contamination counterexample |
| [`WalnutsNutsBridge.json`](WalnutsNutsBridge.json) | `Cascade.WalnutsNutsBridge` ([source](../Cascade/WalnutsNutsBridge.lean)) | 8 | WALNUTS partial-involution bijection, partial-orbit stochasticity, partial/combined WALNUTS–NUTS orbit invariance, Rust-order selection, low-rank kinetic evenness, target-marginal invariance |

Total: **96 theorem names** pinned by the five shipped specs. For comparison:
`Cascade.Walnuts` ([source](../Cascade/Walnuts.lean), 7 theorems:
`lowRankMetricSpd`, `lowRankMetricLogDet`, `omelyanMn2Reversible`,
`omelyanMn2VolumePreserving`, `walnutsForwardBackwardInvolution`,
`walnutsVolumePreserving`, `walnutsMhInvariant`) is audited in
[`../Cascade/Audit.lean`](../Cascade/Audit.lean) and is a transitive dependency
of `Cascade.WalnutsNutsBridge` (which imports it), so the bridge check builds
it; no separate `Walnuts.json` is shipped in this drop — adding one is a
one-line copy of the same pattern.

Per-spec theorem groups (full inventory in
[`../../SOTA_FOUNDATIONS.md`](../../SOTA_FOUNDATIONS.md); the authoritative
name list in each case is the JSON itself, cross-checked against the
`#print axioms` lines of [`../Cascade/Audit.lean`](../Cascade/Audit.lean)):

- **`MultiDriverCgtt.json` (24)** — block-triangular/ambient bijectivity
  (`cgtt_left_inverse`, `cgtt_right_inverse`, `cgtt_latent_bijective`,
  `cgtt_ambient_*`, `frameDecomp_frameRecomp`, `frameRecomp_frameDecomp`);
  `logaddexp` precision + Jacobian (`twoBranchLogPrec_eq_log`,
  `twoBranchPrec_eq_add`, `twoBranchScale_sq_inv`, `cgtt_jacobian_prod`,
  `cgtt_jacobian_prod_pos`, `prod_stdNormalPdf_eq_gaussStd`,
  `condGaussQuadForm_eq`, `cgtt_cond_gauss_pullback_factor`); Hessian
  commutator (`diagonal_commute`, `hessian_commutator_transverse_block`,
  `hessian_commutator_transverse_block_of_diagonal`,
  `hessian_commutator_transverse_kernel`); Gaussian-fiber score differences
  (`gaussFiber_second_diff`, `hasFDerivAt_gaussFiberPotential_y`,
  `gaussFiberGradY_second_diff_zero`, `gaussFiberGradA_second_diff`).
- **`SplitHarmonicWindow.json` (29)** — exact harmonic flow
  (`harmonicStep_energy_invariant`, `harmonicStep_zero`, `harmonicStep_add`,
  `harmonicStep_inv`, `harmonicStep_momFlip_conj`,
  `harmonicStep_time_reversible`, `harmonicMat_det`, `harmonicStep_eq_lin`,
  `harmonicStep_hasFDerivAt`, `harmonicStepLin_det`,
  `harmonicStepVec_energy_invariant`); symmetric split reversibility
  (`resKick1D_*`, `splitHarmonicStep_momFlip_conj`, `splitHarmonicStep_inv`,
  `splitHarmonicStep_reversible`, `splitHarmonicStep_iterate_reversible`,
  `splitHarmonicStepVec_reversible`); antithetic kernel (`inner_abs_le_one`,
  `antitheticKernel_nonneg`, `antitheticKernel_row_sum`,
  `antitheticKernel_detailed_balance`, `antitheticKernel_quadForm_eq`,
  `antitheticKernel_variance_dominance`, `antitheticKernel_lag1_cov_nonpos`);
  window origin (`fixedOriginWindow2_violates_detailed_balance`,
  `fixedOriginWindow2_concrete_counterexample`,
  `randomOriginWindow2_detailed_balance`).
- **`MultiChartTailBridge.json` (24)** — $C^2$ radial map
  (`radialF_at_R`, `radialFDeriv_at_R`, `radialFDeriv2_at_R`,
  `radialFDeriv_ge_one`, `radialFDeriv2_eq_max`, `radialFDeriv2_continuous`,
  `radialFDeriv_eq_max`, `radialFDeriv_continuous`, `radialF_hasDerivAt`,
  `radialFDeriv_hasDerivAt`, `radialF_contDiff_two`, `radialF_strictMono`)
  plus the naive-$C^1$ counterexample
  `radialFNaiveC1Deriv_not_differentiableAt_R`; mode jump
  (`modeJumpAlpha_indep_phi`, `modeJump_detailed_balance`,
  `modeJumpKernel_row_sum`, `modeJumpKernel_detailed_balance`,
  `modeJumpKernel_invariant`, `modeJump_zero_weight_flux_zero`);
  pushforward Stein (`pushforward_stein_unbiased`,
  `sq_integral_ne_integral_sq_of_symmetric_pos_var`,
  `rademacherMeasure_isProbability`, `rademacherMeasure_symmetric`,
  `rademacher_sq_integral_ne_integral_sq`).
- **`RefereeRisk.json` (11)** — pointwise algebra
  (`split_ref_cross_algebra`, `single_ref_sq_algebra`,
  `cross_replicate_algebra`); split- vs single-reference risk
  (`split_ref_cross_unbiased`, `single_ref_sq_biased`,
  `single_vs_split_ref_bias_gap`); U-statistic isolation
  (`cross_replicate_ustat_eq_sq_bias`, `cross_replicate_ustat_of_identDistrib`,
  `mse_eq_bias_sq_add_var`, `within_run_variance_isolation`,
  `shared_ref_cross_replicate_biased`).
- **`WalnutsNutsBridge.json` (8)** — `walnutsPartialInvolutionBijection`,
  `partialOrbitStochastic`, `partialNutsOrbitInvariant`,
  `walnutsNutsCombinedInvariant`, `rustOrderWalnutsNuts_arbitrary_depth`,
  `rustOrderWalnutsNuts_selects_on_merged_turn`,
  `lowRankMetric_kinetic_even`, `walnutsNutsTargetMarginalInvariant`.

All 96 names are exactly the non-private `theorem`/`lemma` declarations of
the corresponding modules, and match the `#print axioms` audit list in
[`../Cascade/Audit.lean`](../Cascade/Audit.lean) (245 audited declarations in
total across `Cascade`, each depending only on
`[propext, Classical.choice, Quot.sound]`).

### Submitting a community re-proof of a shipped theorem

1. Start from a pristine copy of `pudding/lean/` at the pinned toolchain.
   Do not compile the submission in the tree you use for the challenge side.
2. Replace **proof bodies only** in the single module file
   `Cascade/<Module>.lean`: every `def` and every theorem statement must stay
   byte-identical to the pinned module. (Re-declaring the same theorem names
   in a second module that imports the pinned one is impossible in Lean, and
   restating statements against redefined helpers would change their types —
   comparator would rightly reject the type mismatch.)
3. A maintainer stages the submission in a clean copy, runs
   `lake env comparator ComparatorChallenges/<Module>.json` there (challenge
   side built/exported from the trusted tree first, per the trust note
   above), confirms `Your solution is okay!`, and additionally runs
   `lake env lean Cascade/Audit.lean` and diffs definitions/statements.
4. Only then may the `apin` flywheel award the `lean_verified` badge for that
   submission. The badge means: comparator pass in the `landrun` sandbox +
   axiom audit subset of the permitted list. It never means "the untrusted
   file compiled once on the contributor's machine".

For *new* theorems (the open challenges below), the cleaner
`openai/math`-style route applies instead: the maintainer pins a
statement-only challenge module, and the solution module proves the same
fully-qualified name from the pinned definitions without importing the
challenge file.

### Keeping the specs in sync

When a theorem is added to or removed from a `Cascade` module: regenerate
that module's `theorem_names` from the module's `#print axioms` block in
[`../Cascade/Audit.lean`](../Cascade/Audit.lean) (source declarations and
audit lines must agree exactly), re-run the comparator command above, and
update the counts in this README and in
[`../../SOTA_FOUNDATIONS.md`](../../SOTA_FOUNDATIONS.md). Never widen
`permitted_axioms` to admit `sorryAx`/`Lean.ofReduceBool`, and never add a
definition hole without the human-review step described above.

---

## Open `statements_only` community challenges

The following three system-level composition conjectures are **open**: no
proof is claimed in this repository, and no JSON spec is shipped for them yet.
Following the `statements_only` workflow highlighted in `openai/math`'s
`history.md` (formal problem statements shared publicly for independent
formalization), each challenge below gives the precise target statement,
its proved antecedents, and the acceptance route. Before accepting any
submission, a maintainer must pin the exact definitions in a
`ComparatorChallenges/<Name>.lean` statement file (theorem name as proposed
below, proof `sorry`), register a `ComparatorChallenges` lean library in
[`../lakefile.toml`](../lakefile.toml), and ship a JSON of the sketched form
with `definition_names: []` (or with every unavoidable definition hole
explicitly listed and human-reviewed). The Lean skeletons are schematic:
names marked "to pin" must be fixed in that challenge file; they are not
compiled here.

### 1. `RowMhmcGeneralL` — general-$L$ random-origin antithetic windowed HMC

**Proposed theorem:** `rowMhmcGeneralL` in namespace
`Cascade.SplitHarmonicWindow` (composed Random-Origin Antithetic Windowed HMC
measure-preservation).

**Proved antecedents.**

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

**Conjecture (to formalize).** Let $\Phi$ be a bijective trajectory map with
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

**Proof route.** Extend the $L=2$ symmetrization to a counting argument over
the $L$ windows containing a pair $(z,y)$: both directions sum
$e^{-H(z)}e^{-H(y)}/(L\,Z_W)$ over the same windows $W$; then lift the finite
antithetic identities, and compose invariant kernels on the continuous state
space (including measurability of the iterates).

**Schematic skeleton.**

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
`Cascade.MultiChartTailBridge` (non-asymptotic multi-chart DEO round-trip
rate).

**Proved antecedents.**

- Fixed-$z$ multi-chart mode-jump kernel is reversible and invariant:
  `Cascade.MultiChartTailBridge.modeJump_detailed_balance`,
  `modeJumpKernel_detailed_balance`, `modeJumpKernel_invariant`,
  `modeJumpKernel_row_sum`; and the defensive floor is proved necessary:
  `Cascade.MultiChartTailBridge.modeJump_zero_weight_flux_zero`
  ($w_k=0$ ⇒ identically zero flux into basin $k$).
- DEO (even/odd adjacent-swap) composition preserves the product tempered
  law, and the Syed et al. (2022) round-trip bound
  $(2+2\Lambda)^{-1}$ (with $\Lambda=\sum_k r_k$ the total per-edge rejection,
  $r_k\in[0,1)$) is proved in `CascadeVNext`:
  `CascadeVNext.deo_swap_preserves_product_measure`,
  `CascadeVNext.syed_round_trip_rate_bound`
  ([source](../CascadeVNext/Phase3SymmetryNrpt.lean)).

**Conjecture (to formalize).** Let there be $B\ge 2$ charts, chart weights
$w_j>0$ with $\sum_j w_j=1$, and a distinguished **broad chart** $0$ satisfying
the defensive floor
$$w_0 \ge \frac{1}{2(B+1)}.$$
Let the chart-index process be driven by DEO even/odd sweeps composed with
the fixed-$z$ mode-jump kernel (integrated against the target), with proposal
mass at least $w_0$ on the broad chart at every sweep, per-edge
rejection rates $r_k\in[0,1)$, $\Lambda=\sum_k r_k<B$. Let $\mathrm{rate}_{rt}$
be the stationary round-trip rate of the index process (broad $\to$ far
readout $\to$ broad), formalized in the challenge file from the index kernel.
Claim the explicit non-asymptotic bound
$$\mathrm{rate}_{rt}\ \ge\ \frac{w_0}{2+2\Lambda}\ \ge\ \frac{1}{2(B+1)(2+2\Lambda)}
\qquad\text{trips per DEO sweep,}$$
equivalently an expected round-trip time of at most $2(B+1)(2+2\Lambda)$
sweeps whenever the rate is taken as the reciprocal expected trip time. For
$w_0=1$ this reduces to the proved Syed bound $(2+2\Lambda)^{-1}$; the floor
$w_0\ge 1/(2(B+1))$ is the quantitative form of the proved zero-weight
counterexample (at $w_0=0$ the flux, hence the rate, is $0$).
No comparison against the reversible $(4B^2)^{-1}$ scale is claimed at this
floor — only the displayed explicit lower bound.

**Proof route.** Integrate the proved fixed-$z$ detailed balance/invariance
over $z$; use proved DEO composition invariance on the ladder; insert the
Syed tangent-line/equi-rejection bound; and charge every sweep a
broad-chart proposal probability $\ge w_0$ to pass from ladder round trips to
multi-chart round trips with the factor $w_0$.

**Schematic skeleton.**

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
`Cascade.SplitHarmonicWindow` (finite-precision $f64$ perturbation bound for
mode-centered split-harmonic / smoothed-Picard proximal transitions).

**Proved antecedents.**

- Exact-oracle identities: `Cascade.SplitHarmonicWindow.harmonicStepVec_energy_invariant`,
  `Cascade.SplitHarmonicWindow.splitHarmonicStepVec_reversible`,
  `Cascade.SplitHarmonicWindow.harmonicStepLin_det` ($=1$): in exact
  arithmetic the split-harmonic transition is reversible, energy-conserving
  in its harmonic part, and volume-preserving, so its detailed-balance
  invariance defect is $\gamma_*=0$. This is the exact-oracle side of the
  distinction emphasized for Family 139 in `openai/math`: $\gamma_*=0$ there
  is a statement about the exact transition, not about any floating-point
  implementation of it.
- Rounding infrastructure: `Cascade.CertFloatingPoint.outwardRoundedIntervalSound`
  and `Cascade.CertFloatingPoint.dyadicWideMantissaTruncSound`
  ([source](../Cascade/CertFloatingPoint.lean)). Note the standing convention
  in [`../Cascade/Spec.lean`](../Cascade/Spec.lean): floating point is
  modelled by exact real arithmetic — an $f64$ claim must therefore be
  formalized as a perturbation bound around the exact transition, not by
  pretending Lean `Float` execution *is* the transition.

**Conjecture (to formalize).** Work in mode-centered (whitened) coordinates
$z-z_\star$ with frozen eigenfrequencies $\omega_i\ne0$ on a bounded set
$\|z-z_\star\|\le R$ (no overflow/underflow). Let $\Phi$ be the exact
mode-centered split-harmonic transition
(`Cascade.SplitHarmonicWindow.splitHarmonicStepVec`) or a smoothed-Picard
proximal transition $\Psi$ that is $\kappa$-Lipschitz with $\kappa<1$
(definition to pin). Let $\mathrm{fl}$ be a componentwise rounding model
(definition to pin; **not** a definition hole) satisfying
$|\mathrm{fl}(x)-x|\le u(1+|x|)$ with unit roundoff $u\le 2^{-53}$ for $f64$,
applied after each elementary operation, giving $\hat\Phi,\hat\Psi$. Let
$\gamma_*$ denote the detailed-balance log-ratio invariance defect of the
transition (definition to pin; exact case $\gamma_*=0$ by the antecedents).
Claim, with **explicit** constants $C_1,C_2,C_3$ given as formulas in
$(d,\omega,h,\mathrm{Lip}(g),\kappa,R)$ (a bare existential constant with no
dependence specification is not acceptable):

1. one-step perturbation: $\|\hat\Phi(z)-\Phi(z)\|\le C_1(1+R)\,u$ on the ball;
2. Picard accumulation: $\| \hat z_t-z_\star^\Psi\|\le
   \kappa^t\|\hat z_0-z_\star^\Psi\| + C_2(1+R)\,u/(1-\kappa)$, hence
   $\limsup_t\|\hat z_t-z_\star^\Psi\|\le C_2(1+R)\,u/(1-\kappa)$;
3. finite-precision defect: $\gamma_*^{f64}\le C_3\,u/(1-\kappa)\to0$ as
   $u\to0$, while $\gamma_*^{f64}=0$ cannot hold for all admissible rounding
   realizations — i.e. the exact-oracle $\gamma_*=0$ does not transfer to
   finite precision. The hypothesis $\kappa<1$ is essential (the bound
   blows up exactly through the factor $1/(1-\kappa)$).

**Proof route.** One-step rounding-error propagation through the explicit
harmonic/kick formulas (using energy invariance and unit determinant only for
the exact side); geometric-series accumulation for the $\kappa$-contractive
Picard iteration; transfer of the one-step bound to the log-ratio defect.
Any instantiation of the abstract rounding model by IEEE-754 binary64
semantics must be proved as a separate lemma — it may not be assumed.

**Schematic skeleton.**

```lean
def SplitHarmonicFp64Perturbation : Prop :=
  ∀ (d : ℕ) (ω : Vec d) (hω : ∀ i, ω i ≠ 0) (κ u R : ℝ),
    0 ≤ κ → κ < 1 → 0 < u → u ≤ 2⁻⁵³ → 0 < R →
    ∀ (fl : ℝ → ℝ), (∀ x, |fl x - x| ≤ u * (1 + |x|)) →
    -- exact transition / Picard map, rounding points, and γ_* : to pin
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

Naming note for Challenge 2: the proposal-mass hypothesis ("at least $w_0$ on
the broad chart at every sweep") and the `roundTripRate` definition must be
pinned concretely in the challenge file; the skeleton's arithmetic
conclusion alone is not the challenge — the coupling/flux content is.

---

## References

- `openai/math`, `lean/ComparatorChallenges/README.md` and `*.json` specs;
  `history.md` (`statements_only` workflow).
- [`leanprover/comparator`](https://github.com/leanprover/comparator) —
  configuration format, `landrun`/`lean4export` sandboxing, definition holes.
- [`landrun`](https://github.com/Zouuup/landrun),
  [`lean4export`](https://github.com/leanprover/lean4export).
- [`../../SOTA_FOUNDATIONS.md`](../../SOTA_FOUNDATIONS.md) — complete
  `Cascade` theorem inventory behind the shipped specs;
  [`../Cascade/Audit.lean`](../Cascade/Audit.lean) — axiom audit
  (`lake env lean Cascade/Audit.lean`).
- Syed et al. (2022) round-trip rate bound, as formalized in
  [`../CascadeVNext/Phase3SymmetryNrpt.lean`](../CascadeVNext/Phase3SymmetryNrpt.lean).
