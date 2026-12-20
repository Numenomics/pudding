import Cascade.Specs.EnginePhase1Spec
import Mathlib.Probability.Kernel.Invariance

/-!
# Numenomics Cascade vNext, Phase 2 — frozen formal specification

This file holds **only** data structures, definitions and target statements for the
`numenomics-vnext` and `numenomics-gpu` crates and for the two Phase-1 carry-overs.
Every target theorem is a `def … : Prop` in `CascadeVNext.Spec2`. Each proof module must
prove exactly `theorem X : CascadeVNext.Spec2.X`, so a statement can never be weakened
without editing this file. Edits here are logged as Spec Findings in `VNEXT_REPORT.md`.
`Phase1Spec.lean` stays frozen and is only imported.

Sources, pinned to `Numenomics/numenomics@25a7cae` (branch `feat/cascade-vnext`):

* `crates/numenomics-vnext/src/tce.rs`, `tce/{smc,coupled,cdo,poe,hmc}.rs`
* `crates/numenomics-vnext/src/{state_graph,ilt_csir,sampling}.rs`
* `crates/numenomics-gpu/src/vnext_soa.rs`
* `crates/numenomics-sbi/src/cap.rs` (`block_csir_step`)
* `crates/numenomics-cert-pdmp/src/spdmp.rs` (windowed Sticky Zig-Zag, Sticky BPS)

`VNEXT_SPEC_MAPPING.md` gives the item-by-item table.

Modelling conventions (in addition to those of Phase 1):

* `f64` is exact `ℝ`, except in §6.2, where IEEE arithmetic is a radix-2 precision-`p`
  format with unbounded exponent range and an arbitrary round-to-nearest function.
* Unnormalised densities and importance weights are `ℝ≥0∞`-valued and expectations are
  lower Lebesgue integrals, so no integrability side condition is ever needed.
* A random algorithm step is a Markov kernel; a frozen (non-adaptive) schedule is a `List`.
* Every dimension, particle count, lane count, lag, ladder length, graph and index type is
  arbitrary.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## 1. TCE evidence: frozen-ladder waste-free SMC and Depth-0 IS
(`numenomics-vnext/src/tce.rs`, `tce/smc.rs`, `sampling.rs`) -/

namespace Smc

/-- Equal-weight cloud average `(1 / N) Σ_i f(x_i)`. With `f = G` this is the incremental
weight mean `exp(log_inc)` of `smc_pass`. -/
def avg {E : Type*} {N : ℕ} (f : E → ℝ≥0∞) (x : Fin N → E) : ℝ≥0∞ :=
  (∑ i, f (x i)) / (N : ℝ≥0∞)

/-- One frozen stage of `smc_pass(.., frozen = Some(params), ..)`:
the incremental weight `G = exp((β_t - β_{t-1}) · aux)`, the `P = steps_per_lane` position
kernels of a waste-free chain (`mv p` is `p` frozen HMC transitions, `mv 0` the identity),
and the cloud-to-cloud resample–move kernel `κ` (systematic resampling of `M` ancestors
followed by `mutate`). -/
structure Stage (E : Type*) [MeasurableSpace E] (N P : ℕ) where
  /-- Incremental weight. -/
  G : E → ℝ≥0∞
  /-- Waste-free position kernels. -/
  mv : Fin P → Kernel E E
  /-- Resample–move kernel on clouds. -/
  κ : Kernel (Fin N → E) (Fin N → E)

variable {E : Type*} [MeasurableSpace E] {N P : ℕ}

/-- Conditional unbiasedness of a resample–move step: given the cloud `x`, the expected
average of `f` over the new cloud, times the weight sum, is the weighted sum of the
chain-averaged `f`. Systematic, multinomial, stratified and residual resampling all satisfy
it (see `Spec2.resample_move_of_marginals`). -/
def ResampleMove (G : E → ℝ≥0∞) (mv : Fin P → Kernel E E)
    (κ : Kernel (Fin N → E) (Fin N → E)) : Prop :=
  ∀ (x : Fin N → E) (f : E → ℝ≥0∞), Measurable f →
    (∑ j, G (x j)) * ∫⁻ y, avg f y ∂κ x
      = ∑ j, G (x j) * ((∑ p, ∫⁻ z, f z ∂mv p (x j)) / (P : ℝ≥0∞))

/-- A stage is valid for the incoming unnormalised law `γ`: its mutation kernels leave the
reweighted law `γ · G` invariant, and its resample–move kernel is conditionally unbiased. -/
def Stage.Valid (γ : Measure E) (s : Stage E N P) : Prop :=
  Measurable s.G ∧ IsMarkovKernel s.κ ∧ (∀ p, (s.mv p).Invariant (γ.withDensity s.G))
    ∧ ResampleMove s.G s.mv s.κ

/-- The Feynman–Kac flow of unnormalised laws: `γ_t = γ_{t-1} · G_t`, `γ_0 = q0`. -/
def flow (q0 : Measure E) (stages : List (Stage E N P)) : Measure E :=
  stages.foldl (fun γ s => γ.withDensity s.G) q0

/-- Every stage of the frozen ladder is valid for the law it receives. -/
def ValidLadder : Measure E → List (Stage E N P) → Prop
  | _, [] => True
  | γ, s :: rest => s.Valid γ ∧ ValidLadder (γ.withDensity s.G) rest

/-- One iteration of the `smc_pass` loop on the joint law of `(cloud, Ẑ)`:
`log_z += log_inc`, then `cloud = mutate(resample(cloud))`. -/
def step (s : Stage E N P) (μ : Measure ((Fin N → E) × ℝ≥0∞)) :
    Measure ((Fin N → E) × ℝ≥0∞) :=
  (μ ⊗ₘ (s.κ.comap Prod.fst measurable_fst)).map fun p => (p.2, p.1.2 * avg s.G p.1.1)

/-- Joint law of the final cloud and the evidence estimate `Ẑ = exp(log_z)` of a frozen
production pass started from the cloud law `init`. -/
def run (init : Measure (Fin N → E)) (stages : List (Stage E N P)) :
    Measure ((Fin N → E) × ℝ≥0∞) :=
  stages.foldl (fun μ s => step s μ) (init.map fun x => (x, 1))

end Smc

/-! ## 2. `L`-lag coupled estimator (`numenomics-vnext/src/tce/coupled.rs`) -/

namespace Coupled

/-- The integer count `c(t)` computed by `bias_correction_weight(t, k, m, lag)`:
`j_max = (t - k) / L`, `j_min = max(1, ceil((t - m) / L))`, `count = (j_max + 1) ∸ j_min`. -/
def bcCount (t k m L : ℕ) : ℕ :=
  if t < k + L ∨ m < k then 0
  else ((t - k) / L + 1) - max (if m < t then (t - m + L - 1) / L else 0) 1

/-- `bias_correction_weight(t, k, m, lag) = c(t) / (m - k + 1)`. -/
def bcWeight (t k m L : ℕ) : ℝ := (bcCount t k m L : ℝ) / ((m - k + 1 : ℕ) : ℝ)

/-- The lag-`L` estimator `H_l = h(X_l) + Σ_{j ≥ 1} (h(X_{l+jL}) - h(Y_{l+(j-1)L}))`, with
the sum cut at the meeting time `tau` (the differences vanish from `tau` on). -/
def lagEstimator (x y : ℕ → ℝ) (L tau l : ℕ) : ℝ :=
  x l + ∑ j ∈ Finset.Icc 1 tau,
    if l + j * L < tau then x (l + j * L) - y (l + (j - 1) * L) else 0

end Coupled

/-! ## 3. `StateGraph`: MBAR and weighted GLS (`numenomics-vnext/src/state_graph.rs`) -/

namespace Mbar

variable {S Smp : Type*} [Fintype S] [Fintype Smp]

/-- `Σ_j N_j exp(g_j + u_jn)` with `g = -f`: the denominator of the Rust closure `weights`
(`u j n = log_q[j][n]`, `cnt j = counts[j]`, `f j = ln Z_j`). -/
def denom (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (n : Smp) : ℝ :=
  ∑ j, cnt j * Real.exp (u j n - f j)

/-- `W[n][k] = exp(g_k + u_kn) / Σ_j N_j exp(g_j + u_jn)`. -/
def weight (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (k : S) (n : Smp) : ℝ :=
  Real.exp (u k n - f k) / denom cnt u f n

/-- The MBAR estimating equations `Σ_n W[n][k] = 1` on every sampled state (the zero of
the Rust `grad[k] = N_k col_k - N_k`). -/
def SelfConsistent (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) : Prop :=
  ∀ k, 0 < cnt k → ∑ n, weight cnt u f k n = 1

/-- The convex dual objective of the Rust closure `objective`, in `f = -g`:
`Σ_n ln Σ_j N_j exp(u_jn - f_j) + Σ_j N_j f_j`. -/
def objective (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) : ℝ :=
  ∑ n, Real.log (denom cnt u f n) + ∑ j, cnt j * f j

end Mbar

namespace Gls

variable {V Ed : Type*} [Fintype V] [Fintype Ed] [DecidableEq V]

/-- Oriented incidence of edge `e` at vertex `v`: `+1` at `to`, `-1` at `from`. -/
def inc (src dst : Ed → V) (e : Ed) (v : V) : ℝ :=
  (if dst e = v then 1 else 0) - (if src e = v then 1 else 0)

/-- Edge residual `r - (phi_to - phi_from)` of `StateGraph::solve`. -/
def residual (src dst : Ed → V) (r : Ed → ℝ) (phi : V → ℝ) (e : Ed) : ℝ :=
  r e - (phi (dst e) - phi (src e))

/-- `holonomy_chi2 = Σ_e residual_e² / var_e`. -/
def chi2 (src dst : Ed → V) (r var : Ed → ℝ) (phi : V → ℝ) : ℝ :=
  ∑ e, residual src dst r phi e ^ 2 / var e

/-- The weighted normal equation at vertex `v`: the net weighted residual flux. -/
def normalAt (src dst : Ed → V) (r var : Ed → ℝ) (phi : V → ℝ) (v : V) : ℝ :=
  ∑ e, residual src dst r phi e / var e * inc src dst e v

/-- The weighted graph Laplacian `Bᵀ W B` accumulated into `lap`. -/
def lap (src dst : Ed → V) (var : Ed → ℝ) (v u : V) : ℝ :=
  ∑ e, inc src dst e v * inc src dst e u / var e

/-- The right-hand side `Bᵀ W r` accumulated into `rhs`. -/
def rhs (src dst : Ed → V) (r var : Ed → ℝ) (v : V) : ℝ :=
  ∑ e, r e / var e * inc src dst e v

end Gls

/-! ## 4. Interior Laplace Transport, wall charts and Block CSIR
(`numenomics-vnext/src/ilt_csir.rs`, `numenomics-sbi/src/cap.rs`,
`numenomics-gpu/src/vnext_soa.rs`) -/

namespace Ilt

/-- `ilt_csir::Anchor`: the frozen linearised anchor of one local block of dimension `d`
under `p` global coordinates. -/
structure Anchor (d p : ℕ) where
  /-- Anchor hyperparameters `phi_bar`. -/
  phiBar : Fin p → ℝ
  /-- Conditional mode `x_hat`. -/
  mode : Fin d → ℝ
  /-- `J = d x_hat / d phi`. -/
  jac : Matrix (Fin d) (Fin p) ℝ
  /-- Lower Cholesky factor `B` of the covariance `H⁻¹`. -/
  cholCov : Matrix (Fin d) (Fin d) ℝ
  /-- Diagonal `h_k` of the SoftAbs precision. -/
  hDiag : Fin d → ℝ
  /-- Scale-driven precision `b_kj`. -/
  scalePrec : Matrix (Fin d) (Fin p) ℝ

variable {d p : ℕ}

/-- `Anchor::predict`: `m(phi) = x_hat + J (phi - phi_bar)`. -/
def Anchor.predict (a : Anchor d p) (phi : Fin p → ℝ) (r : Fin d) : ℝ :=
  a.mode r + ∑ c, a.jac r c * (phi c - a.phiBar c)

/-- `h_k(phi) = max(h_k - Σ_j b_kj, 0) + Σ_j b_kj exp(-2 (phi_j - phi_bar_j))`. -/
def Anchor.hAt (a : Anchor d p) (phi : Fin p → ℝ) (k : Fin d) : ℝ :=
  max (a.hDiag k - ∑ j, a.scalePrec k j) 0
    + ∑ j, a.scalePrec k j * Real.exp (-2 * (phi j - a.phiBar j))

/-- `Anchor::scales`: `s_k = sqrt(h_k / h_k(phi))`, and `1` on a row without positive
`b_kj` or with a non-positive `h_k(phi)`. -/
def Anchor.scale (a : Anchor d p) (phi : Fin p → ℝ) (k : Fin d) : ℝ :=
  if (∀ j, a.scalePrec k j ≤ 0) ∨ ¬ 0 < a.hAt phi k then 1
  else Real.sqrt (a.hDiag k / a.hAt phi k)

/-- `d ln s_k / d phi_j = b_kj e_j / h_k(phi)` as `Anchor::scales_grad` returns it. -/
def Anchor.dlnScale (a : Anchor d p) (phi : Fin p → ℝ) (k : Fin d) (j : Fin p) : ℝ :=
  if (∀ j', a.scalePrec k j' ≤ 0) ∨ ¬ 0 < a.hAt phi k then 0
  else a.scalePrec k j * Real.exp (-2 * (phi j - a.phiBar j)) / a.hAt phi k

/-- `Anchor::x_of`: `x = m(phi) + S(phi) B eps`. -/
def Anchor.xOf (a : Anchor d p) (phi : Fin p → ℝ) (eps : Fin d → ℝ) (k : Fin d) : ℝ :=
  a.predict phi k + a.scale phi k * (a.cholCov *ᵥ eps) k

/-- `Anchor::eps_of`: `eps = B⁻¹ S(phi)⁻¹ (x - m(phi))`. -/
def Anchor.epsOf (a : Anchor d p) (phi : Fin p → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  a.cholCov⁻¹ *ᵥ fun k => (x k - a.predict phi k) / a.scale phi k

/-- A usable anchor: positive SoftAbs precision diagonal and an invertible factor `B`. -/
def Anchor.Valid (a : Anchor d p) : Prop := (∀ k, 0 < a.hDiag k) ∧ IsUnit a.cholCov.det

end Ilt

namespace Walls

/-- The one-sided exponential wall chart `ndt = min_rt - exp(u)`. -/
def ndtExp (m u : ℝ) : ℝ := m - Real.exp u

end Walls

namespace Csir

/-- Self-normalised conditional-SIR expectation over the `K` candidates of
`block_csir_step` (slot `0` is the incumbent): `Σ_k (w_k / Σ_j w_j) g(c_k)`. With `g` an
indicator it is the transition probability; with `g` a coordinate it is `rb_mean`. -/
def expect {Θ : Type*} {K : ℕ} (w g : Θ → ℝ≥0∞) (c : Fin K → Θ) : ℝ≥0∞ :=
  ∑ k, w (c k) / (∑ j, w (c j)) * g (c k)

end Csir

/-! ## 5. CDO-Kinetic (`numenomics-vnext/src/tce/cdo.rs`) -/

namespace Cdo

/-- The budgeted production loop of `run_cdo_kinetic_budgeted`: reserve the worst-case
cost `c` of a sweep before running it; stop at the first sweep that does not fit. -/
def budgetedRun {σ : Type*} (cap : ℕ) : ℕ → List (ℕ × (σ → σ)) → σ → σ
  | _, [], s => s
  | reserved, (c, f) :: rest, s =>
      if reserved + c > cap then s else budgetedRun cap (reserved + c) rest (f s)

/-- Number of sweeps the budgeted loop executes: a function of the costs alone. -/
def sweepsDone (cap : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | reserved, c :: rest =>
      if reserved + c > cap then 0 else sweepsDone cap (reserved + c) rest + 1

/-- Acceptance probability `min(1, pi(z + m) / pi(z))` of the lifted ordinal move. -/
def liftAcc (pi : ℤ → ℝ) (z m : ℤ) : ℝ := min 1 (pi (z + m) / pi z)

/-- Prefix sums `s[i] = Σ_{k < i} ws[k]` of `suwa_todo_row`. -/
def pre (ws : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, ws k

/-- The Rust closure `flow` of `suwa_todo_row` (0-based, `ws` already ordered). -/
def flow (n : ℕ) (ws : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max (min (min (min
    (pre ws (i + 1) - (if j = 0 then pre ws n else pre ws j) + ws 0)
    (ws i + ws j - (pre ws (i + 1) - (if j = 0 then pre ws n else pre ws j) + ws 0)))
    (ws i)) (ws j)) 0

end Cdo

/-! ## 6. Feynman-PoE-Bridge, Dekker double-float and velocity-Verlet
(`numenomics-vnext/src/tce/poe.rs`, `numenomics-gpu/src/vnext_soa.rs`) -/

namespace Poe

/-- `PoeModel::log_alpha_ratio`: `Σ_k nu_k ln A_k - S ln Σ_k alpha_k A_k`. -/
def logAlphaRatio {K : Type*} [Fintype K] (nu A alpha : K → ℝ) : ℝ :=
  ∑ k, nu k * Real.log (A k) - (∑ k, nu k) * Real.log (∑ k, alpha k * A k)

end Poe

namespace Dekker

/-- Radix-2 floating-point numbers of precision `p` with unbounded exponent range
(no overflow and no underflow): `m · 2^e` with `|m| < 2^p`. `p = 24` is `f32`. -/
def Fmt (p : ℕ) : Set ℝ := {x | ∃ m e : ℤ, |m| < 2 ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ e}

/-- A round-to-nearest function into `Fmt p`, with any tie-breaking rule. -/
structure IsRN (p : ℕ) (rn : ℝ → ℝ) : Prop where
  /-- Results are representable. -/
  mem : ∀ x, rn x ∈ Fmt p
  /-- Results are nearest. -/
  nearest : ∀ x, ∀ y ∈ Fmt p, |x - rn x| ≤ |x - y|

/-- `DoubleFloat::quick_two_sum` / WGSL `df_quick_two_sum`:
`s = a ⊕ b; e = b ⊖ (s ⊖ a)`. -/
def quickTwoSum (rn : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  (rn (a + b), rn (b - rn (rn (a + b) - a)))

/-- `DoubleFloat::two_sum` / WGSL `df_two_sum`:
`s = a ⊕ b; v = s ⊖ a; e = (a ⊖ (s ⊖ v)) ⊕ (b ⊖ v)`. -/
def twoSum (rn : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  (rn (a + b),
    rn (rn (a - rn (rn (a + b) - rn (rn (a + b) - a))) + rn (b - rn (rn (a + b) - a))))

/-- First low-order addition of `Add for DoubleFloat`: `sum.lo ⊕ tail.hi`. -/
def dfAddC (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ :=
  rn ((twoSum rn a.1 b.1).2 + (twoSum rn a.2 b.2).1)

/-- `mid = quick_two_sum(sum.hi, sum.lo + tail.hi)`. -/
def dfAddV (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  quickTwoSum rn (twoSum rn a.1 b.1).1 (dfAddC rn a b)

/-- Second low-order addition: `mid.lo ⊕ tail.lo`. -/
def dfAddW (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ :=
  rn ((dfAddV rn a b).2 + (twoSum rn a.2 b.2).2)

/-- `Add for DoubleFloat` / WGSL `df_add`. -/
def dfAdd (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)

/-- `Neg for DoubleFloat`. -/
def dfNeg (a : ℝ × ℝ) : ℝ × ℝ := (-a.1, -a.2)

/-- `Sub for DoubleFloat` / WGSL `df_sub`. -/
def dfSub (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ × ℝ := dfAdd rn a (dfNeg b)

/-- WGSL `df_lt`: `d = df_sub(a, b); d.x < 0 || (d.x == 0 && d.y < 0)`. -/
def dfLt (rn : ℝ → ℝ) (a b : ℝ × ℝ) : Prop :=
  (dfSub rn a b).1 < 0 ∨ ((dfSub rn a b).1 = 0 ∧ (dfSub rn a b).2 < 0)

/-- The real number a double-float stands for: `hi + lo` (`DoubleFloat::to_f64`). -/
def val (a : ℝ × ℝ) : ℝ := a.1 + a.2

/-- `DoubleFloat::from_f64`: `hi = x as f32; lo = (x - hi) as f32`. -/
def fromF64 (rn : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (rn x, rn (x - rn x))

/-- The `|a| >= |b|` contracts of the two `quick_two_sum` calls inside `df_add`. -/
def DfContract (rn : ℝ → ℝ) (a b : ℝ × ℝ) : Prop :=
  |dfAddC rn a b| ≤ |(twoSum rn a.1 b.1).1| ∧ |dfAddW rn a b| ≤ |(dfAddV rn a b).1|

/-- The two rounding errors `df_add` commits (its only inexact operations). -/
def dfAddErr (rn : ℝ → ℝ) (a b : ℝ × ℝ) : ℝ :=
  (dfAddC rn a b - ((twoSum rn a.1 b.1).2 + (twoSum rn a.2 b.2).1))
    + (dfAddW rn a b - ((dfAddV rn a b).2 + (twoSum rn a.2 b.2).2))

end Dekker

namespace Verlet

/-- Phase space `(q, p)`. -/
abbrev Phase (ι : Type*) := (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

/-- Momentum kick `p += c · F(q)` with a force that reads the position only
(`kick_prop_momentum`, `kick_symmetric_f32`). -/
def kick (F : (ι → ℝ) → ι → ℝ) (c : ℝ) (z : Phase ι) : Phase ι := (z.1, z.2 + c • F z.1)

/-- Position drift `q += eps · inv_mass · p`. -/
def drift (im : ι → ℝ) (eps : ℝ) (z : Phase ι) : Phase ι := (z.1 + eps • (im * z.2), z.2)

/-- Momentum negation `R`. -/
def flip (z : Phase ι) : Phase ι := (z.1, -z.2)

/-- One kick–drift–kick step. -/
def leapfrog (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (z : Phase ι) : Phase ι :=
  kick F (eps / 2) (drift im eps (kick F (eps / 2) z))

/-- The rollout as the code runs it: a half kick, then `L` times a drift followed by a
full kick (a half kick on the last step). -/
def rollout (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ) (z : Phase ι) : Phase ι :=
  (List.range L).foldl
    (fun z lf => kick F (if lf + 1 = L then eps / 2 else eps) (drift im eps z))
    (kick F (eps / 2) z)

end Verlet

/-! ## 7. Phase-1 carry-overs (`numenomics-cert-pdmp/src/spdmp.rs`) -/

namespace Sched

variable {V S O : Type*}

/-- `f` reads the state only on `A`. -/
def DependsOn (A : Set V) (f : (V → S) → O) : Prop :=
  ∀ σ τ : V → S, (∀ v ∈ A, σ v = τ v) → f σ = f τ

/-- `g` changes the state only on `A`. -/
def WritesWithin (A : Set V) (g : (V → S) → (V → S)) : Prop :=
  ∀ (σ : V → S) (v : V), v ∉ A → g σ v = σ v

/-- `g` both reads and writes only on `A`. -/
def LocalOn (A : Set V) (g : (V → S) → (V → S)) : Prop :=
  WritesWithin A g ∧ ∀ σ τ : V → S, (∀ v ∈ A, σ v = τ v) → ∀ v ∈ A, g σ v = g τ v

/-- The greedy independent-set loop of `run_windowed_parallel_sticky_zigzag`: walk the
candidates in `(t, coord)` order, skip a candidate that is blocked, has a blocked
neighbour or fails the local-minimum test `ok`, otherwise accept it and block
`{c} ∪ N(c)`. -/
def select [DecidableEq V] (nb : V → Finset V) (ok : V → Bool) : List V → Finset V → List V
  | [], _ => []
  | c :: rest, blocked =>
      if c ∈ blocked ∨ (∃ m ∈ nb c, m ∈ blocked) ∨ ok c = false then
        select nb ok rest blocked
      else c :: select nb ok rest (blocked ∪ insert c (nb c))

end Sched

namespace StickyBps

/-- Standard normal density of the BPS velocities. -/
def phi (v : ℝ) : ℝ := Real.exp (-v ^ 2 / 2) / Real.sqrt (2 * π)

/-- `SQRT_2_OVER_PI = E|v|`. -/
def sqrt2OverPi : ℝ := Real.sqrt (2 / π)

/-- Symmetric two-sided Rayleigh(1) density `|v| exp(-v²/2) / 2` of the release velocity
`sign · sqrt(-2 ln u)`. -/
def releaseDensity (v : ℝ) : ℝ := |v| * Real.exp (-v ^ 2 / 2) / 2

/-- Unstick rate `kappa · SQRT_2_OVER_PI` of a frozen coordinate. -/
def unstickRate (kappa : ℝ) : ℝ := kappa * sqrt2OverPi

end StickyBps

/-! ## Target statements -/

namespace Spec2

/-! ### 1. TCE evidence -/

/-- **S1, Feynman–Kac form.** For every frozen ladder, every particle count `N`, every
waste-free chain length `P` and every test function `f`:
`E[Ẑ_T · (1/N) Σ_i f(x_T^i)] = γ_T(f)`. -/
def smc_frozen_feynman_kac : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N P : ℕ} (q0 : Measure E) (init : Measure (Fin N → E))
    [IsProbabilityMeasure init] (stages : List (Smc.Stage E N P)),
    0 < N → 0 < P →
    (∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, Smc.avg f x ∂init = ∫⁻ z, f z ∂q0) →
    Smc.ValidLadder q0 stages →
    ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ p, p.2 * Smc.avg f p.1 ∂(Smc.run init stages) = ∫⁻ z, f z ∂(Smc.flow q0 stages)

/-- **S1.** The product of incremental weight means of a frozen pass is unbiased for the
total mass of the last law of the flow: `E[Ẑ] = γ_T(1)`. -/
def smc_frozen_unbiased : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N P : ℕ} (q0 : Measure E) (init : Measure (Fin N → E))
    [IsProbabilityMeasure init] (stages : List (Smc.Stage E N P)),
    0 < N → 0 < P →
    (∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, Smc.avg f x ∂init = ∫⁻ z, f z ∂q0) →
    Smc.ValidLadder q0 stages →
    ∫⁻ p, p.2 ∂(Smc.run init stages) = Smc.flow q0 stages Set.univ

/-- `initial_cloud`: `N` i.i.d. draws from `q0` have the marginal property the theorems
above ask of the initial cloud. -/
def smc_init_iid : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N : ℕ} (q0 : Measure E) [IsProbabilityMeasure q0],
    0 < N → ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ x, Smc.avg f x ∂(Measure.pi fun _ : Fin N => q0) = ∫⁻ z, f z ∂q0

/-- Waste-free resample–move from marginals. If slot `(m, p)` of the new cloud is the
`p`-th state of the chain started at ancestor `m`, ancestor `m` is particle `j` with
probability `A x m j`, and the resampling scheme is unbiased
(`Σ_m A x m j = M · G(x_j) / Σ_i G(x_i)`), then the stage kernel is a `ResampleMove`. -/
def resample_move_of_marginals : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N M P : ℕ} (G : E → ℝ≥0∞) (mv : Fin P → Kernel E E)
    (κ : Kernel (Fin N → E) (Fin N → E)) (e : Fin M × Fin P ≃ Fin N)
    (A : (Fin N → E) → Fin M → Fin N → ℝ≥0∞),
    0 < P →
    (∀ (x : Fin N → E) (m : Fin M) (p : Fin P) (f : E → ℝ≥0∞), Measurable f →
      ∫⁻ y, f (y (e (m, p))) ∂κ x = ∑ j, A x m j * ∫⁻ z, f z ∂mv p (x j)) →
    (∀ (x : Fin N → E) (j : Fin N), (∑ i, G (x i)) * ∑ m, A x m j = (M : ℝ≥0∞) * G (x j)) →
    Smc.ResampleMove G mv κ

/-- `systematic_resample` is unbiased: with `u ~ U[0, 1)` and the `M` points `(u + k) / M`,
the expected number of points in a cumulative-weight interval `[a, b)` is `M (b - a)`. -/
def systematic_expected_offspring : Prop :=
  ∀ (M : ℕ) (a b : ℝ), 0 < M → 0 ≤ a → a ≤ b → b ≤ 1 →
    ∑ k ∈ Finset.range M,
        volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ (u + k) / M ∈ Set.Ico a b}
      = ENNReal.ofReal (M * (b - a))

/-- Tempering increments `G_t = w^(β_t - β_{t-1})` with `w = π / q0` compose to
`γ_T = q0 · w^(β_T)`. -/
def tempered_flow : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N P : ℕ} (q0 : Measure E) (w : E → ℝ≥0∞)
    (stages : List (Smc.Stage E N P)) (incs : List ℝ),
    Measurable w → (∀ d ∈ incs, 0 ≤ d) →
    stages.map (fun s => s.G) = incs.map (fun (d : ℝ) (x : E) => w x ^ d) →
    Smc.flow q0 stages = q0.withDensity fun x => w x ^ incs.sum

/-- **S1, `evidence_complete` soundness.** A frozen pass that stops at inverse temperature
`β_T = Σ increments` is unbiased for `∫ w^(β_T) dq0`: the evidence `Z = ∫ w dq0` if and
only if it reached `β = 1`, the normaliser of an intermediate tempered law otherwise
(and `1` for a pass that took no step). -/
def smc_tempered_unbiased : Prop :=
  ∀ {E : Type} [MeasurableSpace E] {N P : ℕ} (q0 : Measure E) (init : Measure (Fin N → E))
    [IsProbabilityMeasure init] (w : E → ℝ≥0∞) (stages : List (Smc.Stage E N P))
    (incs : List ℝ),
    0 < N → 0 < P →
    (∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, Smc.avg f x ∂init = ∫⁻ z, f z ∂q0) →
    Smc.ValidLadder q0 stages → Measurable w → (∀ d ∈ incs, 0 ≤ d) →
    stages.map (fun s => s.G) = incs.map (fun (d : ℝ) (x : E) => w x ^ d) →
    ∫⁻ p, p.2 ∂(Smc.run init stages) = ∫⁻ x, w x ^ incs.sum ∂q0
      ∧ (incs.sum = 1 → ∫⁻ p, p.2 ∂(Smc.run init stages) = ∫⁻ x, w x ∂q0)

/-- The island mean `Z = (1/I) Σ_i Z_i` of unbiased island estimates is unbiased. -/
def island_mean_unbiased : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {I : ℕ} (Zi : Fin I → Ω → ℝ≥0∞)
    (Z : ℝ≥0∞),
    0 < I → (∀ i, Measurable (Zi i)) → (∀ i, ∫⁻ ω, Zi i ω ∂P = Z) →
    ∫⁻ ω, (∑ i, Zi i ω) / (I : ℝ≥0∞) ∂P = Z

/-- `log_z = logsumexp(lz) - ln(len)` is the log of the island mean. -/
def island_log_mean : Prop :=
  ∀ {I : ℕ} (lz : Fin I → ℝ), 0 < I →
    Real.exp (Real.log (∑ i, Real.exp (lz i)) - Real.log (I : ℝ))
      = (∑ i, Real.exp (lz i)) / (I : ℝ)

/-- **S2 / S29.** The fresh production Depth-1 batch is unbiased conditionally on every
pilot event `A` (the depth decision) and for every pilot-measurable batch size
(`prod_n = min(n_particles, remaining budget)`), because its draws are independent of the
pilot. -/
def depth0_fresh_unbiased : Prop :=
  ∀ {Ω Pl E : Type} [MeasurableSpace Ω] [MeasurableSpace Pl] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (q0 : Measure E) (w : E → ℝ≥0∞)
    (pilot : Ω → Pl) (nMax : ℕ) (X : Fin nMax → Ω → E) (size : Pl → ℕ) (A : Set Pl),
    Measurable w → Measurable pilot → (∀ i, Measurable (X i)) → Measurable size →
    MeasurableSet A →
    (∀ i, Measure.map (X i) P = q0) → (∀ i, IndepFun pilot (X i) P) →
    (∀ s, 1 ≤ size s ∧ size s ≤ nMax) →
    ∫⁻ ω in pilot ⁻¹' A,
        (∑ i : Fin nMax, if (i : ℕ) < size (pilot ω) then w (X i ω) else 0)
          / (size (pilot ω) : ℝ≥0∞) ∂P
      = (∫⁻ x, w x ∂q0) * P (pilot ⁻¹' A)

/-- **S2, why the pilot batch may not be reported.** A batch that is also used to decide
whether it is reported is biased on the selected event. -/
def depth0_pilot_reuse_biased : Prop :=
  ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (w : Bool → ℝ≥0∞) (A : Set Bool),
    ∫⁻ x, w x ∂P = 1 ∧ P A ≠ 0 ∧ ∫⁻ x in A, w x ∂P ≠ 1 * P A

/-- **F-11.** Conditioning an unbiased evidence estimate on a completion event that
depends on the same randomness (`reached_beta_one` under a data-dependent evaluation
count, or "every pair met before the iteration cap") can bias it. -/
def completion_conditioning_biased : Prop :=
  ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Zhat : Bool → ℝ≥0∞) (C : Set Bool),
    ∫⁻ ω, Zhat ω ∂P = 1 ∧ P C ≠ 0 ∧ (∫⁻ ω in C, Zhat ω ∂P) / P C ≠ 1

/-- Anti-vacuity: a valid one-stage ladder with two particles on a two-point space and a
non-constant incremental weight. -/
def smc_valid_ladder_witness : Prop :=
  ∃ (q0 : Measure Bool) (_ : IsProbabilityMeasure q0) (s : Smc.Stage Bool 2 1),
    Smc.ValidLadder q0 [s] ∧ s.G true ≠ s.G false

/-! ### 2. `L`-lag coupling -/

/-- **S3.** `bias_correction_weight` counts exactly the lag-`L` estimators `H_l`,
`l ∈ [k, m]`, that contain the time-`t` difference, for every lag `L ≥ 1`. -/
def bc_count_exact : Prop :=
  ∀ t k m L : ℕ, 1 ≤ L →
    Coupled.bcCount t k m L
      = ((Finset.Icc k m).filter fun l => l + L ≤ t ∧ L ∣ (t - l)).card

/-- For `L = 1` the count is `min(t - k, m - k + 1)`. -/
def bc_count_lag_one : Prop :=
  ∀ t k m : ℕ, k ≤ m → k + 1 ≤ t → Coupled.bcCount t k m 1 = min (t - k) (m - k + 1)

/-- The `L`-lag telescoping identity behind every `H_l`. -/
def coupled_lag_telescope : Prop :=
  ∀ (a : ℕ → ℝ) (L l J : ℕ),
    a l + ∑ j ∈ Finset.Icc 1 J, (a (l + j * L) - a (l + (j - 1) * L)) = a (l + J * L)

/-- **S3.** Pathwise, for arbitrary paths and every lag: the single-sum estimator the code
accumulates equals the time average of the lag-`L` estimators. -/
def coupled_single_sum_eq_time_average : Prop :=
  ∀ (x y : ℕ → ℝ) (k m L tau : ℕ), 1 ≤ L → k ≤ m →
    (∑ l ∈ Finset.Icc k m, Coupled.lagEstimator x y L tau l) / ((m - k + 1 : ℕ) : ℝ)
      = (∑ l ∈ Finset.Icc k m, x l) / ((m - k + 1 : ℕ) : ℝ)
        + ∑ t ∈ Finset.Ico (k + L) tau, Coupled.bcWeight t k m L * (x t - y (t - L))

/-- The weights telescope: applied to marginal means `a_t` up to a horizon `T`, the
estimator is the average of the latest reachable `a` on each residue chain. -/
def coupled_weights_telescope : Prop :=
  ∀ (a : ℕ → ℝ) (k m L T : ℕ), 1 ≤ L → k ≤ m → m ≤ T →
    (∑ l ∈ Finset.Icc k m, a l) / ((m - k + 1 : ℕ) : ℝ)
        + ∑ t ∈ Finset.Icc (k + L) T, Coupled.bcWeight t k m L * (a t - a (t - L))
      = (∑ l ∈ Finset.Icc k m, a (l + ((T - l) / L) * L)) / ((m - k + 1 : ℕ) : ℝ)

/-- With convergent marginal means the weighted sum converges to the stationary mean. -/
def coupled_weights_limit : Prop :=
  ∀ (a : ℕ → ℝ) (ainf : ℝ) (k m L : ℕ), 1 ≤ L → k ≤ m →
    Filter.Tendsto a Filter.atTop (nhds ainf) →
    Filter.Tendsto
      (fun T : ℕ => (∑ l ∈ Finset.Icc k m, a l) / ((m - k + 1 : ℕ) : ℝ)
        + ∑ t ∈ Finset.Icc (k + L) T, Coupled.bcWeight t k m L * (a t - a (t - L)))
      Filter.atTop (nhds ainf)

/-- **S3, unbiasedness.** Two chains with the same marginals `E h(X_t) = E h(Y_t) = a_t`,
`a_t → a_∞`, that coincide (`X_t = Y_{t-L}`) from a bounded meeting time on: the
time-averaged `L`-lag estimator has expectation exactly `a_∞`. -/
def coupled_unbiased_bounded_meeting : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℕ → Ω → ℝ) (a : ℕ → ℝ) (ainf : ℝ) (k m L Tbar : ℕ),
    1 ≤ L → k ≤ m →
    (∀ t, Integrable (X t) P) → (∀ t, Integrable (Y t) P) →
    (∀ t, ∫ ω, X t ω ∂P = a t) → (∀ t, ∫ ω, Y t ω ∂P = a t) →
    Filter.Tendsto a Filter.atTop (nhds ainf) →
    (∀ ω t, Tbar ≤ t → X t ω = Y (t - L) ω) →
    ∫ ω, ((∑ l ∈ Finset.Icc k m, X l ω) / ((m - k + 1 : ℕ) : ℝ)
        + ∑ t ∈ Finset.Ico (k + L) Tbar,
            Coupled.bcWeight t k m L * (X t ω - Y (t - L) ω)) ∂P
      = ainf

/-- `tv_upper_bound`: `max(0, ceil((tau - L - t) / L))` is the number of lag steps
`j ≥ 1` with `t + jL < tau`. -/
def tv_term_count : Prop :=
  ∀ tau L t : ℕ, 1 ≤ L →
    max 0 ⌈((tau : ℝ) - L - t) / L⌉
      = (((Finset.Icc 1 tau).filter fun j => t + j * L < tau).card : ℤ)

/-! ### 3. MBAR and GLS -/

/-- The MBAR weights are invariant under an additive shift of all `f_k` (the gauge). -/
def mbar_weight_shift_invariant : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ)
    (c : ℝ) (k : S) (n : Smp),
    Mbar.weight cnt u (fun j => f j + c) k n = Mbar.weight cnt u f k n

/-- The dual objective is gauge invariant when the counts sum to the pooled sample size. -/
def mbar_objective_shift_invariant : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ)
    (c : ℝ),
    (∀ j, 0 ≤ cnt j) → (∃ j, 0 < cnt j) → ∑ j, cnt j = (Fintype.card Smp : ℝ) →
    Mbar.objective cnt u (fun j => f j + c) = Mbar.objective cnt u f

/-- The gradient of the dual objective is the estimating-equation residual
`N_k (1 - Σ_n W[n][k])` (the Rust `grad`, in `f = -g`). -/
def mbar_objective_hasDerivAt : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] [DecidableEq S] (cnt : S → ℝ)
    (u : S → Smp → ℝ) (f : S → ℝ) (k : S),
    (∀ j, 0 ≤ cnt j) → (∃ j, 0 < cnt j) →
    HasDerivAt (fun t => Mbar.objective cnt u (Function.update f k t))
      (cnt k * (1 - ∑ n, Mbar.weight cnt u f k n)) (f k)

/-- **Optimality of the fixed point.** A solution of the MBAR self-consistency equations
is a global minimiser of the dual objective. -/
def mbar_selfconsistent_minimizes : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ),
    (∀ j, 0 ≤ cnt j) → (∃ j, 0 < cnt j) → Mbar.SelfConsistent cnt u f →
    ∀ f' : S → ℝ, Mbar.objective cnt u f ≤ Mbar.objective cnt u f'

/-- Conversely, every global minimiser solves the self-consistency equations. -/
def mbar_minimizer_selfconsistent : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ),
    (∀ j, 0 ≤ cnt j) → (∃ j, 0 < cnt j) →
    (∀ f' : S → ℝ, Mbar.objective cnt u f ≤ Mbar.objective cnt u f') →
    Mbar.SelfConsistent cnt u f

/-- The estimating equation in fixed-point form:
`Z_k = Σ_n q_k(x_n) / Σ_j N_j q_j(x_n) / Z_j`. -/
def mbar_fixed_point_form : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ)
    (k : S),
    (∑ n, Mbar.weight cnt u f k n = 1)
      ↔ Real.exp (f k) = ∑ n, Real.exp (u k n) / Mbar.denom cnt u f n

/-- Recovery of an unsampled state (`counts[i] == 0`): the update `g[i] -= ln Σ_n W[n][i]`
solves that state's equation and leaves every other weight unchanged. -/
def mbar_unsampled_recovery : Prop :=
  ∀ {S Smp : Type} [Fintype S] [Fintype Smp] [DecidableEq S] (cnt : S → ℝ)
    (u : S → Smp → ℝ) (f : S → ℝ) (i : S),
    cnt i = 0 → 0 < ∑ n, Mbar.weight cnt u f i n →
    (∑ n, Mbar.weight cnt u
        (Function.update f i (f i + Real.log (∑ n', Mbar.weight cnt u f i n'))) i n = 1)
      ∧ ∀ k, k ≠ i → ∀ n,
          Mbar.weight cnt u
              (Function.update f i (f i + Real.log (∑ n', Mbar.weight cnt u f i n'))) k n
            = Mbar.weight cnt u f k n

/-- Anti-vacuity: two states with different densities and a self-consistent solution. -/
def mbar_selfconsistent_witness : Prop :=
  ∃ (cnt : Fin 2 → ℝ) (u : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ),
    (∀ j, 0 < cnt j) ∧ u 0 ≠ u 1 ∧ Mbar.SelfConsistent cnt u f

/-- The linear system `lap · phi = rhs` of `StateGraph::solve` is the weighted normal
equation at every vertex. -/
def gls_laplacian_eq_normal : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (v : V),
    ∑ u, Gls.lap src dst var v u * phi u - Gls.rhs src dst r var v
      = -Gls.normalAt src dst r var phi v

/-- **Exact cycle-residual orthogonality.** At a GLS solution the weighted residual is
orthogonal to every potential difference supported on the free vertices `F`. -/
def gls_residual_orthogonal : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (F : Set V),
    (∀ v ∈ F, Gls.normalAt src dst r var phi v = 0) →
    ∀ delta : V → ℝ, (∀ v, v ∉ F → delta v = 0) →
      ∑ e, Gls.residual src dst r phi e / var e * (delta (dst e) - delta (src e)) = 0

/-- Pythagoras: any other potential with the same gauge values has a `chi²` larger by the
weighted squared norm of the potential difference. -/
def gls_pythagoras : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (F : Set V),
    (∀ v ∈ F, Gls.normalAt src dst r var phi v = 0) →
    ∀ phi' : V → ℝ, (∀ v, v ∉ F → phi' v = phi v) →
      Gls.chi2 src dst r var phi'
        = Gls.chi2 src dst r var phi
          + ∑ e, ((phi' (dst e) - phi (dst e)) - (phi' (src e) - phi (src e))) ^ 2 / var e

/-- **Optimality of the normal equations**, for every graph (with or without cycles). -/
def gls_normal_equations_optimal : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (F : Set V),
    (∀ e, 0 < var e) → (∀ v ∈ F, Gls.normalAt src dst r var phi v = 0) →
    ∀ phi' : V → ℝ, (∀ v, v ∉ F → phi' v = phi v) →
      Gls.chi2 src dst r var phi ≤ Gls.chi2 src dst r var phi'

/-- Conversely a constrained minimiser satisfies the normal equations on `F`. -/
def gls_minimizer_normal : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (F : Set V),
    (∀ phi' : V → ℝ, (∀ v, v ∉ F → phi' v = phi v) →
      Gls.chi2 src dst r var phi ≤ Gls.chi2 src dst r var phi') →
    ∀ v ∈ F, Gls.normalAt src dst r var phi v = 0

/-- **Gauss–Markov.** With incidence matrix `B` on the free vertices and edge variances
`var`, the GLS estimator `A₀ = (Bᵀ D⁻¹ B)⁻¹ Bᵀ D⁻¹` is unbiased, has covariance
`(Bᵀ D⁻¹ B)⁻¹` (the `cov` of `StateGraph::solve`), and every other linear unbiased
estimator `A` has a covariance that is larger in the Loewner order. -/
def gls_gauss_markov : Prop :=
  ∀ {F Ed : Type} [Fintype F] [Fintype Ed] [DecidableEq F] [DecidableEq Ed]
    (B : Matrix Ed F ℝ) (var : Ed → ℝ) (A : Matrix F Ed ℝ),
    (∀ e, 0 < var e) →
    IsUnit (Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B).det → A * B = 1 →
    ((Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B)⁻¹ * Bᵀ
        * Matrix.diagonal (fun e => (var e)⁻¹)) * B = 1
    ∧ ((Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B)⁻¹ * Bᵀ
          * Matrix.diagonal (fun e => (var e)⁻¹)) * Matrix.diagonal var
        * ((Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B)⁻¹ * Bᵀ
          * Matrix.diagonal (fun e => (var e)⁻¹))ᵀ
        = (Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B)⁻¹
    ∧ (A * Matrix.diagonal var * Aᵀ
        - (Bᵀ * Matrix.diagonal (fun e => (var e)⁻¹) * B)⁻¹).PosSemidef

/-- **Zero holonomy.** At a GLS solution every residual vanishes if and only if the
measured ratios are conservative, that is, lie in the image of the incidence operator
for some potential with the same gauge values. -/
def gls_zero_residual_iff : Prop :=
  ∀ {V Ed : Type} [Fintype V] [Fintype Ed] [DecidableEq V] (src dst : Ed → V)
    (r var : Ed → ℝ) (phi : V → ℝ) (F : Set V),
    (∀ e, 0 < var e) → (∀ v ∈ F, Gls.normalAt src dst r var phi v = 0) →
    ((∀ e, Gls.residual src dst r phi e = 0)
      ↔ ∃ psi : V → ℝ, (∀ v, v ∉ F → psi v = phi v) ∧ ∀ e, r e = psi (dst e) - psi (src e))

/-- Conservative ratios have zero holonomy around every closed walk. -/
def gls_conservative_zero_holonomy : Prop :=
  ∀ {V Ed : Type} (src dst : Ed → V) (r : Ed → ℝ) (psi : V → ℝ) (n : ℕ) (walk : ℕ → V)
    (e : ℕ → Ed) (s : ℕ → ℝ),
    (∀ e', r e' = psi (dst e') - psi (src e')) →
    (∀ i, i < n →
      (s i = 1 ∧ src (e i) = walk i ∧ dst (e i) = walk (i + 1))
        ∨ (s i = -1 ∧ dst (e i) = walk i ∧ src (e i) = walk (i + 1))) →
    walk n = walk 0 →
    ∑ i ∈ Finset.range n, s i * r (e i) = 0

/-- Anti-vacuity: a triangle with inconsistent unit-variance edges `0→1`, `1→2`, `0→2`,
all measured as `1`. With vertex `0` as the gauge, `phi = (0, 2/3, 4/3)` solves the normal
equations and the holonomy is `chi² = 1/3`. -/
def gls_triangle_witness : Prop :=
  ∃ (src dst : Fin 3 → Fin 3) (phi : Fin 3 → ℝ),
    (∀ v ∈ ({1, 2} : Set (Fin 3)),
        Gls.normalAt src dst (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) phi v = 0)
      ∧ phi 0 = 0
      ∧ Gls.chi2 src dst (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) phi = 1 / 3

/-! ### 4. ILT, wall charts, Block CSIR -/

/-- The anchor scales are strictly positive. -/
def ilt_scale_pos : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (k : Fin d),
    0 < a.hDiag k → 0 < a.scale phi k

/-- A prior-dominated coordinate is non-centred exactly: if all of `h_k` is driven by the
log-scale global `phi_j`, then `s_k = exp(phi_j - phi_bar_j) = tau_j / tau_bar_j`. -/
def ilt_scale_prior_dominated : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (k : Fin d) (j : Fin p),
    0 < a.hDiag k → a.scalePrec k j = a.hDiag k → (∀ j', j' ≠ j → a.scalePrec k j' = 0) →
    a.scale phi k = Real.exp (phi j - a.phiBar j)

/-- The anchor map is affine in `eps` with linear part `S(phi) B`. -/
def ilt_x_affine : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (eps : Fin d → ℝ),
    a.xOf phi eps
      = fun k => a.predict phi k + ((Matrix.diagonal (a.scale phi) * a.cholCov) *ᵥ eps) k

/-- `eps_of` and `x_of` are mutually inverse for every `phi`. -/
def ilt_eps_x_inverse : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ), a.Valid →
    (∀ eps, a.epsOf phi (a.xOf phi eps) = eps) ∧ (∀ x, a.xOf phi (a.epsOf phi x) = x)

/-- **Bijectivity** of the joint anchor map `(phi, eps) ↦ (phi, x)`. -/
def ilt_joint_bijective : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p), a.Valid →
    Function.Bijective fun z : (Fin p → ℝ) × (Fin d → ℝ) => (z.1, a.xOf z.1 z.2)

/-- The Jacobian of the joint map is block triangular, so its determinant is
`det(S B) = (Π_k s_k) det B` whatever the `phi`-derivative block `C` is. -/
def ilt_block_jacobian_det : Prop :=
  ∀ {d p : ℕ} (s : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin p) ℝ),
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 C (Matrix.diagonal s * B)).det
      = (∏ k, s k) * B.det

/-- **Exact log-Jacobian**: `ln |det(S(phi) B)| = Σ_k ln s_k(phi) + ln |det B|`. The code
adds `Σ_k ln s_k` and drops the constant. -/
def ilt_log_det : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ), a.Valid →
    Real.log |(Matrix.diagonal (a.scale phi) * a.cholCov).det|
      = ∑ k, Real.log (a.scale phi k) + Real.log |a.cholCov.det|

/-- Change of variables: the pulled-back density of `eps` is the density of `x` times
`|det(S(phi) B)|`. -/
def ilt_pullback_integral : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ), a.Valid →
    ∀ f : (Fin d → ℝ) → ℝ,
      ∫ x, f x = |(∏ k, a.scale phi k) * a.cholCov.det| * ∫ eps, f (a.xOf phi eps)

/-- `scales_grad` returns the derivative of `ln s_k` in every global coordinate. -/
def ilt_dln_scale : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (k : Fin d) (j : Fin p),
    0 < a.hDiag k → (∀ j', 0 ≤ a.scalePrec k j') →
    HasDerivAt (fun t => Real.log (a.scale (Function.update phi j t) k))
      (a.dlnScale phi k j) (phi j)

/-- Anti-vacuity: a valid anchor with a non-diagonal factor and a scale-driven row. -/
def ilt_anchor_valid_witness : Prop :=
  ∃ a : Ilt.Anchor 2 1, a.Valid ∧ a.cholCov 1 0 ≠ 0 ∧ a.scale (fun _ => 1) 0 ≠ 1

/-- The exponential wall chart is a bijection of `ℝ` onto `(-∞, min_rt)`. -/
def exp_wall_bijection : Prop :=
  ∀ m : ℝ, Set.BijOn (Walls.ndtExp m) Set.univ (Set.Iio m)

/-- Its derivative is `-exp(u)`, so its log-Jacobian is `u`. -/
def exp_wall_deriv : Prop :=
  ∀ m u : ℝ, HasDerivAt (Walls.ndtExp m) (-Real.exp u) u ∧ Real.log |-Real.exp u| = u

/-- Pull-back of an integral over `(-∞, min_rt)` through the exponential wall chart. -/
def exp_wall_pullback : Prop :=
  ∀ (m : ℝ) (f : ℝ → ℝ),
    ∫ t in Set.Iio m, f t = ∫ u, Real.exp u * f (Walls.ndtExp m u)

/-- **Wall chart ∘ ILT.** The coordinatewise wall chart of Phase 1 after the anchor map
is a bijection of `eps`-space onto the open box `Π_k (0, m_k)`. -/
def wall_ilt_composite_bijective : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (m : Fin d → ℝ),
    a.Valid → (∀ k, 0 < m k) →
    Set.BijOn (fun (eps : Fin d → ℝ) (k : Fin d) => Walls.ndt (m k) (a.xOf phi eps k))
      Set.univ (Set.univ.pi fun k => Set.Ioo 0 (m k))

/-- Log-Jacobian of the composite at chart coordinates `h`: the chart terms
`ln(m_k sigmoid(h_k) sigmoid(-h_k))` add to the ILT terms. -/
def wall_ilt_log_jacobian : Prop :=
  ∀ {d p : ℕ} (a : Ilt.Anchor d p) (phi : Fin p → ℝ) (m h : Fin d → ℝ),
    a.Valid → (∀ k, 0 < m k) →
    Real.log |(Matrix.diagonal (fun k => m k * Real.sigmoid (h k) * Real.sigmoid (-h k))
        * (Matrix.diagonal (a.scale phi) * a.cholCov)).det|
      = ∑ k, (Real.log (m k) + Real.log (Real.sigmoid (h k))
            + Real.log (Real.sigmoid (-h k)))
        + ∑ k, Real.log (a.scale phi k) + Real.log |a.cholCov.det|

/-- **S14.** With a frozen number `n + 1` of candidates the Block CSIR kernel leaves the
block target `w · Q` invariant (and `rb_mean` is unbiased at stationarity), for every
test function `g` and every `n`. -/
def block_csir_invariant : Prop :=
  ∀ {Θ : Type} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (w g : Θ → ℝ≥0∞) (n : ℕ),
    Measurable w → Measurable g → (∀ x, w x ≠ ⊤) →
    ∫⁻ x, w x * ∫⁻ fresh, Csir.expect w g (Fin.cons x fresh : Fin (n + 1) → Θ)
          ∂(Measure.pi fun _ : Fin n => Q) ∂Q
      = ∫⁻ x, w x * g x ∂Q

/-- **S14, why `K` must be frozen.** A candidate count that depends on the incumbent
breaks invariance. -/
def block_csir_state_dependent_k_breaks : Prop :=
  ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (w g : Bool → ℝ≥0∞) (n : Bool → ℕ),
    (∀ x, w x ≠ ⊤) ∧
    ∫⁻ x, w x * ∫⁻ fresh, Csir.expect w g (Fin.cons x fresh : Fin (n x + 1) → Bool)
          ∂(Measure.pi fun _ : Fin (n x) => Q) ∂Q
      ≠ ∫⁻ x, w x * g x ∂Q

/-- **S19.** The block evidence estimate over the fresh slots `1..K` only is unbiased. -/
def block_csir_fresh_evidence_unbiased : Prop :=
  ∀ {Θ : Type} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (w : Θ → ℝ≥0∞) (n : ℕ),
    Measurable w → 0 < n →
    ∫⁻ fresh, (∑ k, w (fresh k)) / (n : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n => Q)
      = ∫⁻ x, w x ∂Q

/-- **S19, the incumbent contaminates.** Averaging over all `n + 1` slots with a
stationary incumbent (law `w · Q`, unnormalised) gives `(∫ w² + n (∫ w)²) / (n + 1)`
instead of `(∫ w)²`: an upward bias of `Z χ² / K` after normalisation. -/
def block_csir_incumbent_bias : Prop :=
  ∀ {Θ : Type} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (w : Θ → ℝ≥0∞) (n : ℕ),
    Measurable w →
    ∫⁻ x, w x * ∫⁻ fresh, (w x + ∑ k, w (fresh k)) / ((n : ℝ≥0∞) + 1)
          ∂(Measure.pi fun _ : Fin n => Q) ∂Q
      = (∫⁻ x, w x ^ 2 ∂Q + (n : ℝ≥0∞) * (∫⁻ x, w x ∂Q) ^ 2) / ((n : ℝ≥0∞) + 1)

/-! ### 5. CDO-Kinetic -/

/-- **S30.** One sweep `K_x^{1/2} ∘ K_ord ∘ K_cat ∘ K_x^{1/2}` of invariant kernels is
invariant (first `Kx1`, then `Kord`, then `Kcat`, then `Kx2`). -/
def cdo_sweep_invariant : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (Kx1 Kord Kcat Kx2 : Kernel X X)
    [IsMarkovKernel Kx1] [IsMarkovKernel Kord] [IsMarkovKernel Kcat] [IsMarkovKernel Kx2],
    Kx1.Invariant μ → Kord.Invariant μ → Kcat.Invariant μ → Kx2.Invariant μ →
    (Kx2 ∘ₖ (Kcat ∘ₖ (Kord ∘ₖ Kx1))).Invariant μ

/-- **S30.** Any frozen (state-independent) schedule of production sweeps is invariant. -/
def cdo_production_invariant : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (sweeps : List (Kernel X X)),
    (∀ K ∈ sweeps, IsMarkovKernel K ∧ K.Invariant μ) →
    (sweeps.foldl (fun acc K => K ∘ₖ acc) Kernel.id).Invariant μ

/-- **S30.** The budgeted production loop runs a prefix of the unbudgeted schedule whose
length depends on the reserved costs only, never on the chain state. -/
def cdo_budget_prefix : Prop :=
  ∀ {σ : Type} (cap reserved : ℕ) (sweeps : List (ℕ × (σ → σ))) (s : σ),
    Cdo.budgetedRun cap reserved sweeps s
      = ((sweeps.take (Cdo.sweepsDone cap reserved (sweeps.map Prod.fst))).map
          Prod.snd).foldl (fun s f => f s) s

/-- The lifted acceptance is a probability. -/
def lifted_ordinal_acc_range : Prop :=
  ∀ (pi : ℤ → ℝ) (z m : ℤ), (∀ z, 0 ≤ pi z) →
    0 ≤ Cdo.liftAcc pi z m ∧ Cdo.liftAcc pi z m ≤ 1

/-- Skew detailed balance of the lifted move: the forward flow `(z, m) → (z + m, m)` equals
the flow `(z + m, -m) → (z, -m)`. -/
def lifted_ordinal_skew_balance : Prop :=
  ∀ (pi : ℤ → ℝ) (z m : ℤ), (∀ z, 0 ≤ pi z) →
    pi z * Cdo.liftAcc pi z m = pi (z + m) * Cdo.liftAcc pi (z + m) (-m)

/-- **Global balance of the lifted ordinal kernel** for `pi × Unif{-1, +1}`: the inflow
into `(z, m)` from the accepted move out of `(z - m, m)` and from the rejected move (the
flip) out of `(z, -m)` is `pi(z)`. A value outside `[lo, hi]` has `pi = 0`. -/
def lifted_ordinal_global_balance : Prop :=
  ∀ (pi : ℤ → ℝ) (z m : ℤ), (∀ z, 0 ≤ pi z) →
    pi (z - m) * Cdo.liftAcc pi (z - m) m + pi z * (1 - Cdo.liftAcc pi z (-m)) = pi z

/-- Suwa–Todo rows sum to the source weight, for every ordering of the weights. -/
def suwa_todo_row_sum : Prop :=
  ∀ (n : ℕ) (ws : ℕ → ℝ) (i : ℕ), (∀ k, 0 ≤ ws k) → i < n →
    ∑ j ∈ Finset.range n, Cdo.flow n ws i j = ws i

/-- Suwa–Todo columns sum to the destination weight, for every ordering. -/
def suwa_todo_col_sum : Prop :=
  ∀ (n : ℕ) (ws : ℕ → ℝ) (j : ℕ), (∀ k, 0 ≤ ws k) → j < n →
    ∑ i ∈ Finset.range n, Cdo.flow n ws i j = ws j

/-- **Global balance of `suwa_todo_row`**: the row `flow(i, ·) / ws[i]` is a probability
vector and the weights are stationary. -/
def suwa_todo_global_balance : Prop :=
  ∀ (n : ℕ) (ws : ℕ → ℝ), (∀ k, 0 ≤ ws k) → (∀ k, k < n → 0 < ws k) →
    (∀ i, i < n → ∑ j ∈ Finset.range n, Cdo.flow n ws i j / ws i = 1)
      ∧ (∀ j, j < n → ∑ i ∈ Finset.range n, ws i * (Cdo.flow n ws i j / ws i) = ws j)

/-- **Rejection-free.** With the largest weight first, no state other than the first keeps
its value, and the first keeps it with flow `max(2 w_max - Σ w, 0)`. -/
def suwa_todo_rejection_free : Prop :=
  ∀ (n : ℕ) (ws : ℕ → ℝ), (∀ k, 0 ≤ ws k) → (∀ k, k < n → ws k ≤ ws 0) →
    (∀ i, 1 ≤ i → i < n → Cdo.flow n ws i i = 0)
      ∧ (1 ≤ n → Cdo.flow n ws 0 0 = max (2 * ws 0 - Cdo.pre ws n) 0)

/-- Global balance in the original (unsorted) indices, through the `order` permutation. -/
def suwa_todo_perm_balance : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), (∀ a, 0 ≤ w a) →
    ∀ b : Fin n,
      ∑ a : Fin n,
          Cdo.flow n (fun k => if h : k < n then w (σ ⟨k, h⟩) else 0)
            (σ.symm a).val (σ.symm b).val
        = w b

/-! ### 6. PoE bridge, double-float, velocity-Verlet -/

/-- `log_alpha_ratio` is the log of `p(alpha | theta) / Dir(alpha; nu)`
`= Π_k A_k^{nu_k} / (Σ_k alpha_k A_k)^S`. -/
def poe_log_alpha_ratio : Prop :=
  ∀ {K : Type} [Fintype K] (nu A alpha : K → ℝ), (∀ k, 0 < A k) → 0 < ∑ k, alpha k * A k →
    Real.log ((∏ k, A k ^ nu k) / (∑ k, alpha k * A k) ^ (∑ k, nu k))
      = Poe.logAlphaRatio nu A alpha

/-- `PoeModel::conditional`: `Σ_k w_k Q_k(theta)` is one quadratic form around
`m = P_alpha⁻¹ b_alpha` plus the constant `c_alpha = c - mᵀ b_alpha`. -/
def poe_quadratic_completion : Prop :=
  ∀ {K : Type} [Fintype K] {d : ℕ} (wt : K → ℝ) (Pk : K → Matrix (Fin d) (Fin d) ℝ)
    (mu : K → Fin d → ℝ) (m theta : Fin d → ℝ),
    (∀ k, (Pk k)ᵀ = Pk k) →
    (∑ k, wt k • Pk k) *ᵥ m = ∑ k, wt k • (Pk k *ᵥ mu k) →
    ∑ k, wt k * ((theta - mu k) ⬝ᵥ (Pk k *ᵥ (theta - mu k)))
      = (theta - m) ⬝ᵥ ((∑ k, wt k • Pk k) *ᵥ (theta - m))
        + (∑ k, wt k * (mu k ⬝ᵥ (Pk k *ᵥ mu k)) - m ⬝ᵥ ∑ k, wt k • (Pk k *ᵥ mu k))

/-- `c_alpha ≥ 0` for positive semidefinite experts: the `.max(0.0)` clamp is inactive. -/
def poe_c_alpha_nonneg : Prop :=
  ∀ {K : Type} [Fintype K] {d : ℕ} (wt : K → ℝ) (Pk : K → Matrix (Fin d) (Fin d) ℝ)
    (mu : K → Fin d → ℝ) (m : Fin d → ℝ),
    (∀ k, 0 ≤ wt k) → (∀ k, (Pk k).PosSemidef) →
    (∑ k, wt k • Pk k) *ᵥ m = ∑ k, wt k • (Pk k *ᵥ mu k) →
    0 ≤ ∑ k, wt k * (mu k ⬝ᵥ (Pk k *ᵥ mu k)) - m ⬝ᵥ ∑ k, wt k • (Pk k *ᵥ mu k)

/-- **Feynman-PoE-Bridge, two-rung unbiasedness.** For every rung-0 density `r0` with full
support and every normalised conditional `pc(· | theta)`, the bridge weight
`pi(theta) pc(alpha | theta) / r0(alpha, theta)` has expectation `Z = ∫ pi` under `r0`:
the estimator is unbiased for any fitted experts. -/
def poe_bridge_unbiased : Prop :=
  ∀ {A Θ : Type} [MeasurableSpace A] [MeasurableSpace Θ] (lam : Measure A) (nu : Measure Θ)
    [SFinite lam] [SFinite nu] (r0 : A × Θ → ℝ≥0∞) (tgt : Θ → ℝ≥0∞) (pc : A × Θ → ℝ≥0∞),
    Measurable r0 → Measurable tgt → Measurable pc →
    (∀ z, r0 z ≠ 0) → (∀ z, r0 z ≠ ⊤) → (∀ θ, ∫⁻ a, pc (a, θ) ∂lam = 1) →
    ∫⁻ z, tgt z.2 * pc z / r0 z ∂((lam.prod nu).withDensity r0) = ∫⁻ θ, tgt θ ∂nu

/-- `poe_bridge_is`: the mean bridge weight of `n` rung-0 draws is unbiased. -/
def poe_bridge_batch_unbiased : Prop :=
  ∀ {Ω A Θ : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Θ]
    (P : Measure Ω) (lam : Measure A) (nu : Measure Θ) [SFinite lam] [SFinite nu]
    (r0 : A × Θ → ℝ≥0∞) (tgt : Θ → ℝ≥0∞) (pc : A × Θ → ℝ≥0∞) (n : ℕ)
    (D : Fin n → Ω → A × Θ),
    Measurable r0 → Measurable tgt → Measurable pc →
    (∀ z, r0 z ≠ 0) → (∀ z, r0 z ≠ ⊤) → (∀ θ, ∫⁻ a, pc (a, θ) ∂lam = 1) →
    0 < n → (∀ i, Measurable (D i)) →
    (∀ i, Measure.map (D i) P = (lam.prod nu).withDensity r0) →
    ∫⁻ ω, (∑ i, tgt (D i ω).2 * pc (D i ω) / r0 (D i ω)) / (n : ℝ≥0∞) ∂P
      = ∫⁻ θ, tgt θ ∂nu

/-- The rounding error of a floating-point addition is itself a floating-point number. -/
def rn_error_representable : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ, a ∈ Dekker.Fmt p → b ∈ Dekker.Fmt p → a + b - rn (a + b) ∈ Dekker.Fmt p

/-- Sterbenz: `y/2 ≤ x ≤ 2y` makes `x - y` exactly representable. -/
def sterbenz : Prop :=
  ∀ (p : ℕ) (x y : ℝ), x ∈ Dekker.Fmt p → y ∈ Dekker.Fmt p → y / 2 ≤ x → x ≤ 2 * y →
    x - y ∈ Dekker.Fmt p

/-- **`QuickTwoSum` is error free** under its contract `|a| ≥ |b|`:
`hi + lo = a + b` exactly, with `hi = fl(a + b)`. -/
def quick_two_sum_exact : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ, a ∈ Dekker.Fmt p → b ∈ Dekker.Fmt p → |b| ≤ |a| →
      (Dekker.quickTwoSum rn a b).1 + (Dekker.quickTwoSum rn a b).2 = a + b
        ∧ (Dekker.quickTwoSum rn a b).1 = rn (a + b)

/-- **`TwoSum` is error free** for all floating-point `a`, `b`, with no magnitude
assumption: `hi + lo = a + b` exactly, with `hi = fl(a + b)`. -/
def two_sum_exact : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ, a ∈ Dekker.Fmt p → b ∈ Dekker.Fmt p →
      (Dekker.twoSum rn a b).1 + (Dekker.twoSum rn a b).2 = a + b
        ∧ (Dekker.twoSum rn a b).1 = rn (a + b)

/-- **`df_add` error identity.** Under the two `quick_two_sum` contracts the result
stands for the exact sum plus the two low-order rounding errors, and nothing else. -/
def df_add_error_identity : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ × ℝ, a.1 ∈ Dekker.Fmt p → a.2 ∈ Dekker.Fmt p → b.1 ∈ Dekker.Fmt p →
      b.2 ∈ Dekker.Fmt p → Dekker.DfContract rn a b →
      Dekker.val (Dekker.dfAdd rn a b)
        = Dekker.val a + Dekker.val b + Dekker.dfAddErr rn a b

/-- `df_add` of two single floats is `two_sum` and is exact, unconditionally. -/
def df_add_single_exact : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ x y : ℝ, x ∈ Dekker.Fmt p → y ∈ Dekker.Fmt p →
      Dekker.dfAdd rn (x, 0) (y, 0) = Dekker.twoSum rn x y
        ∧ Dekker.val (Dekker.dfAdd rn (x, 0) (y, 0)) = x + y

/-- `df_sub` of two single floats is exact, unconditionally. -/
def df_sub_single_exact : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ x y : ℝ, x ∈ Dekker.Fmt p → y ∈ Dekker.Fmt p →
      Dekker.val (Dekker.dfSub rn (x, 0) (y, 0)) = x - y

/-- The lexicographic sign test reads the exact sign of a normalised double-float. -/
def df_normalized_sign : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ hi lo : ℝ, lo ∈ Dekker.Fmt p → hi = rn (hi + lo) →
      ((hi < 0 ∨ (hi = 0 ∧ lo < 0)) ↔ hi + lo < 0)

/-- **`df_lt` reads the exact sign** of the double-float difference it computes. -/
def df_lt_exact_sign : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ × ℝ, Dekker.DfContract rn a (Dekker.dfNeg b) →
      (Dekker.dfLt rn a b ↔ Dekker.val (Dekker.dfSub rn a b) < 0)

/-- `df_lt` on single floats is the exact comparison. -/
def df_lt_single_exact : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ x y : ℝ, x ∈ Dekker.Fmt p → y ∈ Dekker.Fmt p →
      (Dekker.dfLt rn (x, 0) (y, 0) ↔ x < y)

/-- **`df_lt` is the exact comparison** whenever the two low-order rounding errors of the
subtraction are smaller than the true difference. -/
def df_lt_exact_of_small_error : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ a b : ℝ × ℝ, a.1 ∈ Dekker.Fmt p → a.2 ∈ Dekker.Fmt p → b.1 ∈ Dekker.Fmt p →
      b.2 ∈ Dekker.Fmt p → Dekker.DfContract rn a (Dekker.dfNeg b) →
      |Dekker.dfAddErr rn a (Dekker.dfNeg b)| < |Dekker.val a - Dekker.val b| →
      (Dekker.dfLt rn a b ↔ Dekker.val a < Dekker.val b)

/-- `from_f64` is exact if and only if the rounding residual `x - fl(x)` is representable. -/
def from_f64_exact_iff : Prop :=
  ∀ (p : ℕ) (rn : ℝ → ℝ), 1 ≤ p → Dekker.IsRN p rn →
    ∀ x : ℝ, (Dekker.val (Dekker.fromF64 rn x) = x ↔ x - rn x ∈ Dekker.Fmt p)

/-- **F-12.** `DoubleFloat::from_f64` truncates: the `f64` number `1 + 2⁻²⁴ + 2⁻⁵²` is not
recovered from its `f32` pair, under every round-to-nearest. -/
def from_f64_truncates : Prop :=
  ∀ rn : ℝ → ℝ, Dekker.IsRN 24 rn →
    ((1 : ℝ) + 2 ^ (-24 : ℤ) + 2 ^ (-52 : ℤ)) ∈ Dekker.Fmt 53
      ∧ Dekker.val (Dekker.fromF64 rn ((1 : ℝ) + 2 ^ (-24 : ℤ) + 2 ^ (-52 : ℤ)))
          ≠ (1 : ℝ) + 2 ^ (-24 : ℤ) + 2 ^ (-52 : ℤ)

/-- Anti-vacuity: a round-to-nearest function exists for every precision. -/
def exists_isRN : Prop := ∀ p : ℕ, 1 ≤ p → ∃ rn : ℝ → ℝ, Dekker.IsRN p rn

/-- The rollout the code runs is `L` kick–drift–kick steps. -/
def verlet_rollout_eq_iterate : Prop :=
  ∀ {ι : Type} (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ) (z : Verlet.Phase ι),
    1 ≤ L → Verlet.rollout F im eps L z = (Verlet.leapfrog F im eps)^[L] z

/-- One step is reversible under momentum negation for **every** position-only force. -/
def verlet_step_reversible : Prop :=
  ∀ {ι : Type} (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (z : Verlet.Phase ι),
    Verlet.flip (Verlet.leapfrog F im eps (Verlet.flip (Verlet.leapfrog F im eps z))) = z

/-- **S32.** `R ∘ Φ ∘ R ∘ Φ = id` for the whole rollout and every position-only force,
whether or not it is a gradient (`f32` forces, `f64` substitution on overflow). -/
def verlet_rollout_reversible : Prop :=
  ∀ {ι : Type} (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ) (z : Verlet.Phase ι),
    1 ≤ L →
    Verlet.flip (Verlet.rollout F im eps L (Verlet.flip (Verlet.rollout F im eps L z))) = z

/-- The rollout preserves phase-space volume for every measurable position-only force. -/
def verlet_volume_preserving : Prop :=
  ∀ {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (im : Fin d → ℝ) (eps : ℝ) (L : ℕ),
    Measurable F →
    MeasurePreserving (Verlet.rollout F im eps L)
      (volume : Measure (Verlet.Phase (Fin d))) volume

/-- **S32, why the force must read the position only.** A force rule that looks at the
momentum direction breaks reversibility. -/
def verlet_direction_dependent_not_reversible : Prop :=
  ∃ (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
    (fun y : ℝ × ℝ => (y.1, -y.2))
        ((fun y : ℝ × ℝ =>
            ((y.1 + (y.2 + 1 / 2 * F y)),
              (y.2 + 1 / 2 * F y) + 1 / 2 * F (y.1 + (y.2 + 1 / 2 * F y), y.2 + 1 / 2 * F y)))
          ((fun y : ℝ × ℝ => (y.1, -y.2))
            ((fun y : ℝ × ℝ =>
                ((y.1 + (y.2 + 1 / 2 * F y)),
                  (y.2 + 1 / 2 * F y)
                    + 1 / 2 * F (y.1 + (y.2 + 1 / 2 * F y), y.2 + 1 / 2 * F y))) z)))
      ≠ z

/-- Metropolis–Hastings with a deterministic volume-preserving involution `Ψ` leaves the
density `ρ` invariant: mass `min(ρ(z), ρ(Ψ z))` moves to `Ψ z`, the rest stays. -/
def mh_involution_invariant : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (Ψ : X → X) (ρ g : X → ℝ≥0∞),
    MeasurePreserving Ψ μ μ → (∀ z, Ψ (Ψ z) = z) → Measurable ρ → Measurable g →
    ∫⁻ z, (min (ρ z) (ρ (Ψ z)) * g (Ψ z) + (ρ z - min (ρ z) (ρ (Ψ z))) * g z) ∂μ
      = ∫⁻ z, ρ z * g z ∂μ

/-- **S32, exactness.** The mixed-precision HMC proposal `Ψ = R ∘ rollout` with any
measurable position-only force, accepted with the exact energy ratio, leaves every phase
density invariant. -/
def verlet_mh_exact : Prop :=
  ∀ {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (im : Fin d → ℝ) (eps : ℝ) (L : ℕ)
    (ρ g : Verlet.Phase (Fin d) → ℝ≥0∞),
    1 ≤ L → Measurable F → Measurable ρ → Measurable g →
    ∫⁻ z, (min (ρ z) (ρ (Verlet.flip (Verlet.rollout F im eps L z)))
              * g (Verlet.flip (Verlet.rollout F im eps L z))
            + (ρ z - min (ρ z) (ρ (Verlet.flip (Verlet.rollout F im eps L z)))) * g z)
      = ∫⁻ z, ρ z * g z

/-! ### 7. Phase-1 carry-overs -/

/-- A deferred evaluation is stable: a read on `A` is not changed by a write on a
disjoint `B`. -/
def sched_eval_stable : Prop :=
  ∀ {V S O : Type} (A B : Set V) (f : (V → S) → O) (g : (V → S) → (V → S)),
    Sched.DependsOn A f → Sched.WritesWithin B g → Disjoint A B → ∀ σ, f (g σ) = f σ

/-- **F-9, one windowed round is the sequential engine.** If every evaluation reads its
closed neighbourhood only, every commit writes its closed neighbourhood only, and the
selected events have pairwise disjoint closed neighbourhoods, then evaluating all of them
on the pre-round snapshot and committing in order gives exactly the state of evaluating
and committing one at a time. -/
def sched_round_eq_sequential : Prop :=
  ∀ {V S O : Type} (nb : V → Set V) (eval : V → (V → S) → O)
    (commit : V → O → (V → S) → (V → S)) (cs : List V) (σ0 : V → S),
    (∀ c, Sched.DependsOn (nb c) (eval c)) → (∀ c o, Sched.WritesWithin (nb c) (commit c o)) →
    cs.Pairwise (fun a b => Disjoint (nb a) (nb b)) →
    (cs.map fun c => (c, eval c σ0)).foldl (fun σ co => commit co.1 co.2 σ) σ0
      = cs.foldl (fun σ c => commit c (eval c σ) σ) σ0

/-- **F-9.** The greedy loop selects events with pairwise disjoint closed neighbourhoods:
a 2-hop independent set. -/
def sched_greedy_two_hop_independent : Prop :=
  ∀ {V : Type} [DecidableEq V] (nb : V → Finset V) (ok : V → Bool) (cands : List V),
    (Sched.select nb ok cands ∅).Pairwise fun a b =>
      Disjoint (insert a (nb a)) (insert b (nb b))

/-- **F-9, 2-hop independent-set commutativity.** Two events that read and write disjoint
sets commute. -/
def sched_commute : Prop :=
  ∀ {V S : Type} (A B : Set V) (g h : (V → S) → (V → S)),
    Sched.LocalOn A g → Sched.LocalOn B h → Disjoint A B → ∀ σ, g (h σ) = h (g σ)

/-- Disjoint closed neighbourhoods are exactly graph distance at least three. -/
def sched_two_hop_iff : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (a b : V),
    Disjoint (insert a (G.neighborSet a)) (insert b (G.neighborSet b))
      ↔ a ≠ b ∧ ¬ G.Adj a b ∧ ∀ m, ¬ (G.Adj a m ∧ G.Adj b m)

/-- **F-9, why the commits stay ordered.** A commit that writes its own neighbourhood but
reads a 2-hop coordinate (as the neighbour rescheduling does) need not commute with a
2-hop independent commit: on the path `0 - 1 - 2 - 3`, events at `0` and `3`. -/
def sched_two_hop_read_noncommute : Prop :=
  ∃ g h : (Fin 4 → ℕ) → (Fin 4 → ℕ),
    Sched.WritesWithin ({0, 1} : Set (Fin 4)) g ∧ Sched.WritesWithin ({2, 3} : Set (Fin 4)) h
      ∧ ∃ σ, g (h σ) ≠ h (g σ)

/-- The total hitting flux of a unit-variance Gaussian velocity is `E|v| = sqrt(2/π)`. -/
def sticky_flux_normalizer : Prop :=
  ∫ v : ℝ, |v| * StickyBps.phi v = StickyBps.sqrt2OverPi

/-- The release density is the flux-weighted velocity law `|v| φ(v) / E|v|`. -/
def sticky_release_density_eq_flux : Prop :=
  ∀ v : ℝ, StickyBps.releaseDensity v = |v| * StickyBps.phi v / StickyBps.sqrt2OverPi

/-- It is a symmetric probability density. -/
def sticky_release_density_normalized : Prop :=
  (∀ v, 0 ≤ StickyBps.releaseDensity v)
    ∧ (∀ v, StickyBps.releaseDensity (-v) = StickyBps.releaseDensity v)
    ∧ ∫ v : ℝ, StickyBps.releaseDensity v = 1

/-- Its one-sided survival function is `exp(-r²/2) / 2`. -/
def sticky_release_survival : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    ∫ v in Set.Ioi r, StickyBps.releaseDensity v = Real.exp (-r ^ 2 / 2) / 2

/-- The sampler `|v| = sqrt(-2 ln u)`, `u ~ U(0, 1)`, has the Rayleigh(1) survival function
`P(|v| > r) = exp(-r²/2)`. -/
def sticky_release_sampler : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    volume {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ r < Real.sqrt (-2 * Real.log u)}
      = ENNReal.ofReal (Real.exp (-r ^ 2 / 2))

/-- **S10, flux-weighted boundary balance.** With frozen mass `exp(-U₀) / kappa`, release
rate `kappa · sqrt(2/π)` and the two-sided Rayleigh(1) release velocity: the release flux
at every velocity `v` equals the stationary slab flux `exp(-U₀) |v| φ(v)` through the
face, and the total release rate equals the total hitting flux. -/
def sticky_boundary_balance : Prop :=
  ∀ kappa U0 : ℝ, 0 < kappa →
    (∀ v : ℝ,
        Real.exp (-U0) / kappa * StickyBps.unstickRate kappa * StickyBps.releaseDensity v
          = Real.exp (-U0) * (|v| * StickyBps.phi v))
      ∧ Real.exp (-U0) / kappa * StickyBps.unstickRate kappa
          = ∫ v : ℝ, Real.exp (-U0) * (|v| * StickyBps.phi v)

/-- A plain `N(0, 1)` release velocity would not balance the face flux. -/
def sticky_gaussian_release_unbalanced : Prop :=
  ∃ v : ℝ, StickyBps.phi v ≠ |v| * StickyBps.phi v / StickyBps.sqrt2OverPi

end Spec2

end CascadeVNext
