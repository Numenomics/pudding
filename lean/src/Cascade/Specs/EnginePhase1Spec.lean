import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Numenomics Cascade vNext, Phase 1 — frozen formal specification

This file holds **only** data structures, definitions and target statements.
Every target theorem is a `def … : Prop` in `CascadeVNext.Spec`. Each proof module
must prove exactly `theorem X : CascadeVNext.Spec.X`, so a statement can never be
weakened without editing this file. Edits here are logged as Spec Findings in
`VNEXT_REPORT.md`.

Sources, pinned to `Numenomics/numenomics@fec635d` (branch `feat/cascade-vnext`):

* `docs/CASCADE_VNEXT_DESIGN.md` §2.5, §3, §4
* `crates/numenomics-ir/src/{wiener,interval,graph}.rs`,
  `crates/numenomics-ir/src/planner/{gaussian,ordinal,walls}.rs`
* `crates/numenomics-cert-pdmp/src/{enclosure,cert_core,spdmp}.rs`
* `crates/numenomics-sbi/src/{cap,calibration,nn}.rs`

`VNEXT_SPEC_MAPPING.md` gives the item-by-item table.

Modelling conventions (see `VNEXT_SPEC_MAPPING.md`):

* `f64` is modelled by exact `ℝ`. Rounding enters only through the abstract
  outward-rounding pair `Rounding` of the interval section.
* An accumulation loop into a zero-initialised cell is a finite sum.
* Every dimension, trial count, cell count and sample count is arbitrary.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-- `special::HALF_LN_2PI = ln(2π) / 2`. -/
def halfLn2Pi : ℝ := Real.log (2 * π) / 2

/-- Normal log-density as the Rust code spells it:
`-0.5 * ((x - mu) / sigma)^2 - ln sigma - HALF_LN_2PI`. -/
def normalLpdf (x mu sigma : ℝ) : ℝ :=
  -0.5 * ((x - mu) / sigma) ^ 2 - Real.log sigma - halfLn2Pi

/-! ## 1. Girsanov drift collapse (`numenomics-ir/src/wiener.rs`) -/

namespace Wiener

/-- `wiener::Boundary`. -/
inductive Boundary
  | upper
  | lower

/-- `wiener::WienerTrial`. -/
structure Trial where
  rt : ℝ
  boundary : Boundary

/-- `wiener::WienerSeriesCache` (without the `series_evaluations` counter). -/
structure Cache where
  logC : ℝ
  b : ℝ
  tSum : ℝ

/-- `WienerSeriesCache::log_lik`: `log_c + v * b - 0.5 * v * v * t_sum`. -/
def Cache.logLik (c : Cache) (v : ℝ) : ℝ := c.logC + v * c.b - 0.5 * v * v * c.tSum

/-- `wiener::upper_lpdf_decision_time`. The series `ln g(u | w)` is the opaque
function `logG` (`Real::wiener_log_g`). -/
def upperLpdfDecisionTime (logG : ℝ → ℝ → ℝ) (t a w v : ℝ) : ℝ :=
  -(2 * Real.log a) + v * a * (1 - w) - v ^ 2 * (0.5 * t) + logG (t / a ^ 2) (1 - w)

/-- `wiener::wiener_lpdf_boundary` on its support, at decision time `t = rt - ndt`. -/
def lpdfBoundary (logG : ℝ → ℝ → ℝ) (t a w v : ℝ) : Boundary → ℝ
  | .upper => upperLpdfDecisionTime logG t a w v
  | .lower => upperLpdfDecisionTime logG t a (1 - w) (-v)

/-- `wiener::drift_quadratic`: `(alpha, beta, gamma)` with
`ln f = alpha + beta v - gamma v² / 2`. -/
def driftQuadratic (logG : ℝ → ℝ → ℝ) (t a w : ℝ) : Boundary → ℝ × ℝ × ℝ
  | .upper => (-(2 * Real.log a) + logG (t / a ^ 2) (1 - w), a * (1 - w), t)
  | .lower => (-(2 * Real.log a) + logG (t / a ^ 2) w, -(a * w), t)

/-- `WienerSeriesCache::new`: one left fold over the trials. -/
def Cache.new (logG : ℝ → ℝ → ℝ) (trials : List Trial) (a ndt w : ℝ) : Cache :=
  trials.foldl
    (fun c tr =>
      let q := driftQuadratic logG (tr.rt - ndt) a w tr.boundary
      ⟨c.logC + q.1, c.b + q.2.1, c.tSum + q.2.2⟩)
    ⟨0, 0, 0⟩

/-- `wiener::GaussianLink`: `y ~ N(m + beta1 * u1, sigma)`. -/
structure GaussianLink where
  y : ℝ
  m : ℝ
  beta1 : ℝ
  sigma : ℝ

/-- `wiener::DriftPrior`: `v = alpha1 + u1`, `u1 ~ N(0, tau1²)`. -/
structure DriftPrior where
  alpha1 : ℝ
  tau1 : ℝ

/-- `wiener::DriftCollapse` (numeric fields). -/
structure DriftCollapse where
  logMarginal : ℝ
  q : ℝ
  h : ℝ

/-- `wiener::collapse_wiener_drift_person`, statement by statement. -/
def collapse (c : Cache) (p : DriftPrior) (link : Option GaussianLink) : DriftCollapse :=
  let q0 := c.tSum + 1 / (p.tau1 * p.tau1)
  let h0 := c.b - p.alpha1 * c.tSum
  let k00 := c.logC + p.alpha1 * c.b - 0.5 * p.alpha1 * p.alpha1 * c.tSum
    - Real.log p.tau1 - halfLn2Pi
  match link with
  | none => ⟨k00 + 0.5 * h0 * h0 / q0 + halfLn2Pi - 0.5 * Real.log q0, q0, h0⟩
  | some l =>
      let s2 := l.sigma * l.sigma
      let r := l.y - l.m
      let q := q0 + l.beta1 * l.beta1 / s2
      let h := h0 + l.beta1 * r / s2
      let k0 := k00 + (-0.5 * r * r / s2 - Real.log l.sigma - halfLn2Pi)
      ⟨k0 + 0.5 * h * h / q + halfLn2Pi - 0.5 * Real.log q, q, h⟩

/-- The link factor `ln N(y | m + beta1 u, sigma)`, or `0` without a link. -/
def linkLog (link : Option GaussianLink) (u : ℝ) : ℝ :=
  match link with
  | none => 0
  | some l => normalLpdf l.y (l.m + l.beta1 * u) l.sigma

/-- The joint log-density in `u1` that `collapse_wiener_drift_person` integrates:
`∏_j f(rt_j | a, ndt, w, alpha1 + u1) · N(u1 | 0, tau1²) · [N(y | m + beta1 u1, sigma)]`. -/
def jointLog (c : Cache) (p : DriftPrior) (link : Option GaussianLink) (u : ℝ) : ℝ :=
  c.logLik (p.alpha1 + u) + normalLpdf u 0 p.tau1 + linkLog link u

/-- Inputs on which the collapse is defined: total decision time `≥ 0` (every
`t_j = rt_j - ndt > 0`), `tau1 > 0`, `sigma > 0`. -/
def Valid (c : Cache) (p : DriftPrior) (link : Option GaussianLink) : Prop :=
  0 ≤ c.tSum ∧ 0 < p.tau1 ∧ ∀ l ∈ link, 0 < l.sigma

/-- `DriftCollapse::restore`: `u1 = h/Q + z / sqrt(Q)`. -/
def DriftCollapse.restore (D : DriftCollapse) (z : ℝ) : ℝ := D.h / D.q + z / Real.sqrt D.q

end Wiener

/-! ## 2. Constant-basis hoisting and Gaussian elimination
(`numenomics-ir/src/graph.rs`, `planner/gaussian.rs`) -/

namespace Schur

/-- `graph::HoistedStats`. -/
structure Hoisted (p : ℕ) where
  gram : Matrix (Fin p) (Fin p) ℝ
  aty : Fin p → ℝ
  at1 : Fin p → ℝ
  yty : ℝ
  sumY : ℝ

/-- `LinearGaussianSpec::hoist`. The upper triangle is accumulated and then mirrored. -/
def hoist {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Hoisted p where
  gram := fun i j => if i ≤ j then ∑ r, A r i * A r j else ∑ r, A r j * A r i
  aty := fun i => ∑ r, A r i * y r
  at1 := fun i => ∑ r, A r i
  yty := ∑ r, y r * y r
  sumY := ∑ r, y r

/-- `planner::gaussian::Quadratic`: the form `c + bᵀw - wᵀPw / 2`. -/
structure Quadratic (d : ℕ) where
  P : Matrix (Fin d) (Fin d) ℝ
  b : Fin d → ℝ
  c : ℝ

/-- Value of the quadratic form at `w`. -/
def Quadratic.eval {d : ℕ} (q : Quadratic d) (w : Fin d → ℝ) : ℝ :=
  q.c + q.b ⬝ᵥ w - 0.5 * (w ⬝ᵥ q.P *ᵥ w)

/-- `graph::NoiseKind` with its tape values. -/
inductive Noise (n : ℕ)
  | sharedSigma (sigma : ℝ)
  | perRowLogVariance (lv : Fin n → ℝ)

/-- Per-row log-normaliser `alpha` (`assemble_linear_gaussian`, per-row path). -/
def Noise.alpha {n : ℕ} : Noise n → Fin n → ℝ
  | .sharedSigma sigma, _ => -Real.log sigma - halfLn2Pi
  | .perRowLogVariance lv, r => -(0.5 * lv r) - halfLn2Pi

/-- Per-row precision `gamma` (`assemble_linear_gaussian`, per-row path). -/
def Noise.gamma {n : ℕ} : Noise n → Fin n → ℝ
  | .sharedSigma sigma, _ => (sigma ^ 2)⁻¹
  | .perRowLogVariance lv, r => Real.exp (-(lv r))

/-- The linear-predictor coefficient of design column `j`: the eliminated coordinate
`w k` when `cols j = some k`, the `W`-free tape value `x j` otherwise. -/
def theta {p d : ℕ} (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) (w : Fin d → ℝ)
    (j : Fin p) : ℝ :=
  match cols j with
  | some k => w k
  | none => x j

/-- Per-row residual constant `r0 = y_r - offset_r - Σ_{W-free j} a_rj x_j`. -/
def rowR0 {n p d : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y off : Fin n → ℝ)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) (r : Fin n) : ℝ :=
  y r - off r - ∑ j, if cols j = none then A r j * x j else 0

/-- The per-row (full `N`-observation) path of `assemble_linear_gaussian`: one
`add_scalar` call per row, with `beta = 0` and coefficients `-a_rj`. -/
def perRow {n p d : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y off : Fin n → ℝ) (noise : Noise n)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) : Quadratic d where
  P := fun k l => ∑ r, ∑ j, ∑ j',
    if cols j = some k ∧ cols j' = some l then noise.gamma r * (-(A r j)) * (-(A r j')) else 0
  b := fun k => ∑ r, ∑ j,
    if cols j = some k then (0 - noise.gamma r * rowR0 A y off cols x r) * (-(A r j)) else 0
  c := ∑ r, (noise.alpha r + 0 * rowR0 A y off cols x r
    - 0.5 * (noise.gamma r * rowR0 A y off cols x r ^ 2))

/-- The hoisted path of `assemble_linear_gaussian` (shared `sigma`, scalar offset `o`;
`OffsetKind::None` is `o = 0`). It reads only the hoisted statistics. -/
def hoisted {p d : ℕ} (h : Hoisted p) (n : ℕ) (o sigma : ℝ)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) : Quadratic d :=
  let tau := (sigma ^ 2)⁻¹
  let g : Fin p → ℝ := fun j => h.aty j - o * h.at1 j
  let rest : ℝ := h.yty - o * (2 * h.sumY) + o ^ 2 * n
    - (∑ j, if cols j = none then 2 * (x j * g j) else 0)
    + ∑ j, ∑ k, if cols j = none ∧ cols k = none then h.gram j k * (x j * x k) else 0
  { P := fun kw lw => ∑ j, ∑ l,
      if cols j = some kw ∧ cols l = some lw then tau * h.gram j l else 0
    b := fun kw => ∑ j,
      if cols j = some kw then
        tau * (g j - ∑ m, if cols m = none then h.gram j m * x m else 0)
      else 0
    c := -(n * Real.log sigma) - n * halfLn2Pi - 0.5 * (tau * rest) }

/-- `L` is the lower Cholesky factor of `P` (`linalg::cholesky_f64` succeeded). -/
def IsCholesky {d : ℕ} (L P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 < L i i) ∧ P = L * Lᵀ

/-- `planner::gaussian::marginal_log_density`:
`c + ½ Σ y_i² + d · HALF_LN_2PI - ½ chol_log_det`, with `y = L⁻¹ b` and
`chol_log_det = 2 Σ ln L_ii`. -/
def marginalLogDensity {d : ℕ} (c : ℝ) (yv : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  c + 0.5 * (∑ i, yv i ^ 2) + d * halfLn2Pi - 0.5 * (2 * ∑ i, Real.log (L i i))

/-- Log-density of `N(mu, (L Lᵀ)⁻¹)` at `w`. -/
def condLogDensity {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (mu w : Fin d → ℝ) : ℝ :=
  -(d * halfLn2Pi) + (∑ i, Real.log (L i i))
    - 0.5 * ((w - mu) ⬝ᵥ (L * Lᵀ) *ᵥ (w - mu))

end Schur

/-! ## 3. Wall charts, ordered cutpoints and interval enclosures
(`numenomics-ir/src/planner/{walls,ordinal}.rs`, `interval.rs`,
`numenomics-cert-pdmp/src/enclosure.rs`) -/

namespace Walls

/-- The support chart `ndt = m · sigmoid(h)`. -/
def ndt (m h : ℝ) : ℝ := m * Real.sigmoid h

/-- The substitution `z = (ln m + ln sigmoid(h) - c0) / c1` (`walls::pass`, `subst`). -/
def zOf (m c0 c1 h : ℝ) : ℝ := (Real.log m + Real.log (Real.sigmoid h) - c0) / c1

/-- The Jacobian factor `ln sigmoid(-h) - 0.5 ln(c1²)` (`walls::pass`, `jac`). -/
def logJac (c1 h : ℝ) : ℝ := Real.log (Real.sigmoid (-h)) - Real.log (c1 ^ 2) * 0.5

end Walls

namespace Ordinal

/-- The forward prefix recursion `H_0 = 1`, `H_{j+1}(t) = ∫_lo^t w_j(s) H_j(s) ds`
(`weights[j]` is the prior weight of integrated cutpoint `j`, 0-based). -/
def prefixH (w : ℕ → ℝ → ℝ) (lo : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, t => ∫ s in lo..t, w j s * prefixH w lo j s

end Ordinal

/-- A real interval `[lo, hi]` (`interval::Interval`, `enclosure::Interval`). -/
structure Interval where
  lo : ℝ
  hi : ℝ

/-- An outward rounding pair: `dn` never rounds up and `up` never rounds down.
`dn x` models `fl(x).next_down()` and `up x` models `fl(x).next_up()`. -/
structure Rounding where
  dn : ℝ → ℝ
  up : ℝ → ℝ
  dn_le : ∀ x, dn x ≤ x
  le_up : ∀ x, x ≤ up x

namespace Interval

/-- `Interval::contains`. -/
def Contains (I : Interval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

/-- `impl Add for Interval`. -/
def add (R : Rounding) (I J : Interval) : Interval := ⟨R.dn (I.lo + J.lo), R.up (I.hi + J.hi)⟩

/-- `impl Sub for Interval`. -/
def sub (R : Rounding) (I J : Interval) : Interval := ⟨R.dn (I.lo - J.hi), R.up (I.hi - J.lo)⟩

/-- `impl Neg for Interval` (exact). -/
def neg (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩

/-- `impl Mul for Interval`: outward-rounded min and max of the four endpoint products. -/
def mul (R : Rounding) (I J : Interval) : Interval :=
  ⟨R.dn (min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)),
   R.up (max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi))⟩

/-- `Interval::square`. -/
def sq (R : Rounding) (I : Interval) : Interval :=
  ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else max (R.dn (min (I.lo * I.lo) (I.hi * I.hi))) 0,
   R.up (max (I.lo * I.lo) (I.hi * I.hi))⟩

/-- `Real::exp for Interval`: `[max(down(exp lo), 0), up(exp hi)]`. -/
def exp (R : Rounding) (I : Interval) : Interval :=
  ⟨max (R.dn (Real.exp I.lo)) 0, R.up (Real.exp I.hi)⟩

end Interval

/-! ## 4. `CertifiedCore` (`numenomics-cert-pdmp/src/{enclosure,cert_core}.rs`) -/

namespace Cert

/-- `tv_bound` as `run_certified_core` computes it. -/
def tvBound (M U : ℝ) : ℝ := if 0 < M + U then U / (M + U) else 1

/-- The admission cost `C(h) = (R/h)^d c_cell + (M_p h^p / (2 p! ε))² c_eval`
(`assess_cost_admission`, `predicted_cost`). -/
def costH (R cCell Mp eps cEval : ℝ) (d p : ℕ) (h : ℝ) : ℝ :=
  (R / h) ^ d * cCell + (Mp * h ^ p / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval

/-- The interior stationary point `h* = (d a / (2 p b))^{1/(d + 2p)}` with
`a = R^d c_cell` and `b = (M_p / (2 p! ε))² c_eval` (`assess_cost_admission`, `raw`). -/
def hStar (R cCell Mp eps cEval : ℝ) (d p : ℕ) : ℝ :=
  ((d : ℝ) * (R ^ d * cCell)
      / (2 * (p : ℝ) * ((Mp / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval)))
    ^ (1 / ((d : ℝ) + 2 * (p : ℝ)))

/-- The same cost in the cell count `N`: `N c_cell + (A N^{-p/d})² c_eval / (4 ε²)`. -/
def costN (cCell A eps cEval : ℝ) (d p : ℕ) (N : ℝ) : ℝ :=
  N * cCell + (A * N ^ (-((p : ℝ) / (d : ℝ)))) ^ 2 * cEval / (4 * eps ^ 2)

/-- The optimal cell count
`N* = ((2p/d) · A² c_eval / (4 ε² c_cell))^{d / (d + 2p)}`. -/
def nStar (cCell A eps cEval : ℝ) (d p : ℕ) : ℝ :=
  (2 * (p : ℝ) / (d : ℝ) * (A ^ 2 * cEval / (4 * eps ^ 2)) / cCell)
    ^ ((d : ℝ) / ((d : ℝ) + 2 * (p : ℝ)))

/-- The stratified estimator `Ẑ = Σ_k (1/n_k) Σ_i W_{k,i}` (`run_theorem_b_stratified`). -/
def zHat {Ω K : Type} [Fintype K] (n : K → ℕ) (X : (k : K) → Fin (n k) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k, (∑ i, X k i ω) / (n k : ℝ)

end Cert

/-! ## 5. `AutoHorizon-SPDMP` (`numenomics-cert-pdmp/src/spdmp.rs`) -/

namespace Spdmp

/-- `analytic_barrier_time`: `t_pole = (x / |v|) · (1 - exp(-E / n))` for `v < 0 < x`. -/
def barrierTime (x v n E : ℝ) : ℝ := x / (-v) * (1 - Real.exp (-E / n))

/-- `analytic_barrier_rate_lazy` along the ray: `n · (-v) / (x + s v)`. -/
def barrierRate (x v n s : ℝ) : ℝ := n * (-v) / (x + s * v)

/-- Number of active neighbours of `i` (`sticky_rate_lazy`, `active_neighbors`). -/
def activeNbrs {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : V) : ℕ :=
  (S.filter (G.Adj i)).card

/-- `ImplicitIsingLatticeOracle::sticky_rate_lazy`:
`kappa_0 · exp(ising_h + ising_j · active_neighbors)`. -/
def stickyRate {V : Type} (kappa0 h J : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (i : V) : ℝ :=
  kappa0 * Real.exp (h + J * (activeNbrs G S i : ℝ))

/-- Number of ordered adjacent pairs inside `S` (twice the number of edges of `G[S]`). -/
def adjPairs {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun q => G.Adj q.1 q.2)).card

/-- Ising inclusion-mask log-weight `h |S| + J · #edges(G[S])`. -/
def maskLogWeight {V : Type} (h J : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  h * (S.card : ℝ) + J * ((adjPairs G S : ℝ) / 2)

/-- Density `f_S` of the sub-model with active set `S`, on the face `{x_j = 0, j ∉ S}`:
`(kappa_0 / s)^{|S|} · exp(h |S| + J #edges(S)) · exp(-U(x))`. -/
def faceDensity {V : Type} (kappa0 s h J : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : (V → ℝ) → ℝ) (S : Finset V) (x : V → ℝ) : ℝ :=
  (kappa0 / s) ^ S.card * Real.exp (maskLogWeight h J G S) * Real.exp (-(U x))

/-- The slab energy of `ImplicitIsingLatticeOracle`:
`U(x) = ½ τ Σ_i (x_i - μ_i)² + ½ β Σ_{(i,j) ∈ E} (x_i - x_j)²`.
The edge sum runs over ordered adjacent pairs, hence the factor `¼`. -/
def slabEnergy {V : Type} [Fintype V] (tau beta : ℝ) (mu : V → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  0.5 * tau * ∑ i, (x i - mu i) ^ 2
    + 0.25 * beta * ∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0

/-- `partial_deriv_lazy`: `τ (x_i - μ_i) + β Σ_{m ∈ N(i)} (x_i - x_m)`. -/
def slabGrad {V : Type} [Fintype V] (tau beta : ℝ) (mu : V → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (i : V) : ℝ :=
  tau * (x i - mu i) + beta * ∑ m, if G.Adj i m then x i - x m else 0

/-- `event_bound_and_horizon_lazy`, intercept `a`. -/
def slabRateA {V : Type} [Fintype V] (tau beta : ℝ) (mu : V → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x v : V → ℝ) (i : V) : ℝ :=
  v i * tau * (x i - mu i)
    + v i * beta * (((Finset.univ.filter (G.Adj i)).card : ℝ) * x i
        - ∑ m, if G.Adj i m then x m else 0)

/-- `event_bound_and_horizon_lazy`, slope `b`. -/
def slabRateB {V : Type} [Fintype V] (tau beta : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → ℝ) (i : V) : ℝ :=
  v i * v i * tau
    + v i * beta * (((Finset.univ.filter (G.Adj i)).card : ℝ) * v i
        - ∑ m, if G.Adj i m then v m else 0)

end Spdmp

/-! ## 6. SBI calibration and CAP (`numenomics-sbi/src/{calibration,cap,nn}.rs`) -/

namespace Conformal

/-- `order_rank = ceil((n + 1) · (1 - alpha))`. -/
def orderRank (n : ℕ) (alpha : ℝ) : ℕ := ⌈((n : ℝ) + 1) * (1 - alpha)⌉₊

/-- `SplitConformalCalibrator::from_scores`, field `threshold`:
`-∞` at rank `0`, `+∞` at rank `> n`, else `sorted[rank - 1]`. -/
def threshold (scores : List ℝ) (alpha : ℝ) : EReal :=
  if orderRank scores.length alpha = 0 then ⊥
  else if orderRank scores.length alpha ≤ scores.length then
    (((scores.mergeSort (fun a b => decide (a ≤ b))).getD
      (orderRank scores.length alpha - 1) 0 : ℝ) : EReal)
  else ⊤

/-- Exchangeability of `n + 1` real scores: the joint law is permutation invariant. -/
def Exchangeable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (S : Fin (n + 1) → Ω → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)),
    Measure.map (fun ω i => S (σ i) ω) μ = Measure.map (fun ω i => S i ω) μ

end Conformal

namespace Cap

/-- `nn::log_add_exp` on finite inputs: `hi + ln_1p(exp(lo - hi))`. -/
def logAddExp (a b : ℝ) : ℝ := max a b + Real.log (1 + Real.exp (min a b - max a b))

/-- The defensive mixture density `(1 - λ) q_ψ + λ q_def` (`log_prob_block`). -/
def mixDensity {Θ : Type} (lam : ℝ) (qPsi qDef : Θ → ℝ) (θ : Θ) : ℝ :=
  (1 - lam) * qPsi θ + lam * qDef θ

/-- The modelled lag-1 autocorrelation of Block CSIR, `ρ₁(K) = (1 + χ²) / (K + χ²)`. -/
def rho1 (chi2 K : ℝ) : ℝ := (1 + chi2) / (K + chi2)

/-- Work × integrated autocorrelation time when one refresh costs `C + K` block
evaluations (`block_csir_step` evaluates all `K` candidates, the incumbent included). -/
def csirCost (C chi2 K : ℝ) : ℝ := (C + K) * ((1 + rho1 chi2 K) / (1 - rho1 chi2 K))

/-- The same objective when only the `K - 1` fresh candidates are charged. -/
def csirCostFresh (C chi2 K : ℝ) : ℝ :=
  (C + (K - 1)) * ((1 + rho1 chi2 K) / (1 - rho1 chi2 K))

/-- `cap::square_root_allocation_k` on finite inputs. -/
def squareRootAllocationK (chi2Hat cRatio : ℝ) : ℕ :=
  if cRatio ≤ 0 then 2
  else 1 + max ⌈Real.sqrt (2 * (1 + max chi2Hat 0) * cRatio)⌉₊ 1

end Cap

/-! # Target statements -/

namespace Spec

open Wiener Schur

/-! ## 1. `GirsanovWiener.lean` -/

/-- The Rust normal log-density is the log of Mathlib's Gaussian pdf with variance `σ²`. -/
def normalLpdf_eq_log_gaussianPDF : Prop :=
  ∀ x mu sigma : ℝ, 0 < sigma →
    normalLpdf x mu sigma = Real.log (gaussianPDFReal mu (Real.toNNReal (sigma ^ 2)) x)

/-- `drift_quadratic` is exact: each trial's log-density is `alpha + beta v - gamma v²/2`
with drift-free `(alpha, beta, gamma)`, at either boundary. -/
def drift_quadratic_exact : Prop :=
  ∀ (logG : ℝ → ℝ → ℝ) (t a w v : ℝ) (bd : Boundary),
    lpdfBoundary logG t a w v bd
      = (driftQuadratic logG t a w bd).1 + (driftQuadratic logG t a w bd).2.1 * v
        - (driftQuadratic logG t a w bd).2.2 * v ^ 2 / 2

/-- The cache is a sufficient statistic: `log_lik(v)` is the total log-likelihood of all
trials, for every drift `v`, with one series evaluation per trial. -/
def cache_sufficient : Prop :=
  ∀ (logG : ℝ → ℝ → ℝ) (trials : List Trial) (a ndt w v : ℝ),
    (Cache.new logG trials a ndt w).logLik v
      = (trials.map fun tr => lpdfBoundary logG (tr.rt - ndt) a w v tr.boundary).sum

/-- Exact Gaussian square completion of the Girsanov tilt against the prior and the link. -/
def girsanov_square_completion : Prop :=
  ∀ (c : Cache) (p : DriftPrior) (link : Option GaussianLink), Valid c p link →
    0 < (collapse c p link).q ∧
    ∀ u : ℝ, jointLog c p link u
      = (collapse c p link).logMarginal
        + (-halfLn2Pi + 0.5 * Real.log (collapse c p link).q
          - 0.5 * (collapse c p link).q
            * (u - (collapse c p link).h / (collapse c p link).q) ^ 2)

/-- Exact marginal: `log_marginal = ln ∫ exp(joint log-density) du1`. -/
def girsanov_marginal : Prop :=
  ∀ (c : Cache) (p : DriftPrior) (link : Option GaussianLink), Valid c p link →
    ∫ u, Real.exp (jointLog c p link u) = Real.exp (collapse c p link).logMarginal

/-- The same identity with the prior and the regression link written as Gaussian
densities: Wiener tilt `v B - v² T / 2` at `v = α₁ + u`, prior `N(0, τ₁²)`, and
`y ~ N(m + β₁ u, σ²)`. -/
def girsanov_marginal_gaussian_form : Prop :=
  ∀ (c : Cache) (p : DriftPrior) (l : GaussianLink), Valid c p (some l) →
    ∫ u, Real.exp (c.logLik (p.alpha1 + u))
        * gaussianPDFReal 0 (Real.toNNReal (p.tau1 ^ 2)) u
        * gaussianPDFReal (l.m + l.beta1 * u) (Real.toNNReal (l.sigma ^ 2)) l.y
      = Real.exp (collapse c p (some l)).logMarginal

/-- Exact conditional restoration density: `u1 | rest ~ N(h / Q, 1 / Q)`. -/
def girsanov_restoration_density : Prop :=
  ∀ (c : Cache) (p : DriftPrior) (link : Option GaussianLink), Valid c p link →
    ∀ u : ℝ, Real.exp (jointLog c p link u) / Real.exp (collapse c p link).logMarginal
      = gaussianPDFReal ((collapse c p link).h / (collapse c p link).q)
          (Real.toNNReal (1 / (collapse c p link).q)) u

/-- `DriftCollapse::restore` maps a standard normal draw to an exact conditional draw. -/
def girsanov_restore_map : Prop :=
  ∀ (c : Cache) (p : DriftPrior) (link : Option GaussianLink), Valid c p link →
    Measure.map (collapse c p link).restore (gaussianReal 0 1)
      = gaussianReal ((collapse c p link).h / (collapse c p link).q)
          (Real.toNNReal (1 / (collapse c p link).q))

/-! ## 2. `SchurHoisting.lean` -/

/-- The hoisted statistics are `AᵀA`, `Aᵀy`, `Aᵀ1`, `yᵀy`, `1ᵀy`. -/
def hoist_stats : Prop :=
  ∀ (n p : ℕ) (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    (hoist A y).gram = Aᵀ * A ∧ (hoist A y).aty = Aᵀ *ᵥ y
      ∧ (hoist A y).at1 = Aᵀ *ᵥ (fun _ => 1) ∧ (hoist A y).yty = y ⬝ᵥ y
      ∧ (hoist A y).sumY = ∑ r, y r

/-- Constant-basis hoisting is exact: the hoisted path and the per-row path assemble
the same quadratic form, for every column assignment and every input. -/
def hoisted_eq_per_row : Prop :=
  ∀ (n p d : ℕ) (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (o sigma : ℝ)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ),
    hoisted (hoist A y) n o sigma cols x
      = perRow A y (fun _ => o) (Noise.sharedSigma sigma) cols x

/-- The per-row quadratic form is the `N`-observation log-likelihood, for both noise kinds. -/
def per_row_eq_loglik : Prop :=
  ∀ (n p d : ℕ) (A : Matrix (Fin n) (Fin p) ℝ) (y off : Fin n → ℝ) (noise : Noise n)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) (w : Fin d → ℝ),
    (perRow A y off noise cols x).eval w
      = ∑ r, (noise.alpha r
          - 0.5 * (noise.gamma r * (y r - off r - ∑ j, A r j * theta cols x w j) ^ 2))

/-- Hoisted sufficient statistics reproduce the full `N`-observation Gaussian
log-likelihood `Σ_r ln N(y_r | o + Σ_j a_rj θ_j, σ)`. -/
def hoisted_eq_full_likelihood : Prop :=
  ∀ (n p d : ℕ) (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (o sigma : ℝ)
    (cols : Fin p → Option (Fin d)) (x : Fin p → ℝ) (w : Fin d → ℝ),
    (hoisted (hoist A y) n o sigma cols x).eval w
      = ∑ r, normalLpdf (y r) (o + ∑ j, A r j * theta cols x w j) sigma

/-- Exact Gaussian elimination: `marginal_log_density` is the log of the integral of
`exp(c + bᵀw - wᵀPw/2)` over the whole block, in every dimension. -/
def gaussian_marginal : Prop :=
  ∀ (d : ℕ) (q : Quadratic d) (L : Matrix (Fin d) (Fin d) ℝ) (yv : Fin d → ℝ),
    IsCholesky L q.P → L *ᵥ yv = q.b →
    ∫ w : Fin d → ℝ, Real.exp (q.eval w) = Real.exp (marginalLogDensity q.c yv L)

/-- `planner::gaussian::conditional`: two triangular solves give the mean `P⁻¹ b`. -/
def gaussian_conditional_mean : Prop :=
  ∀ (d : ℕ) (q : Quadratic d) (L : Matrix (Fin d) (Fin d) ℝ) (yv mu : Fin d → ℝ),
    IsCholesky L q.P → L *ᵥ yv = q.b → Lᵀ *ᵥ mu = yv → q.P *ᵥ mu = q.b

/-- Exact conditional elimination: the joint over the marginal is the density of
`N(P⁻¹ b, P⁻¹)`. -/
def gaussian_conditional_density : Prop :=
  ∀ (d : ℕ) (q : Quadratic d) (L : Matrix (Fin d) (Fin d) ℝ) (yv mu : Fin d → ℝ),
    IsCholesky L q.P → L *ᵥ yv = q.b → Lᵀ *ᵥ mu = yv →
    ∀ w : Fin d → ℝ,
      Real.exp (q.eval w) / Real.exp (marginalLogDensity q.c yv L)
        = Real.exp (condLogDensity L mu w)

/-- The conditional density integrates to one. -/
def gaussian_conditional_normalized : Prop :=
  ∀ (d : ℕ) (L : Matrix (Fin d) (Fin d) ℝ) (mu : Fin d → ℝ),
    (∀ i j, i < j → L i j = 0) → (∀ i, 0 < L i i) →
    ∫ w : Fin d → ℝ, Real.exp (condLogDensity L mu w) = 1

/-- Woodbury identity for a constant basis `Φ`, noise covariance `N = Γ⁻¹` and prior
precision `Q`: `(N + Φ Q⁻¹ Φᵀ)⁻¹ = Γ - Γ Φ (Q + Φᵀ Γ Φ)⁻¹ Φᵀ Γ`. -/
def woodbury_inverse : Prop :=
  ∀ (n p : ℕ) (Phi : Matrix (Fin n) (Fin p) ℝ) (N Gam : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ),
    N * Gam = 1 → IsUnit Q.det → IsUnit (Q + Phiᵀ * Gam * Phi).det →
    (N + Phi * Q⁻¹ * Phiᵀ) * (Gam - Gam * Phi * (Q + Phiᵀ * Gam * Phi)⁻¹ * Phiᵀ * Gam) = 1

/-- The eliminated quadratic form equals the dense `N`-observation quadratic form. -/
def woodbury_quadform : Prop :=
  ∀ (n p : ℕ) (Phi : Matrix (Fin n) (Fin p) ℝ) (N Gam : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (y : Fin n → ℝ),
    N * Gam = 1 → Gamᵀ = Gam → IsUnit Q.det → IsUnit (Q + Phiᵀ * Gam * Phi).det →
    y ⬝ᵥ Gam *ᵥ y
        - (Phiᵀ *ᵥ (Gam *ᵥ y)) ⬝ᵥ (Q + Phiᵀ * Gam * Phi)⁻¹ *ᵥ (Phiᵀ *ᵥ (Gam *ᵥ y))
      = y ⬝ᵥ (N + Phi * Q⁻¹ * Phiᵀ)⁻¹ *ᵥ y

/-- Matrix determinant lemma for the same elimination. -/
def woodbury_det : Prop :=
  ∀ (n p : ℕ) (Phi : Matrix (Fin n) (Fin p) ℝ) (N Gam : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ),
    N * Gam = 1 → IsUnit Q.det →
    (N + Phi * Q⁻¹ * Phiᵀ).det * Q.det = N.det * (Q + Phiᵀ * Gam * Phi).det

/-- Mean-GP `f`-collapse (`Φ = I`, `Q = K⁻¹`): eliminating `f ~ N(0, K)` under noise
covariance `N = Γ⁻¹` leaves the quadratic form of `N(0, N + K)`. -/
def gp_f_collapse : Prop :=
  ∀ (n : ℕ) (K N Gam : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ),
    N * Gam = 1 → Gamᵀ = Gam → IsUnit K.det → IsUnit (K⁻¹ + Gam).det →
    y ⬝ᵥ Gam *ᵥ y - (Gam *ᵥ y) ⬝ᵥ (K⁻¹ + Gam)⁻¹ *ᵥ (Gam *ᵥ y) = y ⬝ᵥ (N + K)⁻¹ *ᵥ y

/-- Capstone: the Schur marginal computed from the hoisted statistics alone
(`G = ΦᵀΦ`, `Φᵀy`, `yᵀy`) with prior `w ~ N(0, Q⁻¹)` is the dense `N`-observation
log-density `ln N(y | 0, σ² I + Φ Q⁻¹ Φᵀ)`. -/
def hoisted_schur_eq_dense_marginal : Prop :=
  ∀ (n p : ℕ) (Phi : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (sigma : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ),
    0 < sigma → 0 < Q.det → 0 < (Q + (sigma ^ 2)⁻¹ • (hoist Phi y).gram).det →
    (-(n * Real.log sigma) - n * halfLn2Pi - 0.5 * ((sigma ^ 2)⁻¹ * (hoist Phi y).yty))
        + 0.5 * (((sigma ^ 2)⁻¹ • (hoist Phi y).aty)
            ⬝ᵥ (Q + (sigma ^ 2)⁻¹ • (hoist Phi y).gram)⁻¹
              *ᵥ ((sigma ^ 2)⁻¹ • (hoist Phi y).aty))
        - 0.5 * Real.log (Q + (sigma ^ 2)⁻¹ • (hoist Phi y).gram).det
        + 0.5 * Real.log Q.det
      = -(n * halfLn2Pi)
        - 0.5 * (y ⬝ᵥ (sigma ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + Phi * Q⁻¹ * Phiᵀ)⁻¹ *ᵥ y)
        - 0.5 * Real.log (sigma ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + Phi * Q⁻¹ * Phiᵀ).det

/-! ## 3. `OrdinalAndWalls.lean` -/

/-- The support chart is a bijection of `ℝ` onto `(0, m)`. -/
def wall_chart_bijection : Prop :=
  ∀ m : ℝ, 0 < m → Set.BijOn (Walls.ndt m) Set.univ (Set.Ioo 0 m)

/-- The chart has a strictly positive derivative `m · sigmoid(h) · sigmoid(-h)`. -/
def wall_chart_deriv : Prop :=
  ∀ m h : ℝ, 0 < m →
    HasDerivAt (Walls.ndt m) (m * Real.sigmoid h * Real.sigmoid (-h)) h
      ∧ 0 < m * Real.sigmoid h * Real.sigmoid (-h)

/-- The wall is removed: every chart value is strictly below every response time. -/
def wall_chart_support : Prop :=
  ∀ m h rt : ℝ, 0 < m → m ≤ rt → 0 < Walls.ndt m h ∧ Walls.ndt m h < rt

/-- The substituted coordinate reproduces `ndt = exp(c0 + c1 z) = m · sigmoid(h)`. -/
def wall_chart_subst : Prop :=
  ∀ m c0 c1 h : ℝ, 0 < m → c1 ≠ 0 →
    Real.exp (c0 + c1 * Walls.zOf m c0 c1 h) = Walls.ndt m h

/-- Exact log-Jacobian of the substitution: `dz/dh = sigmoid(-h) / c1` and
`ln |dz/dh| = ln sigmoid(-h) - ½ ln(c1²)`, the factor the planner adds. -/
def wall_chart_log_jacobian : Prop :=
  ∀ m c0 c1 h : ℝ, 0 < m → c1 ≠ 0 →
    HasDerivAt (Walls.zOf m c0 c1) (Real.sigmoid (-h) / c1) h
      ∧ Real.log |Real.sigmoid (-h) / c1| = Walls.logJac c1 h

/-- Change of variables: integrating over `ndt ∈ (0, m)` equals integrating the
pulled-back integrand times the chart Jacobian over the whole line. -/
def wall_chart_pullback : Prop :=
  ∀ (m : ℝ) (f : ℝ → ℝ), 0 < m →
    ∫ t in Set.Ioo 0 m, f t
      = ∫ h, (m * Real.sigmoid h * Real.sigmoid (-h)) * f (Walls.ndt m h)

/-- `H_j ≥ 0` on `[lo, ∞)` for non-negative continuous weights. -/
def prefix_nonneg : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ), (∀ j, Continuous (w j)) → (∀ j s, 0 ≤ w j s) →
    ∀ (j : ℕ) (t : ℝ), lo ≤ t → 0 ≤ Ordinal.prefixH w lo j t

/-- `H_j` is monotone on `[lo, ∞)`. -/
def prefix_mono : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ), (∀ j, Continuous (w j)) → (∀ j s, 0 ≤ w j s) →
    ∀ j : ℕ, MonotoneOn (Ordinal.prefixH w lo j) (Set.Ici lo)

/-- `H_{j+1}' = w_j H_j`: the backward sampler draws `s_j` with density `∝ w_j H_j`. -/
def prefix_hasDerivAt : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ), (∀ j, Continuous (w j)) →
    ∀ (j : ℕ) (t : ℝ),
      HasDerivAt (Ordinal.prefixH w lo (j + 1)) (w j t * Ordinal.prefixH w lo j t) t

/-- `H_j > 0` on `(lo, ∞)` for strictly positive weights, so every normalisation
below divides by a non-zero number. -/
def prefix_pos : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ), (∀ j, Continuous (w j)) → (∀ j s, 0 < w j s) →
    ∀ (j : ℕ) (t : ℝ), lo < t → 0 < Ordinal.prefixH w lo j t

/-- Each backward conditional `s_j | s_{j+1} = u` is a normalised density on `(lo, u)`. -/
def prefix_backward_normalized : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ), (∀ j, Continuous (w j)) → (∀ j s, 0 < w j s) →
    ∀ (j : ℕ) (u : ℝ), lo < u →
      ∫ s in lo..u, w j s * Ordinal.prefixH w lo j s / Ordinal.prefixH w lo (j + 1) u = 1

/-- Normalisation identity across `m` integrated cutpoints: the product of the backward
conditionals telescopes to the ordered joint density divided by the marginal `H_m(hi)`
(`s m = hi`). -/
def prefix_telescoping : Prop :=
  ∀ (w : ℕ → ℝ → ℝ) (lo : ℝ) (m : ℕ) (s : ℕ → ℝ),
    (∀ j, j ≤ m → Ordinal.prefixH w lo j (s j) ≠ 0) →
    ∏ j ∈ Finset.range m,
        (w j (s j) * Ordinal.prefixH w lo j (s j) / Ordinal.prefixH w lo (j + 1) (s (j + 1)))
      = (∏ j ∈ Finset.range m, w j (s j)) / Ordinal.prefixH w lo m (s m)

/-- Flat weights give the volume of the ordered simplex: `H_j(t) = (t - lo)^j / j!`. -/
def prefix_uniform : Prop :=
  ∀ (lo : ℝ) (j : ℕ) (t : ℝ),
    Ordinal.prefixH (fun _ _ => 1) lo j t = (t - lo) ^ j / (j.factorial : ℝ)

/-- Interval addition encloses the sum. -/
def interval_add_sound : Prop :=
  ∀ (R : Rounding) (I J : Interval) (a b : ℝ), I.Contains a → J.Contains b →
    (Interval.add R I J).Contains (a + b)

/-- Interval subtraction encloses the difference. -/
def interval_sub_sound : Prop :=
  ∀ (R : Rounding) (I J : Interval) (a b : ℝ), I.Contains a → J.Contains b →
    (Interval.sub R I J).Contains (a - b)

/-- Interval negation encloses the negation. -/
def interval_neg_sound : Prop :=
  ∀ (I : Interval) (a : ℝ), I.Contains a → (Interval.neg I).Contains (-a)

/-- Interval multiplication encloses the product. -/
def interval_mul_sound : Prop :=
  ∀ (R : Rounding) (I J : Interval) (a b : ℝ), I.Contains a → J.Contains b →
    (Interval.mul R I J).Contains (a * b)

/-- Interval squaring encloses the square. -/
def interval_sq_sound : Prop :=
  ∀ (R : Rounding) (I : Interval) (a : ℝ), I.Contains a → (Interval.sq R I).Contains (a * a)

/-- Interval exponential encloses the exponential. -/
def interval_exp_sound : Prop :=
  ∀ (R : Rounding) (I : Interval) (a : ℝ), I.Contains a →
    (Interval.exp R I).Contains (Real.exp a)

/-! ## 4. `CertifiedCore.lean` -/

/-- Cell mass enclosure: `lo ≤ r ≤ hi` on a cell of reference mass `Q` gives
`Q e^{lo} ≤ ∫_cell e^{r} ≤ Q e^{hi}` (`a_k = Q_k e^{lo_k}`, `b_k = Q_k e^{hi_k}`). -/
def cell_mass_enclosure : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (A : Set Ω) (r : Ω → ℝ) (lo hi : ℝ),
    MeasurableSet A → ν A ≠ ⊤ → AEStronglyMeasurable r (ν.restrict A) →
    (∀ x ∈ A, lo ≤ r x ∧ r x ≤ hi) →
    ν.real A * Real.exp lo ≤ ∫ x in A, Real.exp (r x) ∂ν
      ∧ ∫ x in A, Real.exp (r x) ∂ν ≤ ν.real A * Real.exp hi

/-- Astra's `T1` certificate against every test function with values in `[0, 1]`:
for a minorant `0 ≤ g ≤ f`, a certified `0 < M ≤ ∫ g` and `U ≥ ∫ (f - g)`,
`|E_p φ - E_{g/∫g} φ| ≤ U / (M + U)`. -/
def tv_test_functions : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g φ : Ω → ℝ) (M U : ℝ),
    Integrable f μ → Integrable g μ → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
    0 < M → M ≤ ∫ x, g x ∂μ → ∫ x, (f x - g x) ∂μ ≤ U →
    AEStronglyMeasurable φ μ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
    |(∫ x, φ x * f x ∂μ) / (∫ x, f x ∂μ) - (∫ x, φ x * g x ∂μ) / (∫ x, g x ∂μ)|
      ≤ U / (M + U)

/-- Astra's all-events `T1` TV certificate: `|p(A) - (g/∫g)(A)| ≤ U / (M + U)` for
every event `A`. -/
def tv_all_events : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (M U : ℝ),
    Integrable f μ → Integrable g μ → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
    0 < M → M ≤ ∫ x, g x ∂μ → ∫ x, (f x - g x) ∂μ ≤ U →
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, f x ∂μ) / (∫ x, f x ∂μ) - (∫ x in A, g x ∂μ) / (∫ x, g x ∂μ)|
        ≤ U / (M + U)

/-- The certificate in the form `run_certified_core` reports it: disjoint cells with
certified masses `a_k ≤ ∫_cell g`, `∫_cell f ≤ b_k`, a minorant supported on the cells and
an exterior ceiling `u_ext`, with `M = Σ a_k` and `U = u_ext + Σ (b_k - a_k)`. -/
def tv_cells : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {K : Type} [Fintype K]
    (cell : K → Set Ω) (f g : Ω → ℝ) (a b : K → ℝ) (uExt : ℝ),
    (∀ k, MeasurableSet (cell k)) → Pairwise (Function.onFun Disjoint cell) →
    Integrable f μ → Integrable g μ → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
    (∀ x, x ∉ ⋃ k, cell k → g x = 0) →
    (∀ k, a k ≤ ∫ x in cell k, g x ∂μ) → (∀ k, ∫ x in cell k, f x ∂μ ≤ b k) →
    ∫ x in (⋃ k, cell k)ᶜ, f x ∂μ ≤ uExt → 0 < ∑ k, a k →
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, f x ∂μ) / (∫ x, f x ∂μ) - (∫ x in A, g x ∂μ) / (∫ x, g x ∂μ)|
        ≤ (uExt + ∑ k, (b k - a k)) / ((∑ k, a k) + (uExt + ∑ k, (b k - a k)))

/-- Non-expansion under exact conditional restoration: extending both laws by the same
Markov kernel `κ` (the exact conditional of the eliminated coordinates) keeps the
certificate for every joint event. -/
def tv_restoration : Prop :=
  ∀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) (f g : Ω → ℝ)
    (M U : ℝ) (κ : Kernel Ω Y) [IsMarkovKernel κ],
    Measurable f → Measurable g → Integrable f μ → Integrable g μ →
    (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
    0 < M → M ≤ ∫ x, g x ∂μ → ∫ x, (f x - g x) ∂μ ≤ U →
    ∀ B : Set (Ω × Y), MeasurableSet B →
      |((μ.withDensity fun x => ENNReal.ofReal (f x / ∫ x', f x' ∂μ)) ⊗ₘ κ).real B
          - ((μ.withDensity fun x => ENNReal.ofReal (g x / ∫ x', g x' ∂μ)) ⊗ₘ κ).real B|
        ≤ U / (M + U)

/-- The reported `tv_bound` is `U / (M + U)` on valid inputs, lies in `[0, 1)`, and is
monotone in the gap `U`. -/
def tv_bound_range : Prop :=
  ∀ M U U' : ℝ, 0 < M → 0 ≤ U → U ≤ U' →
    Cert.tvBound M U = U / (M + U) ∧ 0 ≤ Cert.tvBound M U ∧ Cert.tvBound M U < 1
      ∧ Cert.tvBound M U ≤ Cert.tvBound M U'

/-- Fable's Theorem A, lower bound (Cauchy–Schwarz): under budget `Σ n_k c_k ≤ B`, the
stratified variance `Σ σ_k² / n_k` is at least `(Σ σ_k √c_k)² / B`. -/
def theoremA_lower : Prop :=
  ∀ {K : Type} [Fintype K] (sigma c n : K → ℝ) (B : ℝ),
    (∀ k, 0 ≤ sigma k) → (∀ k, 0 < c k) → (∀ k, 0 < n k) → 0 < B →
    ∑ k, n k * c k ≤ B →
    (∑ k, sigma k * Real.sqrt (c k)) ^ 2 / B ≤ ∑ k, sigma k ^ 2 / n k

/-- Fable's Theorem A, attainment: `n_k ∝ σ_k / √c_k` spends the budget exactly and
attains `(Σ σ_k √c_k)² / B`. -/
def theoremA_attained : Prop :=
  ∀ {K : Type} [Fintype K] [Nonempty K] (sigma c : K → ℝ) (B : ℝ),
    (∀ k, 0 < sigma k) → (∀ k, 0 < c k) → 0 < B →
    (∀ k, 0 < B * sigma k / (Real.sqrt (c k) * ∑ j, sigma j * Real.sqrt (c j)))
      ∧ ∑ k, B * sigma k / (Real.sqrt (c k) * ∑ j, sigma j * Real.sqrt (c j)) * c k = B
      ∧ ∑ k, sigma k ^ 2 / (B * sigma k / (Real.sqrt (c k) * ∑ j, sigma j * Real.sqrt (c j)))
          = (∑ k, sigma k * Real.sqrt (c k)) ^ 2 / B

/-- Fable's Theorem A, cell-local method selection: over every method assignment and
every allocation within budget, the variance is at least
`Var* = (Σ_k min_m σ_{m,k} √c_{m,k})² / B`. -/
def theoremA_cell_local_lower : Prop :=
  ∀ {K Mth : Type} [Fintype K] [Fintype Mth] [Nonempty Mth] (sigma c : Mth → K → ℝ)
    (B : ℝ) (m : K → Mth) (n : K → ℝ),
    (∀ j k, 0 ≤ sigma j k) → (∀ j k, 0 < c j k) → (∀ k, 0 < n k) → 0 < B →
    ∑ k, n k * c (m k) k ≤ B →
    (∑ k, Finset.univ.inf' Finset.univ_nonempty fun j => sigma j k * Real.sqrt (c j k)) ^ 2 / B
      ≤ ∑ k, sigma (m k) k ^ 2 / n k

/-- Fable's Theorem A, cell-local method selection: `Var*` is attained by choosing in
each cell a method that minimises `σ_{m,k} √c_{m,k}` and allocating `n_k ∝ σ_k / √c_k`. -/
def theoremA_cell_local_attained : Prop :=
  ∀ {K Mth : Type} [Fintype K] [Nonempty K] [Fintype Mth] [Nonempty Mth]
    (sigma c : Mth → K → ℝ) (B : ℝ),
    (∀ j k, 0 < sigma j k) → (∀ j k, 0 < c j k) → 0 < B →
    ∃ (m : K → Mth) (n : K → ℝ),
      (∀ k j, sigma (m k) k * Real.sqrt (c (m k) k) ≤ sigma j k * Real.sqrt (c j k))
        ∧ (∀ k, 0 < n k) ∧ ∑ k, n k * c (m k) k = B
        ∧ ∑ k, sigma (m k) k ^ 2 / n k
            = (∑ k, Finset.univ.inf' Finset.univ_nonempty
                fun j => sigma j k * Real.sqrt (c j k)) ^ 2 / B

/-- Popoviciu's inequality: a weight in `[a, b]` has variance at most `(b - a)² / 4`. -/
def theoremB_popoviciu : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (a b : ℝ), AEMeasurable X μ → (∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) →
    variance X μ ≤ (b - a) ^ 2 / 4

/-- The stratified estimator is unbiased for `Σ_k Z_k`. -/
def theoremB_unbiased : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {K : Type} [Fintype K] (n : K → ℕ)
    (X : (k : K) → Fin (n k) → Ω → ℝ) (Z : K → ℝ),
    (∀ k, 0 < n k) → (∀ k i, Integrable (X k i) μ) → (∀ k i, ∫ ω, X k i ω ∂μ = Z k) →
    ∫ ω, Cert.zHat n X ω ∂μ = ∑ k, Z k

/-- Fable's Theorem B: with independent bounded weights `W_{k,i} ∈ [a_k, b_k]`,
`Var(Ẑ) ≤ Σ_k (b_k - a_k)² / (4 n_k)` (`sd_upper_bound² = hoeffding_variance_proxy / 4`). -/
def theoremB_stratified : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Type}
    [Fintype K] (n : K → ℕ) (X : (k : K) → Fin (n k) → Ω → ℝ) (a b : K → ℝ),
    (∀ k, 0 < n k) → (∀ k i, Measurable (X k i)) →
    iIndepFun (fun q : (k : K) × Fin (n k) => X q.1 q.2) μ →
    (∀ k i, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc (a k) (b k)) →
    variance (Cert.zHat n X) μ ≤ ∑ k, (b k - a k) ^ 2 / (4 * (n k : ℝ))

/-- Width-proportional allocation `n_k = N g_k / Δ` turns the Theorem-B bound into
`Δ² / (4N)`, that is `sd(Ẑ) ≤ Δ / (2 √N)`. -/
def theoremB_proportional : Prop :=
  ∀ {K : Type} [Fintype K] (g : K → ℝ) (N : ℝ), (∀ k, 0 < g k) → 0 < N →
    ∑ k, g k ^ 2 / (4 * (N * g k / ∑ j, g j)) = (∑ k, g k) ^ 2 / (4 * N)
      ∧ Real.sqrt ((∑ k, g k) ^ 2 / (4 * N)) = (∑ k, g k) / (2 * Real.sqrt N)

/-- Hoeffding's inequality for the stratified estimator:
`P(|Ẑ - E Ẑ| ≥ t) ≤ 2 exp(-2 t² / V)` with `V = Σ_k (b_k - a_k)² / n_k`
(`hoeffding_tail_prob`). -/
def theoremB_hoeffding : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Type}
    [Fintype K] (n : K → ℕ) (X : (k : K) → Fin (n k) → Ω → ℝ) (a b : K → ℝ) (t : ℝ),
    (∀ k, 0 < n k) → (∀ k i, Measurable (X k i)) →
    iIndepFun (fun q : (k : K) × Fin (n k) => X q.1 q.2) μ →
    (∀ k i, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc (a k) (b k)) → 0 < t →
    μ.real {ω | t ≤ |Cert.zHat n X ω - ∫ ω', Cert.zHat n X ω' ∂μ|}
      ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ k, (b k - a k) ^ 2 / (n k : ℝ))

/-- The admission cost has a unique global minimiser `h*`, and at `h*` the
enclosure-to-sampling work ratio is exactly `2p : d_c`. -/
def work_ratio_h : Prop :=
  ∀ (R cCell Mp eps cEval : ℝ) (d p : ℕ),
    0 < R → 0 < cCell → 0 < Mp → 0 < eps → 0 < cEval → 0 < d → 0 < p →
    0 < Cert.hStar R cCell Mp eps cEval d p
      ∧ (∀ h, 0 < h → Cert.costH R cCell Mp eps cEval d p (Cert.hStar R cCell Mp eps cEval d p)
            ≤ Cert.costH R cCell Mp eps cEval d p h)
      ∧ (∀ h, 0 < h → Cert.costH R cCell Mp eps cEval d p h
            = Cert.costH R cCell Mp eps cEval d p (Cert.hStar R cCell Mp eps cEval d p) →
          h = Cert.hStar R cCell Mp eps cEval d p)
      ∧ (R / Cert.hStar R cCell Mp eps cEval d p) ^ d * cCell
          / ((Mp * Cert.hStar R cCell Mp eps cEval d p ^ p
              / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval)
          = 2 * (p : ℝ) / (d : ℝ)

/-- The cost decreases up to `h*`, so the clamp `h = min(h*, R)` of
`assess_cost_admission` is the minimiser over the admissible sides `(0, R]`. -/
def work_ratio_clamp : Prop :=
  ∀ (R cCell Mp eps cEval : ℝ) (d p : ℕ),
    0 < R → 0 < cCell → 0 < Mp → 0 < eps → 0 < cEval → 0 < d → 0 < p →
    ∀ h, 0 < h → h ≤ R →
      Cert.costH R cCell Mp eps cEval d p (min (Cert.hStar R cCell Mp eps cEval d p) R)
        ≤ Cert.costH R cCell Mp eps cEval d p h

/-- The same law in the cell count: `N c_cell + (A N^{-p/d})² c_eval / (4 ε²)` has the
unique minimiser `N*`, with `N* c_cell / (n* c_eval) = 2p / d_c`. -/
def work_ratio_N : Prop :=
  ∀ (cCell A eps cEval : ℝ) (d p : ℕ),
    0 < cCell → 0 < A → 0 < eps → 0 < cEval → 0 < d → 0 < p →
    0 < Cert.nStar cCell A eps cEval d p
      ∧ (∀ N, 0 < N → Cert.costN cCell A eps cEval d p (Cert.nStar cCell A eps cEval d p)
            ≤ Cert.costN cCell A eps cEval d p N)
      ∧ (∀ N, 0 < N → Cert.costN cCell A eps cEval d p N
            = Cert.costN cCell A eps cEval d p (Cert.nStar cCell A eps cEval d p) →
          N = Cert.nStar cCell A eps cEval d p)
      ∧ Cert.nStar cCell A eps cEval d p * cCell
          / ((A * Cert.nStar cCell A eps cEval d p ^ (-((p : ℝ) / (d : ℝ)))) ^ 2
              / (4 * eps ^ 2) * cEval)
          = 2 * (p : ℝ) / (d : ℝ)

/-! ## 5. `Spdmp.lean` -/

/-- The barrier rate is the directional derivative of the energy `-n ln x` along the ray. -/
def barrier_rate_is_energy_slope : Prop :=
  ∀ x v n s : ℝ, 0 < x + s * v →
    HasDerivAt (fun s' => -(n * Real.log (x + s' * v))) (Spdmp.barrierRate x v n s) s

/-- Exact hazard inversion: `t = (x / |v|)(1 - e^{-E/n})` lies strictly before the pole
`x / |v|`, solves `∫_0^t n|v| / (x - s|v|) ds = E`, and leaves the coordinate at
`x e^{-E/n} > 0`. -/
def barrier_time_solves : Prop :=
  ∀ x v n E : ℝ, 0 < x → v < 0 → 0 < n → 0 < E →
    0 < Spdmp.barrierTime x v n E ∧ Spdmp.barrierTime x v n E < x / (-v)
      ∧ ∫ s in (0 : ℝ)..Spdmp.barrierTime x v n E, Spdmp.barrierRate x v n s = E
      ∧ x + Spdmp.barrierTime x v n E * v = x * Real.exp (-E / n)

/-- The integrated hazard is `-n ln(1 + t v / x)` before the pole, so the event time is
the unique solution of `Λ(t) = E`. -/
def barrier_time_unique : Prop :=
  ∀ x v n E t : ℝ, 0 < x → v < 0 → 0 < n → 0 < E → 0 ≤ t → t < x / (-v) →
    (∫ s in (0 : ℝ)..t, Spdmp.barrierRate x v n s) = -(n * Real.log ((x + t * v) / x))
      ∧ ((∫ s in (0 : ℝ)..t, Spdmp.barrierRate x v n s) = E → t = Spdmp.barrierTime x v n E)

/-- Trajectories never reach the wall: up to and including the barrier event the
coordinate stays strictly positive, for every exponential draw `E`. -/
def barrier_never_hits : Prop :=
  ∀ x v n E s : ℝ, 0 < x → v < 0 → 0 < n → 0 < E →
    0 ≤ s → s ≤ Spdmp.barrierTime x v n E → 0 < x + s * v

/-- Ising inclusion-mask face-flux balance: on the face `x_i = 0`, the inflow
`s_i f_{S ∪ {i}}(x_S, 0)` equals the release outflow `κ_i(x_S) f_S(x_S)`. -/
def ising_face_flux_balance : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (kappa0 s h J : ℝ) (U : (V → ℝ) → ℝ) (S : Finset V) (i : V) (x : V → ℝ),
    0 < s → i ∉ S →
    s * Spdmp.faceDensity kappa0 s h J G U (insert i S) x
      = Spdmp.stickyRate kappa0 h J G S i * Spdmp.faceDensity kappa0 s h J G U S x

/-- The release rate in solved form: `κ_i(x_S) = s_i f_{S ∪ {i}}(x_S, 0) / f_S(x_S)`. -/
def ising_release_rate : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (kappa0 s h J : ℝ) (U : (V → ℝ) → ℝ) (S : Finset V) (i : V) (x : V → ℝ),
    0 < s → 0 < kappa0 → i ∉ S →
    Spdmp.stickyRate kappa0 h J G S i
      = s * Spdmp.faceDensity kappa0 s h J G U (insert i S) x
          / Spdmp.faceDensity kappa0 s h J G U S x

/-- `partial_deriv_lazy` is the partial derivative of the documented slab energy. -/
def ising_slab_partial : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tau beta : ℝ) (mu x : V → ℝ) (i : V),
    HasDerivAt (fun t => Spdmp.slabEnergy tau beta mu G (Function.update x i t))
      (Spdmp.slabGrad tau beta mu G x i) (x i)

/-- The Zig-Zag rate along a ray is exactly affine: `v_i ∂_i U(x + s v) = a + b s` with
the `(a, b)` of `event_bound_and_horizon_lazy`. -/
def ising_ray_rate_affine : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tau beta : ℝ) (mu x v : V → ℝ) (i : V) (s : ℝ),
    v i * Spdmp.slabGrad tau beta mu G (fun j => x j + s * v j) i
      = Spdmp.slabRateA tau beta mu G x v i + Spdmp.slabRateB tau beta G v i * s

/-- Lubachevsky conservative lookahead: a path with right-derivative bounded by `c` on
the window `[t, t + Δ]` moves at most `c (s - t) ≤ c Δ`. -/
def lookahead_bound : Prop :=
  ∀ (x v : ℝ → ℝ) (t Δ c : ℝ), 0 ≤ Δ →
    ContinuousOn x (Set.Icc t (t + Δ)) →
    (∀ s ∈ Set.Ico t (t + Δ), HasDerivWithinAt x (v s) (Set.Ici s) s) →
    (∀ s ∈ Set.Ico t (t + Δ), |v s| ≤ c) →
    ∀ s ∈ Set.Icc t (t + Δ), |x s - x t| ≤ c * (s - t) ∧ |x s - x t| ≤ c * Δ

/-- The unit-speed case: `|v_j| ≤ 1 ⟹ |x_j(s) - x_j(t)| ≤ Δ` on `[t, t + Δ]`. -/
def lookahead_unit_speed : Prop :=
  ∀ (x v : ℝ → ℝ) (t Δ : ℝ), 0 ≤ Δ →
    ContinuousOn x (Set.Icc t (t + Δ)) →
    (∀ s ∈ Set.Ico t (t + Δ), HasDerivWithinAt x (v s) (Set.Ici s) s) →
    (∀ s ∈ Set.Ico t (t + Δ), |v s| ≤ 1) →
    ∀ s ∈ Set.Icc t (t + Δ), |x s - x t| ≤ Δ

/-! ## 6. `SbiCalibration.lean` -/

/-- Order statistics by counting: in any sorted permutation of the scores, `x` is at most
the entry of rank `k` iff fewer than `k` scores are strictly below `x`. -/
def conformal_sorted_rank : Prop :=
  ∀ (l l' : List ℝ) (k : ℕ) (x : ℝ), l'.Perm l → l'.Pairwise (· ≤ ·) →
    0 < k → k ≤ l.length →
    (x ≤ l'.getD (k - 1) 0 ↔ (l.filter fun s => decide (s < x)).length < k)

/-- `SplitConformalCalibrator::contains` by counting, in all three threshold branches. -/
def conformal_contains_iff : Prop :=
  ∀ (scores : List ℝ) (alpha x : ℝ),
    ((x : EReal) ≤ Conformal.threshold scores alpha
      ↔ (scores.filter fun s => decide (s < x)).length
          < Conformal.orderRank scores.length alpha)

/-- The rank `k = ⌈(n + 1)(1 - α)⌉` satisfies `1 ≤ k ≤ n + 1` and `k / (n + 1) ≥ 1 - α`. -/
def conformal_rank_bounds : Prop :=
  ∀ (n : ℕ) (alpha : ℝ), 0 < alpha → alpha < 1 →
    1 ≤ Conformal.orderRank n alpha ∧ Conformal.orderRank n alpha ≤ n + 1
      ∧ 1 - alpha ≤ (Conformal.orderRank n alpha : ℝ) / ((n : ℝ) + 1)

/-- Deterministic core: among `n + 1` scores, at least `k` of them have fewer than `k`
of the others strictly below them (ties allowed). -/
def conformal_count : Prop :=
  ∀ (n k : ℕ) (s : Fin (n + 1) → ℝ), k ≤ n + 1 →
    k ≤ (Finset.univ.filter fun i : Fin (n + 1) =>
      (Finset.univ.filter fun j : Fin (n + 1) => j ≠ i ∧ s j < s i).card < k).card

/-- Split-conformal finite-sample coverage: for exchangeable scores, the test score falls
below the Rust threshold of the `n` calibration scores with probability `≥ 1 - α`. -/
def conformal_coverage : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (S : Fin (n + 1) → Ω → ℝ) (alpha : ℝ),
    (∀ i, Measurable (S i)) → Conformal.Exchangeable μ S → 0 < alpha → alpha < 1 →
    1 - alpha ≤ μ.real {ω | ((S (Fin.last n) ω : ℝ) : EReal)
      ≤ Conformal.threshold (List.ofFn fun i : Fin n => S i.castSucc ω) alpha}

/-- `log_prob_block` is the log of the defensive mixture density. -/
def cap_log_prob_block : Prop :=
  ∀ lam lpPsi lpDef : ℝ, 0 < lam → lam < 1 →
    Cap.logAddExp (Real.log (1 - lam) + lpPsi) (Real.log lam + lpDef)
      = Real.log ((1 - lam) * Real.exp lpPsi + lam * Real.exp lpDef)

/-- Defensive bounded weights: if the target satisfies `0 ≤ f ≤ C · q_def`, the importance
weight against the mixture satisfies `w ≤ C / λ`. -/
def cap_weight_bounded : Prop :=
  ∀ {Θ : Type} (lam C : ℝ) (qPsi qDef f : Θ → ℝ), 0 < lam → lam ≤ 1 →
    (∀ θ, 0 ≤ qPsi θ) → (∀ θ, 0 < qDef θ) → (∀ θ, 0 ≤ f θ) → (∀ θ, f θ ≤ C * qDef θ) →
    ∀ θ, f θ / Cap.mixDensity lam qPsi qDef θ ≤ C / lam

/-- The prior-defensive case: `f = prior · L` with likelihood ceiling `0 ≤ L ≤ L_max` and
`q_def = prior` gives `w ≤ L_max / λ`. -/
def cap_weight_bounded_likelihood : Prop :=
  ∀ {Θ : Type} (lam Lmax : ℝ) (qPsi prior lik : Θ → ℝ), 0 < lam → lam ≤ 1 →
    (∀ θ, 0 ≤ qPsi θ) → (∀ θ, 0 < prior θ) → (∀ θ, 0 ≤ lik θ) → (∀ θ, lik θ ≤ Lmax) →
    ∀ θ, prior θ * lik θ / Cap.mixDensity lam qPsi prior θ ≤ Lmax / lam

/-- The single-block importance weight is unbiased for the block evidence `Z = ∫ f`. -/
def cap_weight_unbiased : Prop :=
  ∀ {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) (lam : ℝ) (qPsi qDef f : Θ → ℝ),
    0 < lam → lam ≤ 1 → Measurable qPsi → Measurable qDef →
    (∀ θ, 0 ≤ qPsi θ) → (∀ θ, 0 < qDef θ) →
    ∫ θ, f θ / Cap.mixDensity lam qPsi qDef θ
        ∂(μ.withDensity fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ))
      = ∫ θ, f θ ∂μ

/-- `block_csir_step`'s evidence estimate, the mean weight of the fresh draws only, is
unbiased for `Z`. -/
def cap_evidence_unbiased : Prop :=
  ∀ {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) (μ : Measure Θ)
    (lam : ℝ) (qPsi qDef f : Θ → ℝ) (nFresh : ℕ) (draw : Fin nFresh → Ω → Θ),
    0 < lam → lam ≤ 1 → Measurable qPsi → Measurable qDef → Measurable f →
    (∀ θ, 0 ≤ qPsi θ) → (∀ θ, 0 < qDef θ) → Integrable f μ → 0 < nFresh →
    (∀ k, Measurable (draw k)) →
    (∀ k, Measure.map (draw k) P
      = μ.withDensity fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ)) →
    ∫ ω, (∑ k, f (draw k ω) / Cap.mixDensity lam qPsi qDef (draw k ω)) / (nFresh : ℝ) ∂P
      = ∫ θ, f θ ∂μ

/-- Bounded weights bound the second moment: `E_q[w²] ≤ (C / λ) Z`, so `χ²` is finite. -/
def cap_second_moment : Prop :=
  ∀ {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) (lam C : ℝ) (qPsi qDef f : Θ → ℝ),
    0 < lam → lam ≤ 1 → Measurable qPsi → Measurable qDef → Measurable f →
    (∀ θ, 0 ≤ qPsi θ) → (∀ θ, 0 < qDef θ) → (∀ θ, 0 ≤ f θ) → (∀ θ, f θ ≤ C * qDef θ) →
    Integrable f μ →
    ∫ θ, (f θ / Cap.mixDensity lam qPsi qDef θ) ^ 2
        ∂(μ.withDensity fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ))
      ≤ C / lam * ∫ θ, f θ ∂μ

/-- `(1 + ρ₁) / (1 - ρ₁) = 1 + 2 (1 + χ²) / (K - 1)`: the exact and the simplified
objective are the same function. -/
def sqrt_alloc_simplify : Prop :=
  ∀ C chi2 K : ℝ, 0 ≤ chi2 → 1 < K →
    Cap.csirCost C chi2 K = (C + K) * (1 + 2 * (1 + chi2) / (K - 1))

/-- Exact Square-Root Allocation Law: `(C + K)(1 + ρ₁)/(1 - ρ₁)` has the unique minimiser
`K* = 1 + √(2 (1 + χ²)(C + 1))` on `K > 1`. -/
def sqrt_alloc_exact : Prop :=
  ∀ C chi2 : ℝ, 0 ≤ C → 0 ≤ chi2 →
    1 < 1 + Real.sqrt (2 * (1 + chi2) * (C + 1))
      ∧ (∀ K, 1 < K →
          Cap.csirCost C chi2 (1 + Real.sqrt (2 * (1 + chi2) * (C + 1))) ≤ Cap.csirCost C chi2 K)
      ∧ (∀ K, 1 < K →
          Cap.csirCost C chi2 K = Cap.csirCost C chi2 (1 + Real.sqrt (2 * (1 + chi2) * (C + 1))) →
          K = 1 + Real.sqrt (2 * (1 + chi2) * (C + 1)))

/-- The law as the Rust code and the design state it, `K = 1 + √(2 (1 + χ²) C)`, is the
unique minimiser of the objective that charges only the `K - 1` fresh candidates. -/
def sqrt_alloc_fresh : Prop :=
  ∀ C chi2 : ℝ, 0 < C → 0 ≤ chi2 →
    1 < 1 + Real.sqrt (2 * (1 + chi2) * C)
      ∧ (∀ K, 1 < K →
          Cap.csirCostFresh C chi2 (1 + Real.sqrt (2 * (1 + chi2) * C))
            ≤ Cap.csirCostFresh C chi2 K)
      ∧ (∀ K, 1 < K →
          Cap.csirCostFresh C chi2 K
            = Cap.csirCostFresh C chi2 (1 + Real.sqrt (2 * (1 + chi2) * C)) →
          K = 1 + Real.sqrt (2 * (1 + chi2) * C))

/-- The two laws differ: under the `C + K` cost, the `√(2 (1 + χ²) C)` law is strictly
worse than the exact optimum. -/
def sqrt_alloc_rust_suboptimal : Prop :=
  ∀ C chi2 : ℝ, 0 < C → 0 ≤ chi2 →
    Cap.csirCost C chi2 (1 + Real.sqrt (2 * (1 + chi2) * (C + 1)))
      < Cap.csirCost C chi2 (1 + Real.sqrt (2 * (1 + chi2) * C))

/-- `square_root_allocation_k` returns at least `2`, at least the continuous optimum of
the fresh-cost objective, and less than one above it once that optimum is `≥ 2`. -/
def sqrt_alloc_rust_k : Prop :=
  ∀ chi2 C : ℝ, 0 < C → 0 ≤ chi2 →
    2 ≤ Cap.squareRootAllocationK chi2 C
      ∧ 1 + Real.sqrt (2 * (1 + chi2) * C) ≤ (Cap.squareRootAllocationK chi2 C : ℝ)
      ∧ (1 ≤ Real.sqrt (2 * (1 + chi2) * C) →
          (Cap.squareRootAllocationK chi2 C : ℝ) < 1 + Real.sqrt (2 * (1 + chi2) * C) + 1)

/-- Integer step rule: with `a` the fixed cost and `b = 2 (1 + χ²)`, moving from `m` to
`m + 1` fresh candidates does not help iff `a b ≤ m (m + 1)`. -/
def sqrt_alloc_integer_step : Prop :=
  ∀ (a b : ℝ) (m : ℕ), 0 < a → 0 < b → 0 < m →
    ((a + m) * (1 + b / m) ≤ (a + (m + 1)) * (1 + b / (m + 1)) ↔ a * b ≤ m * (m + 1))

end Spec

end CascadeVNext
