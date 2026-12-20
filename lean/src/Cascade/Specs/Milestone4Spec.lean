import Cascade.Specs.Milestone3Spec
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Numenomics Cascade v5.4 — Milestone 4 frozen formal specification

Covers the remaining two production pillars of `Numenomics/numenomics`:

1. **Preconditioned Fully-Local Sticky Zig-Zag PDMP** (`crates/numenomics-algo/src/cascade_pdmp.rs`)
   - Exact 5-branch closed-form Poisson event-time inversion `LinearRateBound::sample_time`
     (`:55–140`).
   - Exact non-homogeneous Poisson thinning & unbiased control-variate subsampling
     (`:288–306, 1062–1079`).
   - Exact 1D and `d`-dimensional Preconditioned Sticky Zig-Zag infinitesimal generator
     invariance (`∫ L f dμ = 0`) for the spike-and-slab measure
     `μ(dx) ∝ exp(-U(x)) ∏_i (dx_i + κ_i⁻¹ δ_0(dx_i))`, plus uniqueness of the preconditioned
     unsticking flux balance `r_unstick = s_i κ_i` (`:17–20, 798–804, 1080–1091`).
   - Exact continuous-time piecewise-linear moment integrals (`LazyStats::advance_coord`,
     `:575–606`), lazy vs. eager trajectory bisimulation (`LazyCoordState::pos`, `:159–161`),
     and exact quadratic identity for `RefDistTracker` (`:611–722`).
2. **CROWN-OS* Certified Evidence Verifier** (`crates/numenomics-core/src/cert.rs:29–1191`)
   - Soundness of interval arithmetic (`add`, `sub`, `mul`, `sq`), affine box maximization,
     and concave quadratic-minus-affine maximization (`QuadraticLogTarget`, `:663–728`).
   - Classical 1D Gaussian Mills ratio inequality and `d`-dimensional `QuadraticLogTarget`
     exterior tail upper bound (`:549–661`).
   - Soundness of recursive axis-aligned BSP coverage (`verify_exact_box_coverage`, `:818–899`),
     per-cell integral bounds (`crown_cell_mass_bounds`, `:903–993`), and end-to-end
     `CrownOsVerifier` evidence enclosure (`:1014–1175`).
3. **Stein-SOS Certified Expectation Verifier** (`crates/numenomics-core/src/cert.rs:1197–1844`)
   - Exact `Dyadic` arithmetic homomorphism into `ℝ` (`:1202–1441`).
   - Exact Gram factorization `s(x) = m(x)ᵀ (L Lᵀ) m(x) ≥ 0` (`reconstruct_sos_poly_exact`,
     `:1605–1644`).
   - Normalizability and exact polynomial Stein identity `∫ (p_1 g' + p_0 g) p = 0` under
     `validate_normalizable_stein_operator` (`:1685–1720`).
   - Lower-bound, upper-bound, and end-to-end `SteinSosVerifier` certified expectation bounds
     (`:1741–1843`).

This file holds **only** data structures, definitions, and target statements as `def … : Prop`.
It is frozen and committed before any proof module is written.
`Cascade/Spec.lean`, `Cascade/Milestone2Spec.lean`, and `Cascade/Milestone3Spec.lean` are untouched.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set Polynomial
open scoped BigOperators ENNReal

namespace Cascade

/-! ## Section 1: Preconditioned Fully-Local Sticky Zig-Zag PDMP (`cascade_pdmp.rs`) -/

/-- Exact real-arithmetic model of `LinearRateBound::sample_time(a, b, E)` (`cascade_pdmp.rs:96–139`),
returning `some τ` when a finite Poisson event occurs and `none` (`f64::INFINITY`) when the total
integrated rate over `[0, ∞)` is `≤ E`. -/
def linearRateSampleTime (a b E : ℝ) : Option ℝ :=
  if b = 0 then
    if 0 < a then some (E / a) else none
  else if 0 < b then
    if 0 ≤ a then
      some ((2 * E) / (a + Real.sqrt (a ^ 2 + 2 * b * E)))
    else
      some ((-a / b) + Real.sqrt (2 * E / b))
  else
    -- b < 0
    if a ≤ 0 then
      none
    else if 2 * (-b) * E < a ^ 2 then
      some ((2 * E) / (a + a * Real.sqrt (1 - (2 * (-b) * E) / a ^ 2)))
    else
      none

/-- Continuous-time generator integral for the 1D Preconditioned Sticky Zig-Zag PDMP with
velocity scale `s > 0`, sticky rate `κ > 0`, unsticking rate `r ≥ 0`, `C¹` slab potential
`U : ℝ → ℝ` (with derivative `U'`), and piecewise-`C¹` test functions
`(fPlusNeg, fPlusPos, fMinusNeg, fMinusPos)` supported in `[-R, R]` (`R > 0`) representing
the `+s` and `-s` branches on `(-∞, 0)` and `(0, ∞)` respectively (`cascade_pdmp.rs:17–20, 798–804, 1080–1091`).

Includes:
- slab drift + reflection on `(-R, 0)` and `(0, R)` against `exp(-U(x)) dx`,
- sticky unsticking jumps from `(0, +)` to `(0⁺, +s)` and `(0, -)` to `(0⁻, -s)` at rate `r`
  against spike mass `κ⁻¹ exp(-U(0))` (with sticky boundary values `f_0^+ = fPlusNeg 0`,
  `f_0^- = fMinusPos 0`). -/
def stickyZigZag1DGenIntegral (s κ r R : ℝ) (U U' : ℝ → ℝ)
    (fPlusNeg fPlusNeg' fPlusPos fPlusPos' : ℝ → ℝ)
    (fMinusNeg fMinusNeg' fMinusPos fMinusPos' : ℝ → ℝ) : ℝ :=
  let slabNeg : ℝ :=
    ∫ x in (-R)..0,
      ((s * fPlusNeg' x + max 0 (s * U' x) * (fMinusNeg x - fPlusNeg x)) +
       ((-s) * fMinusNeg' x + max 0 (-s * U' x) * (fPlusNeg x - fMinusNeg x))) *
        Real.exp (-U x)
  let slabPos : ℝ :=
    ∫ x in (0 : ℝ)..R,
      ((s * fPlusPos' x + max 0 (s * U' x) * (fMinusPos x - fPlusPos x)) +
       ((-s) * fMinusPos' x + max 0 (-s * U' x) * (fPlusPos x - fMinusPos x))) *
        Real.exp (-U x)
  let stickyZero : ℝ :=
    κ⁻¹ * Real.exp (-U 0) *
      (r * (fPlusPos 0 - fPlusNeg 0) + r * (fMinusNeg 0 - fMinusPos 0))
  slabNeg + slabPos + stickyZero

/-- Lazy coordinate state update (`LazyStats::advance_coord`, `cascade_pdmp.rs:575–606`)
for a single coordinate over `[t_prev, t_now]` with constant velocity `v`: returns
`(x_new, active_dt, mean_int, sq_int)` over the observation window `[t_burn, t_total]`. -/
def lazyAdvanceStep (tBurn tTotal tPrev tNow xOld v : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let xNew := xOld + v * (tNow - tPrev)
  let t0 := max tPrev tBurn
  let t1 := min tNow tTotal
  if t0 < t1 ∧ v ≠ 0 then
    let dt := t1 - t0
    let x0 := xOld + v * (t0 - tPrev)
    let x1 := xOld + v * (t1 - tPrev)
    (xNew, dt, ((x0 + x1) / 2) * dt, (x0 ^ 2 + x0 * x1 + x1 ^ 2) * (dt / 3))
  else
    (xNew, 0, 0, 0)

/-- Folded eager advancement of a coordinate along a list of timestamps `ts` with constant
velocity `v`, returning `(x_final, active_time, mean_int, sq_int)`. -/
def eagerAdvanceList (tBurn tTotal v : ℝ) : ℝ → ℝ → List ℝ → ℝ × ℝ × ℝ × ℝ
  | _tPrev, xOld, [] => (xOld, 0, 0, 0)
  | tPrev, xOld, t :: rest =>
      let (x1, a1, m1, q1) := lazyAdvanceStep tBurn tTotal tPrev t xOld v
      let (xf, af, mf, qf) := eagerAdvanceList tBurn tTotal v t x1 rest
      (xf, a1 + af, m1 + mf, q1 + qf)

/-- Quadratic distance tracker state (`RefDistTracker`, `cascade_pdmp.rs:611–722`):
`a_k = (x_k(t_a) - x_ref_k) * inv_s_k`, `b_k = v_k * inv_s_k`. -/
def refDistQuad {d : ℕ} (tAnchor : ℝ) (a b : Vec d) (t : ℝ) : ℝ :=
  let dt := t - tAnchor
  (∑ k : Fin d, a k ^ 2) + 2 * dt * (∑ k : Fin d, a k * b k) + dt ^ 2 * (∑ k : Fin d, b k ^ 2)

/-- Target 1 (`cascade_pdmp.rs:96–139`): exact 5-branch closed-form inversion of
`LinearRateBound::sample_time`: for every `a, b ∈ ℝ` and `E > 0`,
1. `linearRateSampleTime a b E = some τ` implies `0 < τ` and `∫ s in 0..τ, max 0 (a + b * s) = E`;
2. `linearRateSampleTime a b E = none` iff `∀ τ ≥ 0, ∫ s in 0..τ, max 0 (a + b * s) ≤ E`. -/
def linearRateBoundIntegral : Prop :=
  ∀ (a b E : ℝ), 0 < E →
    (∀ τ : ℝ, linearRateSampleTime a b E = some τ →
      0 < τ ∧ (∫ s in (0 : ℝ)..τ, max 0 (a + b * s)) = E) ∧
    (linearRateSampleTime a b E = none ↔
      ∀ τ : ℝ, 0 ≤ τ → (∫ s in (0 : ℝ)..τ, max 0 (a + b * s)) ≤ E)

/-- Target 2 (`cascade_pdmp.rs:288–306, 1062–1079`): exact Poisson thinning rate identity and
unbiased subsampling cancellation:
1. If `0 ≤ lam ≤ lamBar`, then `(if 0 < lamBar then lamBar * (lam / lamBar) else 0) = lam`.
2. For any finite-mean random gradient `gHat : Ω → ℝ` under a probability measure `P` and
   velocity scale `s ∈ ℝ`, `∫ ω, (max 0 (s * gHat ω) - max 0 (-s * gHat ω)) ∂P = s * ∫ ω, gHat ω ∂P`. -/
def poissonThinningSound : Prop :=
  (∀ lam lamBar : ℝ, 0 ≤ lam → lam ≤ lamBar →
    (if 0 < lamBar then lamBar * (lam / lamBar) else 0) = lam) ∧
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gHat : Ω → ℝ) (s : ℝ),
    Integrable gHat P →
    ∫ ω, (max 0 (s * gHat ω) - max 0 (-s * gHat ω)) ∂P = s * ∫ ω, gHat ω ∂P)

/-- Target 3 (`cascade_pdmp.rs:17–20, 798–804, 1080–1091`): exact 1D Preconditioned Sticky
Zig-Zag infinitesimal generator invariance: with `r_unstick = s * κ`, the total generator
integral against `exp(-U(x)) (dx + κ⁻¹ δ_0(dx))` is identically `0` for all `s > 0`, `κ > 0`,
and compactly supported piecewise-`C¹` test functions. -/
def stickyZigZag1DGeneratorInvariant : Prop :=
  ∀ (s κ R : ℝ) (_hs : 0 < s) (_hκ : 0 < κ) (_hR : 0 < R)
    (U U' : ℝ → ℝ)
    (_hU : ∀ x, HasDerivAt U (U' x) x) (_hU' : Continuous U')
    (fPN fPN' fPP fPP' fMN fMN' fMP fMP' : ℝ → ℝ)
    (_hfPN : ∀ x, HasDerivAt fPN (fPN' x) x) (_hfPN' : Continuous fPN')
    (_hfPP : ∀ x, HasDerivAt fPP (fPP' x) x) (_hfPP' : Continuous fPP')
    (_hfMN : ∀ x, HasDerivAt fMN (fMN' x) x) (_hfMN' : Continuous fMN')
    (_hfMP : ∀ x, HasDerivAt fMP (fMP' x) x) (_hfMP' : Continuous fMP')
    (_hBdryNeg : fPN (-R) = 0 ∧ fMN (-R) = 0)
    (_hBdryPos : fPP R = 0 ∧ fMP R = 0),
    stickyZigZag1DGenIntegral s κ (s * κ) R U U' fPN fPN' fPP fPP' fMN fMN' fMP fMP' = 0

/-- Target 4 (`cascade_pdmp.rs:17–20`): flux-balance uniqueness: if unsticking rate `r`
makes the 1D preconditioned Sticky Zig-Zag generator integral vanish for all smooth compactly
supported test functions on `[-1, 1]` (with `U ≡ 0`), then necessarily `r = s * κ`. -/
def stickyFluxBalanceUnique : Prop :=
  ∀ (s κ r : ℝ), 0 < s → 0 < κ →
    (∀ (fPN fPN' fPP fPP' fMN fMN' fMP fMP' : ℝ → ℝ),
      (∀ x, HasDerivAt fPN (fPN' x) x) → Continuous fPN' →
      (∀ x, HasDerivAt fPP (fPP' x) x) → Continuous fPP' →
      (∀ x, HasDerivAt fMN (fMN' x) x) → Continuous fMN' →
      (∀ x, HasDerivAt fMP (fMP' x) x) → Continuous fMP' →
      (fPN (-1) = 0 ∧ fMN (-1) = 0) →
      (fPP 1 = 0 ∧ fMP 1 = 0) →
      stickyZigZag1DGenIntegral s κ r 1 (fun _ => 0) (fun _ => 0)
        fPN fPN' fPP fPP' fMN fMN' fMP fMP' = 0) →
    r = s * κ

/-- Target 5 (`cascade_pdmp.rs:11–20`): arbitrary-dimension `d` Preconditioned Sticky Zig-Zag
generator invariance: summing `d` coordinate-wise preconditioned Sticky Zig-Zag generators
(each with `r_i = s_i * κ_i` and arbitrary `x_{-i}`-dependent potential `U_i`) yields total
generator integral `0`. -/
def stickyZigZagMultiDimGenerator : Prop :=
  ∀ {d : ℕ} (s κ R : Fin d → ℝ)
    (_hs : ∀ i, 0 < s i) (_hκ : ∀ i, 0 < κ i) (_hR : ∀ i, 0 < R i)
    (U U' : Fin d → ℝ → ℝ)
    (_hU : ∀ i x, HasDerivAt (U i) (U' i x) x) (_hU' : ∀ i, Continuous (U' i))
    (fPN fPN' fPP fPP' fMN fMN' fMP fMP' : Fin d → ℝ → ℝ)
    (_hfPN : ∀ i x, HasDerivAt (fPN i) (fPN' i x) x) (_hfPN' : ∀ i, Continuous (fPN' i))
    (_hfPP : ∀ i x, HasDerivAt (fPP i) (fPP' i x) x) (_hfPP' : ∀ i, Continuous (fPP' i))
    (_hfMN : ∀ i x, HasDerivAt (fMN i) (fMN' i x) x) (_hfMN' : ∀ i, Continuous (fMN' i))
    (_hfMP : ∀ i x, HasDerivAt (fMP i) (fMP' i x) x) (_hfMP' : ∀ i, Continuous (fMP' i))
    (_hBdryNeg : ∀ i, fPN i (-(R i)) = 0 ∧ fMN i (-(R i)) = 0)
    (_hBdryPos : ∀ i, fPP i (R i) = 0 ∧ fMP i (R i) = 0)
    (wRest : Fin d → ℝ),
    ∑ i : Fin d, wRest i *
      stickyZigZag1DGenIntegral (s i) (κ i) (s i * κ i) (R i) (U i) (U' i)
        (fPN i) (fPN' i) (fPP i) (fPP' i) (fMN i) (fMN' i) (fMP i) (fMP' i) = 0

/-- Target 6 (`cascade_pdmp.rs:595–601`): exact continuous-time piecewise-linear first and
second moment integrals in `LazyStats::advance_coord`. -/
def piecewiseLinearMomentIntegrals : Prop :=
  ∀ (t0 t1 x0 v : ℝ),
    let x1 := x0 + v * (t1 - t0)
    (∫ t in t0..t1, (x0 + v * (t - t0))) = ((x0 + x1) / 2) * (t1 - t0) ∧
    (∫ t in t0..t1, (x0 + v * (t - t0)) ^ 2) = (x0 ^ 2 + x0 * x1 + x1 ^ 2) * ((t1 - t0) / 3)

/-- Target 7 (`cascade_pdmp.rs:159–161, 575–606`): lazy vs. eager trajectory bisimulation:
advancing a coordinate with constant velocity `v` over any non-decreasing chain of timestamps
`t_0 ≤ t_1 ≤ … ≤ t_n` produces the exact same `(x_final, active_time, mean_int, sq_int)` as
a single lazy jump from `t_0` directly to `t_n`. -/
def lazyEagerBisimulation : Prop :=
  ∀ (tBurn tTotal v t0 x0 : ℝ) (ts : List ℝ) (tEnd : ℝ),
    List.Pairwise (· ≤ ·) (t0 :: ts ++ [tEnd]) →
    eagerAdvanceList tBurn tTotal v t0 x0 (ts ++ [tEnd]) =
      lazyAdvanceStep tBurn tTotal t0 tEnd x0 v

/-- Target 8 (`cascade_pdmp.rs:611–722`): exact algebraic identity for `RefDistTracker`:
1. `refDistQuad tAnchor a b t = ∑_k ((x_k(t) - x_ref_k) * inv_s_k)^2`.
2. Updating coordinate `k` at `tNow` to `(xNew, vNew)` via `new_a = (xNew - x_ref_k) * inv_s_k - (vNew * inv_s_k) * (tNow - tAnchor)` preserves exactness at every `t ∈ ℝ`. -/
def refDistTrackerExact : Prop :=
  (∀ {d : ℕ} (tAnchor t : ℝ) (x0 v xRef invS : Vec d),
    let a : Vec d := fun k => (x0 k - xRef k) * invS k
    let b : Vec d := fun k => v k * invS k
    refDistQuad tAnchor a b t =
      ∑ k : Fin d, ((x0 k + v k * (t - tAnchor) - xRef k) * invS k) ^ 2) ∧
  (∀ {d : ℕ} (tAnchor tNow t : ℝ) (x0 v xRef invS : Vec d) (j : Fin d) (vNew : ℝ),
    let xNowJ := x0 j + v j * (tNow - tAnchor)
    let a : Vec d := fun k => (x0 k - xRef k) * invS k
    let b : Vec d := fun k => v k * invS k
    let b' : Vec d := Function.update b j (vNew * invS j)
    let a' : Vec d := Function.update a j ((xNowJ - xRef j) * invS j - (vNew * invS j) * (tNow - tAnchor))
    refDistQuad tAnchor a' b' t =
      ∑ k : Fin d,
        (((if k = j then xNowJ + vNew * (t - tNow) else x0 k + v k * (t - tAnchor)) - xRef k) *
          invS k) ^ 2)

/-! ## Section 2: CROWN-OS* Certified Evidence Verifier (`cert.rs:29–1191`) -/

/-- Exact real interval `[lo, hi]` modelling `cert::Interval` (`cert.rs:31–130`). -/
structure RealInterval where
  lo : ℝ
  hi : ℝ

/-- Membership `x ∈ [I.lo, I.hi]`. -/
def RealInterval.mem (I : RealInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Exact interval addition (`cert.rs:85–90`, outward-rounded in IEEE-754). -/
def RealInterval.add (a b : RealInterval) : RealInterval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Exact interval subtraction (`cert.rs:96–101`). -/
def RealInterval.sub (a b : RealInterval) : RealInterval :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Exact interval multiplication (`cert.rs:107–115`). -/
def RealInterval.mul (a b : RealInterval) : RealInterval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-- Exact interval square (`cert.rs:120–130`). -/
def RealInterval.sq (a : RealInterval) : RealInterval :=
  let x := a.lo * a.lo
  let y := a.hi * a.hi
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min x y, max x y⟩

/-- Axis-aligned closed box `∏_j [lo_j, hi_j]` in `Vec d`. -/
def boxSet {d : ℕ} (lo hi : Vec d) : Set (Vec d) :=
  {x : Vec d | ∀ j : Fin d, lo j ≤ x j ∧ x j ≤ hi j}

/-- Exact volume `∏_j (hi_j - lo_j)` of a non-empty axis-aligned box. -/
def boxVol {d : ℕ} (lo hi : Vec d) : ℝ :=
  ∏ j : Fin d, (hi j - lo j)

/-- Strict interior overlap predicate matching `boxes_overlap_strictly` (`cert.rs:799–811`). -/
def boxesOverlapStrictly {d : ℕ} (aLo aHi bLo bHi : Vec d) : Prop :=
  ∀ j : Fin d, max (aLo j) (bLo j) < min (aHi j) (bHi j)

/-- Inductive soundness characterization of recursive axis-aligned BSP box coverage
(`verify_exact_box_coverage`, `cert.rs:818–899`): either a single cell in `cells` contains
`[bLo, bHi]`, or there exists a coordinate `j` and split value `s ∈ (bLo j, bHi j)` such
that both sub-boxes `[bLo, bHi[j := s]]` and `[bLo[j := s], bHi]` are recursively covered. -/
inductive BspCovers {d : ℕ} (cells : List (Vec d × Vec d)) : Vec d → Vec d → Prop
  | leaf (bLo bHi : Vec d) (c : Vec d × Vec d) :
      c ∈ cells → (∀ j, c.1 j ≤ bLo j ∧ bHi j ≤ c.2 j) → BspCovers cells bLo bHi
  | split (bLo bHi : Vec d) (j : Fin d) (s : ℝ) :
      bLo j < s → s < bHi j →
      BspCovers cells bLo (Function.update bHi j s) →
      BspCovers cells (Function.update bLo j s) bHi →
      BspCovers cells bLo bHi

/-- Target 9 (`cert.rs:85–130`): interval arithmetic soundness for `add`, `sub`, `mul`, `sq`. -/
def intervalArithSound : Prop :=
  ∀ (a b : RealInterval) (x y : ℝ),
    a.mem x → b.mem y →
    (a.add b).mem (x + y) ∧
    (a.sub b).mem (x - y) ∧
    (a.mul b).mem (x * y) ∧
    a.sq.mem (x ^ 2)

/-- Target 10 (`cert.rs:952–955`): exact upper bound of an affine function `c + ∑_j a_j x_j`
over an axis-aligned box `∏_j [lo_j, hi_j]`. -/
def affineBoxMaxSound : Prop :=
  ∀ {d : ℕ} (lo hi slope : Vec d) (intercept : ℝ) (x : Vec d),
    x ∈ boxSet lo hi →
    intercept + vecDot slope x ≤
      intercept + ∑ j : Fin d, slope j * (if 0 ≤ slope j then hi j else lo j)

/-- Target 11 (`cert.rs:663–728`): exact concave quadratic-minus-affine maximum on `[lo, hi]`
used in `QuadraticLogTarget::log_target_minus_affine_upper`. -/
def quadraticMinusAffineMaxSound : Prop :=
  ∀ (q b a lo hi x : ℝ),
    0 ≤ q → lo ≤ x → x ≤ hi →
    let f := fun t : ℝ => (b - a) * t - (1 / 2 : ℝ) * q * t ^ 2
    f x ≤
      if 0 < q ∧ lo ≤ (b - a) / q ∧ (b - a) / q ≤ hi then
        max (max (f lo) (f hi)) ((b - a) ^ 2 / (2 * q))
      else
        max (f lo) (f hi)

/-- Target 12 (`cert.rs:550–661`): 1D Gaussian Mills ratio upper bound:
for `q > 0` and `r > 0`, `∫⁻ t in Ioi r, ofReal (exp (-½ q t²)) ≤ ofReal (exp (-½ q r²) / (q r))`. -/
def millsRatioTailBound : Prop :=
  ∀ (q r : ℝ), 0 < q → 0 < r →
    ∫⁻ t in Set.Ioi r, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * t ^ 2)) ∂volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * r ^ 2) / (q * r))

/-- Target 13 (`cert.rs:549–661`): exact `d`-dimensional `QuadraticLogTarget` exterior tail
upper bound via coordinate-wise Mills ratio and union bound. -/
def gaussianExteriorTailBound : Prop :=
  ∀ {d : ℕ} (c0 : ℝ) (b q lo hi : Vec d),
    (∀ j, 0 < q j) →
    (∀ j, lo j < b j / q j ∧ b j / q j < hi j) →
    let C := Real.exp (c0 + ∑ j : Fin d, (b j) ^ 2 / (2 * q j))
    let rLo : Vec d := fun j => b j / q j - lo j
    let rHi : Vec d := fun j => hi j - b j / q j
    let tailBound :=
      C * ∑ j : Fin d,
        (∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
          (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
           Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j))
    ∫⁻ x in (boxSet lo hi)ᶜ,
        ENNReal.ofReal (Real.exp (c0 + ∑ j : Fin d, (b j * x j - (1 / 2 : ℝ) * q j * (x j) ^ 2)))
        ∂volume ≤
      ENNReal.ofReal tailBound

/-- Target 14 (`cert.rs:818–899`): recursive axis-aligned BSP coverage soundness:
`BspCovers cells lo hi` implies every point of `boxSet lo hi` belongs to some cell in `cells`. -/
def bspBoxCoverageSound : Prop :=
  ∀ {d : ℕ} (cells : List (Vec d × Vec d)) (lo hi : Vec d),
    BspCovers cells lo hi →
    ∀ x : Vec d, x ∈ boxSet lo hi → ∃ c ∈ cells, x ∈ boxSet c.1 c.2

/-- Target 15 (`cert.rs:903–993`): per-cell integral lower and upper enclosure in
`crown_cell_mass_bounds`. -/
def crownCellIntegralBounds : Prop :=
  ∀ {d : ℕ} (lo hi slope : Vec d) (intercept logLo : ℝ) (logTarget : Vec d → ℝ),
    (∀ j, lo j ≤ hi j) →
    (∀ x ∈ boxSet lo hi, logLo ≤ logTarget x ∧ logTarget x ≤ intercept + vecDot slope x) →
    let linMax := intercept + ∑ j : Fin d, slope j * (if 0 ≤ slope j then hi j else lo j)
    ENNReal.ofReal (Real.exp logLo * boxVol lo hi) ≤
      ∫⁻ x in boxSet lo hi, ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ∧
    ∫⁻ x in boxSet lo hi, ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ≤
      ENNReal.ofReal (Real.exp linMax * boxVol lo hi)

/-- Target 16 (`cert.rs:1014–1175`): end-to-end `CrownOsVerifier` soundness:
pairwise interior-disjoint cells contained in `B` that pass `BspCovers`, per-cell mass
enclosures, exterior tail ceiling, and claimed endpoint containment strictly enclose the
true normalizing constant `Z = ∫⁻_{ℝ^d} exp(logTarget(x)) dx`. -/
def crownOsVerifierSound : Prop :=
  ∀ {d K : ℕ} (domLo domHi : Vec d)
    (cellLo cellHi : Fin K → Vec d)
    (massLo massHi : Fin K → ℝ) (tailHi claimedLo claimedHi : ℝ)
    (logTarget : Vec d → ℝ),
    (∀ k j, domLo j ≤ cellLo k j ∧ cellLo k j ≤ cellHi k j ∧ cellHi k j ≤ domHi j) →
    (∀ i j : Fin K, i ≠ j → ¬ boxesOverlapStrictly (cellLo i) (cellHi i) (cellLo j) (cellHi j)) →
    BspCovers (List.ofFn fun k : Fin K => (cellLo k, cellHi k)) domLo domHi →
    (∀ k : Fin K, 0 ≤ massLo k) →
    (∀ k : Fin K, 0 ≤ massHi k) →
    0 ≤ tailHi →
    (∀ k : Fin K,
      ENNReal.ofReal (massLo k) ≤
        ∫⁻ x in boxSet (cellLo k) (cellHi k), ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ∧
      ∫⁻ x in boxSet (cellLo k) (cellHi k), ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ≤
        ENNReal.ofReal (massHi k)) →
    (∫⁻ x in (boxSet domLo domHi)ᶜ, ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ≤
      ENNReal.ofReal tailHi) →
    claimedLo ≤ (∑ k : Fin K, massLo k) →
    (∑ k : Fin K, massHi k) + tailHi ≤ claimedHi →
    ENNReal.ofReal claimedLo ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ∧
    ∫⁻ x, ENNReal.ofReal (Real.exp (logTarget x)) ∂volume ≤ ENNReal.ofReal claimedHi

/-! ## Section 3: Stein-SOS Certified Expectation Verifier (`cert.rs:1197–1844`) -/

/-- Exact dyadic rational `(-1)^neg * mag * 2^exp` modelling `cert::Dyadic` (`cert.rs:1202–1441`). -/
structure DyadicRat where
  mantissa : ℤ
  exp : ℤ

/-- Real value `mantissa * 2^exp` of a `DyadicRat`. -/
def DyadicRat.toReal (q : DyadicRat) : ℝ :=
  (q.mantissa : ℝ) * (2 : ℝ) ^ q.exp

/-- Exact dyadic addition (`Dyadic::add_exact`, `cert.rs:1395–1433`). -/
def DyadicRat.add (a b : DyadicRat) : DyadicRat :=
  let m := min a.exp b.exp
  ⟨a.mantissa * 2 ^ (a.exp - m).toNat + b.mantissa * 2 ^ (b.exp - m).toNat, m⟩

/-- Exact dyadic negation / subtraction (`Dyadic::sub_exact`, `cert.rs:1435–1441`). -/
def DyadicRat.sub (a b : DyadicRat) : DyadicRat :=
  a.add ⟨-b.mantissa, b.exp⟩

/-- Exact dyadic multiplication (`Dyadic::mul_exact`, `cert.rs:1366–1393`). -/
def DyadicRat.mul (a b : DyadicRat) : DyadicRat :=
  ⟨a.mantissa * b.mantissa, a.exp + b.exp⟩

/-- Gram-factor SOS polynomial `s(x) = ∑_{i, j < m} (∑_{k < m} L_{ik} L_{jk}) x^{i + j}`
matching `reconstruct_sos_poly_exact` (`cert.rs:1605–1644`). -/
def gramSosPoly {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) : ℝ[X] :=
  ∑ i : Fin m, ∑ j : Fin m,
    Polynomial.C (∑ k : Fin m, L i k * L j k) * Polynomial.X ^ (i.1 + j.1)

/-- Polynomial Stein operator `(A g)(x) = p_1 * g'(x) + p_0(x) * g(x)` for constant `p_1`
and polynomial `p_0` (`cert.rs:749–752, 1685–1720`). -/
def steinOp (p1 : ℝ) (p0 g : ℝ[X]) : ℝ[X] :=
  Polynomial.C p1 * Polynomial.derivative g + p0 * g

/-- Antiderivative polynomial `P_0(x) = ∫_0^x p_0(t) dt` (`P_0'(x) = p_0(x)`, `P_0(0) = 0`),
giving the polynomial potential `V(x) = p_1⁻¹ * P_0(x)`. -/
def polyAntideriv (p0 : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ p0.support, Polynomial.C (p0.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

/-- Normalizable Stein operator condition enforced by `validate_normalizable_stein_operator`
(`cert.rs:1690–1720`): `p_1 > 0`, `p_0` has odd `natDegree ≥ 1`, and `p_0.leadingCoeff < 0`. -/
def ValidSteinOp (p1 : ℝ) (p0 : ℝ[X]) : Prop :=
  0 < p1 ∧ Odd p0.natDegree ∧ p0.leadingCoeff < 0

/-- Unnormalized polynomial-potential density `p(x) = exp(p_1⁻¹ * P_0(x))` on `ℝ`. -/
def steinDensity (p1 : ℝ) (p0 : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp (p1⁻¹ * (polyAntideriv p0).eval x)

/-- Target 17 (`cert.rs:1605–1644`): `gramSosPoly L` is everywhere nonnegative on `ℝ`
(`eval x (gramSosPoly L) = ∑_k (∑_i L_{ik} x^i)^2 ≥ 0`). -/
def sosGramNonneg : Prop :=
  ∀ {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (x : ℝ),
    (gramSosPoly L).eval x = ∑ k : Fin m, (∑ i : Fin m, L i k * x ^ i.1) ^ 2 ∧
    0 ≤ (gramSosPoly L).eval x

/-- Target 18 (`cert.rs:1690–1720`): any `ValidSteinOp p1 p0` defines a strictly positive
integrable density `p(x) = steinDensity p1 p0 x` (`0 < ∫ p < ∞`) with finite polynomial
moments (`Integrable (fun x => g.eval x * p x)`) and vanishing boundary products
`Tendsto (fun x => g.eval x * p x) atTop (nhds 0)` and `atBot (nhds 0)` for every `g : ℝ[X]`. -/
def steinPotentialNormalizable : Prop :=
  ∀ (p1 : ℝ) (p0 : ℝ[X]), ValidSteinOp p1 p0 →
    (0 < ∫ x : ℝ, steinDensity p1 p0 x) ∧
    (∀ g : ℝ[X], Integrable (fun x : ℝ => g.eval x * steinDensity p1 p0 x) volume) ∧
    (∀ g : ℝ[X], Filter.Tendsto (fun x : ℝ => g.eval x * steinDensity p1 p0 x) Filter.atTop (nhds 0)) ∧
    (∀ g : ℝ[X], Filter.Tendsto (fun x : ℝ => g.eval x * steinDensity p1 p0 x) Filter.atBot (nhds 0))

/-- Target 19 (`cert.rs:1685–1690`): exact polynomial Stein identity: under `ValidSteinOp p1 p0`,
`∫ (A g)(x) * p(x) dx = 0` for EVERY polynomial `g : ℝ[X]`. -/
def steinIdentityZero : Prop :=
  ∀ (p1 : ℝ) (p0 : ℝ[X]), ValidSteinOp p1 p0 →
    ∀ g : ℝ[X], ∫ x : ℝ, (steinOp p1 p0 g).eval x * steinDensity p1 p0 x = 0

/-- Target 20 (`cert.rs:1785–1800`): lower-bound Stein-SOS soundness for any probability
measure `μ` satisfying the Stein identity `∫ (A g) dμ = 0` and certified moment bounds
`∫ |x|^k dμ ≤ M_k` (`k ≥ 1`). -/
def steinSosLowerSound : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p1 : ℝ) (p0 h gLo : ℝ[X]) {m : ℕ} (Llo : Matrix (Fin m) (Fin m) ℝ)
    (R M : ℕ → ℝ),
    let diff := h - steinOp p1 p0 gLo - gramSosPoly Llo
    (∀ q : ℝ[X], Integrable (fun x => q.eval x) μ) →
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) μ) →
    (∫ x, (steinOp p1 p0 gLo).eval x ∂μ = 0) →
    (∀ k ∈ diff.support.erase 0, |diff.coeff k| ≤ R k ∧ 0 ≤ M k ∧ (∫ x, |x| ^ k ∂μ) ≤ M k) →
    diff.coeff 0 - ∑ k ∈ diff.support.erase 0, R k * M k ≤ ∫ x, h.eval x ∂μ

/-- Target 21 (`cert.rs:1802–1817`): upper-bound Stein-SOS soundness for any probability
measure `μ` satisfying the Stein identity `∫ (A g) dμ = 0` and certified moment bounds
`∫ |x|^k dμ ≤ M_k` (`k ≥ 1`). -/
def steinSosUpperSound : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p1 : ℝ) (p0 h gHi : ℝ[X]) {m : ℕ} (Lhi : Matrix (Fin m) (Fin m) ℝ)
    (R M : ℕ → ℝ),
    let diff := h + steinOp p1 p0 gHi + gramSosPoly Lhi
    (∀ q : ℝ[X], Integrable (fun x => q.eval x) μ) →
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) μ) →
    (∫ x, (steinOp p1 p0 gHi).eval x ∂μ = 0) →
    (∀ k ∈ diff.support.erase 0, |diff.coeff k| ≤ R k ∧ 0 ≤ M k ∧ (∫ x, |x| ^ k ∂μ) ≤ M k) →
    ∫ x, h.eval x ∂μ ≤ diff.coeff 0 + ∑ k ∈ diff.support.erase 0, R k * M k

/-- Target 22 (`cert.rs:1741–1843`): end-to-end `SteinSosVerifier` soundness for the
normalized polynomial-potential probability density `p(x) / Z` (`ValidSteinOp p1 p0`). -/
def steinSosVerifierEndToEnd : Prop :=
  ∀ (p1 : ℝ) (p0 h gLo gHi : ℝ[X])
    {mLo mHi : ℕ} (Llo : Matrix (Fin mLo) (Fin mLo) ℝ) (Lhi : Matrix (Fin mHi) (Fin mHi) ℝ)
    (RLo RHi M : ℕ → ℝ) (claimedLo claimedHi : ℝ),
    ValidSteinOp p1 p0 →
    let Z := ∫ x : ℝ, steinDensity p1 p0 x
    let diffLo := h - steinOp p1 p0 gLo - gramSosPoly Llo
    let diffHi := h + steinOp p1 p0 gHi + gramSosPoly Lhi
    (∀ k ∈ diffLo.support.erase 0,
      |diffLo.coeff k| ≤ RLo k ∧ 0 ≤ M k ∧
      (∫ x : ℝ, |x| ^ k * steinDensity p1 p0 x) / Z ≤ M k) →
    (∀ k ∈ diffHi.support.erase 0,
      |diffHi.coeff k| ≤ RHi k ∧ 0 ≤ M k ∧
      (∫ x : ℝ, |x| ^ k * steinDensity p1 p0 x) / Z ≤ M k) →
    claimedLo ≤ diffLo.coeff 0 - ∑ k ∈ diffLo.support.erase 0, RLo k * M k →
    diffHi.coeff 0 + ∑ k ∈ diffHi.support.erase 0, RHi k * M k ≤ claimedHi →
    claimedLo ≤ (∫ x : ℝ, h.eval x * steinDensity p1 p0 x) / Z ∧
    (∫ x : ℝ, h.eval x * steinDensity p1 p0 x) / Z ≤ claimedHi

/-- Target 23 (`cert.rs:1202–1441`): exact homomorphism of `DyadicRat` addition, subtraction,
and multiplication into `ℝ` (zero rounding error in exact dyadic polynomial arithmetic). -/
def dyadicExactRepr : Prop :=
  ∀ (a b : DyadicRat),
    (a.add b).toReal = a.toReal + b.toReal ∧
    (a.sub b).toReal = a.toReal - b.toReal ∧
    (a.mul b).toReal = a.toReal * b.toReal

end Cascade
