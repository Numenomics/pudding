import Cascade.Specs.Milestone2Spec

/-!
# Numenomics Cascade v5.4 — Milestone 3 frozen formal specification

Covers the two remaining flagship MCMC engines of `crates/numenomics-algo`:

1. **MAMS Spherical Geometry & Partial Geodesic Refresh** (`mams.rs:258–691`)
   - Exact spherical isokinetic kick `B_ε(u)` on `S^{d-1}` (`d ≥ 2`), norm preservation,
     exact equivalence of the small-`δ` (`δ ≤ 1`) and overflow-free hyperbolic-rapidity
     (`δ > 1`) branches, velocity-flip reversibility, exact spherical surface Jacobian
     `(cosh δ + ⟨e, u⟩ sinh δ)^{-(d-1)}`, `O(d)`-invariance of `Unif(S^{d-1})`, and
     exact `Unif(S^{d-1})`-invariance of `partial_spherical_refresh_signed`.
2. **MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance** (`mams.rs:719–1530`)
   - Palindromic `m`-step MN2 isokinetic trajectory norm preservation, time-reversibility
     with reciprocal Jacobian, exact pushforward Jacobian on `ℝ^d × S^{d-1}`, exact
     skew-detailed balance of the MAMS Metropolis–Hastings kernel (keep `u` on accept,
     flip `u ↦ -u` on reject), full `mams_transition` invariance under jittered step counts
     and partial refresh, and whitened pullback invariance under `θ = S x`.
3. **Low-Rank + Block SPD Metric, Omelyan MN2, & WALNUTS Micro-Stepping** (`nuts.rs:767–2077, 4276–4815`)
   - `LowRankDiagMetric` symmetry, positive definiteness, `kinetic_energy`, exact
     `log_det_inv_mass`, and square-root whitening factorization `S Sᵀ = M⁻¹`.
   - `omelyan_mn2_step_in_place` time-reversibility and Lebesgue volume preservation.
   - `walnuts_leapfrog_step` exact backward-coarser-level involution at the identical
     dyadic halving level `k`, volume preservation on the accepted set, and canonical
     Boltzmann invariance.
4. **Multinomial NUTS Orbit Invariance** (`nuts.rs:3670–3933, 4820–5175`)
   - Orbit-reversal invariance of `no_u_turn_rho`, `check_merged_no_u_turn` (with and
     without cross-boundary checks), and the edge/diameter divergence guards.
   - Exact Boltzmann multinomial law of `build_tree`.
   - Exact Boltzmann invariance of biased progressive dyadic doubling (Betancourt 2017 /
     Durmus et al. 2023) for arbitrary max tree depth `D : ℕ`.
   - Full continuous phase-space invariance of `nuts_transition` and target marginal `π`.

This file holds **only** data structures, definitions, and target statements as `def … : Prop`.
It is frozen and committed before any proof module is written.
`Cascade/Spec.lean` and `Cascade/Milestone2Spec.lean` are untouched.
All statements hold for arbitrary finite dimension `d` (`d ≥ 2` for `S^{d-1}` in MAMS).
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade

/-! ## Shared vector helpers -/

/-- Euclidean inner product `⟨x, y⟩ = ∑_i x_i y_i` on `Vec d`. -/
def vecDot {d : ℕ} (x y : Vec d) : ℝ := ∑ i : Fin d, x i * y i

/-- Radial projection onto the Euclidean unit sphere (`0 ↦ 0`), matching `draw_unit_sphere`
(`mams.rs:235–256`). -/
def radProj {d : ℕ} (v : Vec d) : Vec d :=
  fun i => (euclNorm v)⁻¹ * v i

/-- Uniform probability measure `Unif(S^{d-1})` on the Euclidean unit sphere in `Vec d`,
defined as the pushforward of `stdGaussMeasure d` (`N(0, I_d)`) under radial projection
`v ↦ v / ‖v‖₂`. -/
def sphereUnif (d : ℕ) : Measure (Vec d) :=
  (stdGaussMeasure d).map radProj

/-- The Euclidean unit sphere `{u : Vec d | sqn u = 1}`. -/
def unitSphereSet (d : ℕ) : Set (Vec d) :=
  {u : Vec d | sqn u = 1}

/-! ## Section 1: MAMS Spherical Geometry & Partial Geodesic Refresh (`mams.rs:258–691`) -/

/-- MAMS kick rapidity parameter `δ = ε ‖f‖₂ / (d - 1)` (`mams.rs:459`). -/
def mamsKickDelta {d : ℕ} (f : Vec d) (ε : ℝ) : ℝ :=
  ε * euclNorm f / ((d : ℝ) - 1)

/-- MAMS kick unit force direction `e = f / ‖f‖₂`. -/
def mamsUnitForce {d : ℕ} (f : Vec d) : Vec d :=
  radProj f

/-- MAMS kick denominator `D(f, ε, u) = cosh δ + ⟨e, u⟩ sinh δ` (`mams.rs:534`).
For `f = 0`, `δ = 0` so `D = 1`. -/
def mamsKickDenom {d : ℕ} (f : Vec d) (ε : ℝ) (u : Vec d) : ℝ :=
  let δ := mamsKickDelta f ε
  let e := mamsUnitForce f
  Real.cosh δ + vecDot e u * Real.sinh δ

/-- Exact spherical isokinetic kick `B_ε(u)` matching the small-`δ` branch of
`isokinetic_kick_from_stats` (`mams.rs:531–565`):
`u' = (u + (sinh δ + ⟨e, u⟩ (cosh δ - 1)) e) / (cosh δ + ⟨e, u⟩ sinh δ)`.
When `f = 0`, `δ = 0` and `B_ε(u) = u`. -/
def mamsKick {d : ℕ} (f : Vec d) (ε : ℝ) (u : Vec d) : Vec d :=
  let δ := mamsKickDelta f ε
  let e := mamsUnitForce f
  let c := vecDot e u
  let denom := Real.cosh δ + c * Real.sinh δ
  let coeff := Real.sinh δ + c * (Real.cosh δ - 1)
  fun i => (u i + coeff * e i) / denom

/-- Exact step log-Jacobian `-(d - 1) log(cosh δ + ⟨e, u⟩ sinh δ)` (`mams.rs:690`). -/
def mamsKickLogJac {d : ℕ} (f : Vec d) (ε : ℝ) (u : Vec d) : ℝ :=
  -((d : ℝ) - 1) * Real.log (mamsKickDenom f ε u)

/-- Overflow-free hyperbolic-rapidity branch of `isokinetic_kick_from_stats` (`mams.rs:567–690`,
used for `δ > 1.0`): computes `a = ‖u + e‖² / 4`, `b = ‖u - e‖² / 4`,
`η_0 = ½ log(a / b)`, `η' = η_0 + δ`, `c' = tanh η'`, `s' = 1 / cosh η'`,
`u' = (s' / ‖u - ⟨e, u⟩ e‖) (u - ⟨e, u⟩ e) + c' e`, and
`log_d = logAddExp (log a + δ) (log b - δ)`. -/
def mamsKickRapidity {d : ℕ} (f : Vec d) (ε : ℝ) (u : Vec d) : Vec d × ℝ :=
  let δ := mamsKickDelta f ε
  let e := mamsUnitForce f
  let c := vecDot e u
  let aHalf := (1 / 4 : ℝ) * sqn (fun i => u i + e i)
  let bHalf := (1 / 4 : ℝ) * sqn (fun i => u i - e i)
  let η0 := (1 / 2 : ℝ) * Real.log (aHalf / bHalf)
  let η' := η0 + δ
  let c' := Real.tanh η'
  let s' := (Real.cosh η')⁻¹
  let uPerp : Vec d := fun i => u i - c * e i
  let scalePerp := s' / euclNorm uPerp
  let u' : Vec d := fun i => scalePerp * uPerp i + c' * e i
  let logD := logAddExp (Real.log aHalf + δ) (Real.log bHalf - δ)
  (u', -((d : ℝ) - 1) * logD)

/-- Partial spherical geodesic refresh map (`partial_spherical_refresh_signed`, `mams.rs:266–375`):
given `u ∈ S^{d-1}`, Gaussian draw `ξ ∈ ℝ^d`, and `(c, s)` with `c² + s² = 1`,
returns `c • u + s • (ξ_⊥ / ‖ξ_⊥‖₂)` where `ξ_⊥ = ξ - ⟨ξ, u⟩ u`
(returning `c • u` on the measure-zero event `ξ_⊥ = 0`). -/
def mamsPartialRefresh {d : ℕ} (c s : ℝ) (u ξ : Vec d) : Vec d :=
  let proj := vecDot ξ u
  let ξPerp : Vec d := fun i => ξ i - proj * u i
  let nrm := euclNorm ξPerp
  if nrm = 0 then fun i => c * u i
  else fun i => c * u i + (s / nrm) * ξPerp i

/-- Target 1 (`mams.rs:531–565`): exact spherical kick preserves `S^{d-1}` (`‖u'‖² = 1`). -/
def mamsKickNormOne : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f u : Vec d) (ε : ℝ),
    sqn u = 1 → sqn (mamsKick f ε u) = 1

/-- Target 2 (`mams.rs:527–690`): the small-`δ` formula and the overflow-free rapidity
formula compute the exact same updated velocity `u'` and the exact same step log-Jacobian
whenever `f ≠ 0`, `‖u‖ = 1`, and `|⟨e, u⟩| < 1` (i.e. `u ≠ ±e`). -/
def mamsKickBranchEquiv : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f u : Vec d) (ε : ℝ),
    sqn f ≠ 0 → sqn u = 1 → |vecDot (mamsUnitForce f) u| < 1 →
    mamsKickRapidity f ε u = (mamsKick f ε u, mamsKickLogJac f ε u)

/-- Target 3 (`mams.rs:531–690`): `(- ·) ∘ mamsKick f ε` is an involution on `S^{d-1}`
(equivalently `mamsKick f ε (- mamsKick f ε u) = -u`), `mamsKick f (-ε)` is the inverse
of `mamsKick f ε`, and the Jacobian denominators multiply to `1`. -/
def mamsKickReversible : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f u : Vec d) (ε : ℝ),
    sqn u = 1 →
    mamsKick f ε (-mamsKick f ε u) = -u ∧
    mamsKick f (-ε) (mamsKick f ε u) = u ∧
    mamsKickDenom f ε u * mamsKickDenom f ε (-mamsKick f ε u) = 1

/-- Target 4 (`mams.rs:690`): exact spherical surface change-of-variables for `mamsKick`:
pushing `Unif(S^{d-1})` through `B_ε` incurs exact surface Jacobian
`(cosh δ + ⟨e, u⟩ sinh δ)^{-(d-1)} = exp(mamsKickLogJac f ε u)`. -/
def mamsKickSphericalJacobian : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Vec d) (ε : ℝ) (g : Vec d → ℝ≥0∞),
    Measurable g →
    ∫⁻ u, g (mamsKick f ε u) * ENNReal.ofReal (Real.exp (mamsKickLogJac f ε u)) ∂(sphereUnif d) =
      ∫⁻ u, g u ∂(sphereUnif d)

/-- Target 5 (`mams.rs:235–290`): `sphereUnif d` is invariant under every orthogonal
matrix `Q ∈ O(d)` (`Qᵀ Q = 1`), and in particular under velocity reflection `u ↦ -u`. -/
def mamsOrthogonalInvariant : Prop :=
  ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ),
    Qᵀ * Q = 1 →
    MeasurePreserving (fun u : Vec d => Q *ᵥ u) (sphereUnif d) (sphereUnif d)

/-- Target 6 (`mams.rs:266–375`): `partial_spherical_refresh_signed` maps unit vectors
and non-collinear `ξ` back onto `S^{d-1}`. -/
def mamsRefreshNormOne : Prop :=
  ∀ {d : ℕ} (c s : ℝ) (u ξ : Vec d),
    c ^ 2 + s ^ 2 = 1 → sqn u = 1 →
    euclNorm (fun i => ξ i - vecDot ξ u * u i) ≠ 0 →
    sqn (mamsPartialRefresh c s u ξ) = 1

/-- Target 7 (`mams.rs:266–375`): `partial_spherical_refresh_signed` leaves `Unif(S^{d-1})`
strictly invariant for all `d ≥ 2` and all `(c, s)` with `c² + s² = 1`. -/
def mamsPartialRefreshInvariant : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (c s : ℝ),
    c ^ 2 + s ^ 2 = 1 →
    ∀ g : Vec d → ℝ≥0∞, Measurable g →
      ∫⁻ u, (∫⁻ ξ, g (mamsPartialRefresh c s u ξ) ∂(stdGaussMeasure d)) ∂(sphereUnif d) =
        ∫⁻ u, g u ∂(sphereUnif d)

/-! ## Section 2: MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance (`mams.rs:719–1530`) -/

/-- Velocity reflection involution `R(x, u) = (x, -u)` on `ℝ^d × S^{d-1}`. -/
def velFlip {d : ℕ} (xu : Vec d × Vec d) : Vec d × Vec d :=
  (xu.1, -xu.2)

/-- Isokinetic drift `(x, u) ↦ (x + h • u, u)`. -/
def mamsDrift {d : ℕ} (h : ℝ) (xu : Vec d × Vec d) : Vec d × Vec d :=
  (fun i => xu.1 i + h * xu.2 i, xu.2)

/-- Single isokinetic kick step on phase space, returning the updated state and step
log-Jacobian (`eval_and_kick_prepared`, `mams.rs:719–758`). -/
def mamsKickPhase {d : ℕ} (F : Vec d → Vec d) (ε : ℝ) (xu : Vec d × Vec d) :
    (Vec d × Vec d) × ℝ :=
  ((xu.1, mamsKick (F xu.1) ε xu.2), mamsKickLogJac (F xu.1) ε xu.2)

/-- One palindromic Omelyan MN2 isokinetic macro-step
`D(λ · 2ε) ; K(ε) ; D((1 - 2λ) · 2ε) ; K(ε) ; D(λ · 2ε)`
(`integrate_isokinetic_trajectory`, `mams.rs:794–862`), returning `(xu', stepLogJac)`. -/
def mamsMn2MacroStep {d : ℕ} (F : Vec d → Vec d) (lam ε : ℝ) (xu : Vec d × Vec d) :
    (Vec d × Vec d) × ℝ :=
  let epsMacro := 2 * ε
  let dEdge := lam * epsMacro
  let dMid := (1 - 2 * lam) * epsMacro
  let s1 := mamsDrift dEdge xu
  let (s2, lj1) := mamsKickPhase F ε s1
  let s3 := mamsDrift dMid s2
  let (s4, lj2) := mamsKickPhase F ε s3
  let s5 := mamsDrift dEdge s4
  (s5, lj1 + lj2)

/-- `m`-step palindromic Omelyan MN2 isokinetic trajectory (`mams.rs:794–862`), returning
`(Φ_m(x, u), logJac_m(x, u))`. -/
def mamsMn2Traj {d : ℕ} (F : Vec d → Vec d) (lam ε : ℝ) :
    ℕ → Vec d × Vec d → (Vec d × Vec d) × ℝ
  | 0, xu => (xu, 0)
  | m + 1, xu =>
      let (xu1, lj1) := mamsMn2MacroStep F lam ε xu
      let (xu2, lj2) := mamsMn2Traj F lam ε m xu1
      (xu2, lj1 + lj2)

/-- MAMS Metropolis–Hastings kernel expectation on `ℝ^d × S^{d-1}` (`mams_transition`,
`mams.rs:1375–1420`): accept `(x', u') = Φ(x, u)` with probability
`min(1, ρ(x') · exp(logJac(x, u)) / ρ(x))`; on rejection, keep `x` and flip `u ↦ -u`. -/
def mamsMhExpect {d : ℕ} (ρ : Vec d → ℝ≥0∞)
    (Φ : Vec d × Vec d → Vec d × Vec d) (logJac : Vec d × Vec d → ℝ)
    (f : Vec d × Vec d → ℝ≥0∞) (xu : Vec d × Vec d) : ℝ≥0∞ :=
  let xu' := Φ xu
  let α := mhAlpha (ρ xu.1) (ρ xu'.1 * ENNReal.ofReal (Real.exp (logJac xu)))
  α * f xu' + (1 - α) * f (velFlip xu)

/-- Partial spherical refresh operator lifted to `ℝ^d × S^{d-1}` (leaving `x` fixed). -/
def mamsRefreshOp {d : ℕ} (c s : ℝ) (f : Vec d × Vec d → ℝ≥0∞) (xu : Vec d × Vec d) : ℝ≥0∞ :=
  ∫⁻ ξ, f (xu.1, mamsPartialRefresh c s xu.2 ξ) ∂(stdGaussMeasure d)

/-- Full single-transition MAMS expectation operator with state-independent step-count
jitter distribution `w : Fin M → ℝ≥0∞` (`∑ w = 1`, `jitter_even_steps`, `mams.rs:1150–1530`),
followed by `partial_spherical_refresh_signed`. -/
def mamsTransitionExpect {d M : ℕ} (ρ : Vec d → ℝ≥0∞) (F : Vec d → Vec d)
    (lam ε c s : ℝ) (steps : Fin M → ℕ) (w : Fin M → ℝ≥0∞)
    (f : Vec d × Vec d → ℝ≥0∞) (xu : Vec d × Vec d) : ℝ≥0∞ :=
  ∑ j : Fin M, w j *
    mamsMhExpect ρ
      (fun z => (mamsMn2Traj F lam ε (steps j) z).1)
      (fun z => (mamsMn2Traj F lam ε (steps j) z).2)
      (mamsRefreshOp c s f) xu

/-- Target 8 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory preserves `S^{d-1}`. -/
def mamsMn2NormOne : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (F : Vec d → Vec d) (lam ε : ℝ) (m : ℕ) (xu : Vec d × Vec d),
    sqn xu.2 = 1 → sqn (mamsMn2Traj F lam ε m xu).1.2 = 1

/-- Target 9 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory is
strictly time-reversible under `velFlip` and has exact opposite log-Jacobian on the
reversed path. -/
def mamsMn2Reversible : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (F : Vec d → Vec d) (lam ε : ℝ) (m : ℕ) (xu : Vec d × Vec d),
    sqn xu.2 = 1 →
    let res := mamsMn2Traj F lam ε m xu
    let rev := mamsMn2Traj F lam ε m (velFlip res.1)
    velFlip rev.1 = xu ∧ rev.2 = -res.2

/-- Target 10 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory pushes
`volume.prod (sphereUnif d)` forward with exact Jacobian density `exp(logJac_m(x, u))`. -/
def mamsMn2PushforwardJacobian : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (F : Vec d → Vec d) (_hF : Measurable F)
    (lam ε : ℝ) (m : ℕ) (g : Vec d × Vec d → ℝ≥0∞),
    Measurable g →
    ∫⁻ xu, g (mamsMn2Traj F lam ε m xu).1 *
      ENNReal.ofReal (Real.exp (mamsMn2Traj F lam ε m xu).2)
      ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, g xu ∂((volume : Measure (Vec d)).prod (sphereUnif d))

/-- Target 11 (`mams.rs:1375–1420`): the MAMS MH kernel (keep `u` on accept, flip `u ↦ -u`
on reject) satisfies exact skew-detailed balance and leaves
`(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant. -/
def mamsMhSkewDetailedBalance : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (ρ : Vec d → ℝ≥0∞) (_hρ : Measurable ρ) (_hρTop : ∀ x, ρ x ≠ ⊤)
    (F : Vec d → Vec d) (_hF : Measurable F) (lam ε : ℝ) (m : ℕ),
    let μ := (volume.withDensity ρ).prod (sphereUnif d)
    IsInvariantOp μ (mamsMhExpect ρ
      (fun z => (mamsMn2Traj F lam ε m z).1)
      (fun z => (mamsMn2Traj F lam ε m z).2))

/-- Target 12 (`mams.rs:1150–1530`): full `mams_transition` (state-independent step-count
jittering + MN2 MH kernel + `partial_spherical_refresh_signed`) leaves
`(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant. -/
def mamsTransitionInvariant : Prop :=
  ∀ {d M : ℕ} (_hd : 2 ≤ d) (ρ : Vec d → ℝ≥0∞) (_hρ : Measurable ρ) (_hρTop : ∀ x, ρ x ≠ ⊤)
    (F : Vec d → Vec d) (_hF : Measurable F) (lam ε c s : ℝ) (_hcs : c ^ 2 + s ^ 2 = 1)
    (steps : Fin M → ℕ) (w : Fin M → ℝ≥0∞) (_hw : ∑ j : Fin M, w j = 1),
    let μ := (volume.withDensity ρ).prod (sphereUnif d)
    IsInvariantOp μ (mamsTransitionExpect ρ F lam ε c s steps w)

/-- Target 13 (`mams.rs:740–785`): linear whitening change of variables `θ = S x`:
if an operator `T_x` leaves the pulled-back measure `volume.withDensity (fun x => ρ (S *ᵥ x))`
invariant for an invertible matrix `S`, then pushing forward along `θ = S *ᵥ x` leaves
`volume.withDensity ρ` invariant. -/
def mamsWhiteningChangeOfVars : Prop :=
  ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.det ≠ 0)
    (ρ : Vec d → ℝ≥0∞) (_hρ : Measurable ρ)
    (Tx : (Vec d → ℝ≥0∞) → (Vec d → ℝ≥0∞)),
    IsInvariantOp (volume.withDensity (fun x => ρ (S *ᵥ x))) Tx →
    IsInvariantOp (volume.withDensity ρ) (fun f θ => Tx (fun x => f (S *ᵥ x)) (S⁻¹ *ᵥ θ))

/-! ## Section 3: Low-Rank Metric, Omelyan MN2, & WALNUTS Micro-Stepping (`nuts.rs:767–2077, 4276–4815`) -/

/-- Mathematical model of `LowRankDiagMetric` (`nuts.rs:950–2077`):
`M⁻¹ = D^{1/2} L_blk (I + ∑_m (λ_m - 1) u_m u_mᵀ) L_blkᵀ D^{1/2}`
with strictly positive diagonal `D_ii > 0`, invertible block Cholesky factor `L_blk`,
orthonormal low-rank basis `{u_m}` (`k` vectors), and positive eigenvalues `λ_m > 0`. -/
structure LowRankMetric (d k : ℕ) where
  diag : Fin d → ℝ
  blockL : Matrix (Fin d) (Fin d) ℝ
  basis : Fin k → Vec d
  eig : Fin k → ℝ

namespace LowRankMetric

variable {d k : ℕ} (m : LowRankMetric d k)

/-- Validity invariants enforced by `LowRankDiagMetric::from_blocks_and_low_rank`
(`nuts.rs:1060–1140`): positive diagonal, invertible block factor, orthonormal basis,
positive eigenvalues. -/
def Valid : Prop :=
  (∀ i, 0 < m.diag i) ∧
  m.blockL.det ≠ 0 ∧
  (∀ a b : Fin k, vecDot (m.basis a) (m.basis b) = if a = b then 1 else 0) ∧
  (∀ a : Fin k, 0 < m.eig a)

/-- Diagonal square-root factor `D^{1/2}`. -/
def sqrtDiagMat : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (m.diag i))

/-- Low-rank eigenvalue adjustment factor `I + ∑_a (λ_a - 1) u_a u_aᵀ`. -/
def lowRankFactor : Matrix (Fin d) (Fin d) ℝ :=
  1 + ∑ a : Fin k, (m.eig a - 1) • Matrix.of (fun i j => m.basis a i * m.basis a j)

/-- Square-root low-rank factor `I + ∑_a (√λ_a - 1) u_a u_aᵀ`. -/
def sqrtLowRankFactor : Matrix (Fin d) (Fin d) ℝ :=
  1 + ∑ a : Fin k, (Real.sqrt (m.eig a) - 1) • Matrix.of (fun i j => m.basis a i * m.basis a j)

/-- Forward whitening factor `S = D^{1/2} L_blk (I + ∑_a (√λ_a - 1) u_a u_aᵀ)`
matching `LowRankDiagMetric::apply_whiten_forward` (`nuts.rs:1462–1498`). -/
def whitenMat : Matrix (Fin d) (Fin d) ℝ :=
  m.sqrtDiagMat * m.blockL * m.sqrtLowRankFactor

/-- Inverse mass matrix `M⁻¹ = D^{1/2} L_blk (I + ∑_a (λ_a - 1) u_a u_aᵀ) L_blkᵀ D^{1/2}`
matching `LowRankDiagMetric::apply_inv_mass` (`nuts.rs:1252–1360`). -/
def invMassMat : Matrix (Fin d) (Fin d) ℝ :=
  m.sqrtDiagMat * m.blockL * m.lowRankFactor * m.blockLᵀ * m.sqrtDiagMat

/-- Kinetic energy formula `K(p) = ½ (‖w‖² + ∑_a (λ_a - 1) ⟨u_a, w⟩²)` where
`w = L_blkᵀ D^{1/2} p`, matching `LowRankDiagMetric::kinetic_energy` (`nuts.rs:1984–2077`). -/
def kineticEnergy (p : Vec d) : ℝ :=
  let w := m.blockLᵀ *ᵥ (m.sqrtDiagMat *ᵥ p)
  (1 / 2 : ℝ) * (sqn w + ∑ a : Fin k, (m.eig a - 1) * (vecDot (m.basis a) w) ^ 2)

end LowRankMetric

/-- Matrix-metric momentum kick `(q, p) ↦ (q, p + h • g(q))`. -/
def matKick {d : ℕ} (g : Vec d → Vec d) (h : ℝ) (qp : Vec d × Vec d) : Vec d × Vec d :=
  (qp.1, fun i => qp.2 i + h * g qp.1 i)

/-- Matrix-metric position drift `(q, p) ↦ (q + h • (M⁻¹ p), p)`. -/
def matDrift {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (qp : Vec d × Vec d) :
    Vec d × Vec d :=
  (fun i => qp.1 i + h * (MInv *ᵥ qp.2) i, qp.2)

/-- One 2-stage Blanes–Casas–Sanz-Serna / Omelyan MN2 symmetric symplectic step
(`omelyan_mn2_step_in_place`, `nuts.rs:4292–4445`):
`K(λh) ; D(h/2) ; K((1 - 2λ)h) ; D(h/2) ; K(λh)`. -/
def omelyanMn2Step {d : ℕ} (g : Vec d → Vec d) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (lam h : ℝ) (qp : Vec d × Vec d) : Vec d × Vec d :=
  matKick g (lam * h)
    (matDrift MInv (h / 2)
      (matKick g ((1 - 2 * lam) * h)
        (matDrift MInv (h / 2)
          (matKick g (lam * h) qp))))

/-- Level-`k` micro-stepped trajectory (`2^k` micro-steps of size `h / 2^k`) used inside
`walnuts_leapfrog_step` (`nuts.rs:4632–4815`). -/
def walnutsMicroTraj {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d) (h : ℝ) (k : ℕ) :
    Vec d × Vec d → Vec d × Vec d :=
  (step (h / (2 : ℝ) ^ k))^[2 ^ k]

/-- Forward level selection in `walnuts_leapfrog_step` (`nuts.rs:4660–4730`):
selects the smallest `k ≤ kMax` satisfying `|H(Φ_k(z)) - H(z)| ≤ tol`, or `kMax` if none
satisfies it earlier. -/
def walnutsSelectLevel {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) : ℕ :=
  open Classical in
  match (List.range kMax).find? (fun k => decide (|H (walnutsMicroTraj step h k z) - H z| ≤ tol)) with
  | some k => k
  | none => kMax

/-- Exact WALNUTS macro-step (`walnuts_leapfrog_step`, `nuts.rs:4632–4815`):
1. Select level `k = walnutsSelectLevel step H tol h kMax z` and compute `z' = Φ_k(z)`.
2. Backward coarser-level check: verify that from `momFlip z'`, for EVERY `j < k`,
   `|H(Φ_j(momFlip z')) - H(z')| > tol` (using the same forward step size `+h / 2^j`,
   which reverses the trajectory because `step` is time-reversible under `momFlip`).
3. Return `some (z', k)` if accepted, or `none` (`ReversibilityRejected`) otherwise. -/
def walnutsStep {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) :
    Option ((Vec d × Vec d) × ℕ) :=
  open Classical in
  let k := walnutsSelectLevel step H tol h kMax z
  let z' := walnutsMicroTraj step h k z
  if ∀ j : ℕ, j < k → tol < |H (walnutsMicroTraj step h j (momFlip z')) - H z'| then
    some (z', k)
  else
    none

/-- WALNUTS-proposal Metropolis–Hastings kernel expectation on phase space `ℝ^d × ℝ^d`:
if `walnutsStep z = some (z', k)`, accept `momFlip z'` with MH probability
`min(1, exp(H(z) - H(z')))` and otherwise stay at `z`; if `none`, stay at `z`. -/
def walnutsMhExpect {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ)
    (f : Vec d × Vec d → ℝ≥0∞) (z : Vec d × Vec d) : ℝ≥0∞ :=
  match walnutsStep step H tol h kMax z with
  | none => f z
  | some (z', _) =>
      let α := mhAlpha (ENNReal.ofReal (Real.exp (-H z))) (ENNReal.ofReal (Real.exp (-H z')))
      α * f (momFlip z') + (1 - α) * f z

/-- Target 14 (`nuts.rs:1252–1360, 1984–2077`): a valid `LowRankMetric` has symmetric,
strictly positive-definite `invMassMat` and `kineticEnergy p = ½ pᵀ M⁻¹ p`. -/
def lowRankMetricSpd : Prop :=
  ∀ {d k : ℕ} (m : LowRankMetric d k), m.Valid →
    m.invMassMatᵀ = m.invMassMat ∧
    (∀ p : Vec d, m.kineticEnergy p = (1 / 2 : ℝ) * vecDot p (m.invMassMat *ᵥ p)) ∧
    (∀ p : Vec d, p ≠ 0 → 0 < vecDot p (m.invMassMat *ᵥ p))

/-- Target 15 (`nuts.rs:1239–1244, 1462–1498`): exact square-root whitening factorization
`S Sᵀ = M⁻¹` and exact log-determinant
`log det(M⁻¹) = ∑_i log D_ii + 2 log |det L_blk| + ∑_a log λ_a`. -/
def lowRankMetricLogDet : Prop :=
  ∀ {d k : ℕ} (m : LowRankMetric d k), m.Valid →
    m.whitenMat * m.whitenMatᵀ = m.invMassMat ∧
    Real.log m.invMassMat.det =
      (∑ i : Fin d, Real.log (m.diag i)) +
      2 * Real.log |m.blockL.det| +
      (∑ a : Fin k, Real.log (m.eig a))

/-- Target 16 (`nuts.rs:4292–4445`): `omelyan_mn2_step_in_place` is strictly
time-reversible under `momFlip` (and `h ↦ -h` is its exact inverse). -/
def omelyanMn2Reversible : Prop :=
  ∀ {d : ℕ} (g : Vec d → Vec d) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (lam h : ℝ) (qp : Vec d × Vec d),
    momFlip (omelyanMn2Step g MInv lam h (momFlip (omelyanMn2Step g MInv lam h qp))) = qp ∧
    omelyanMn2Step g MInv lam (-h) (omelyanMn2Step g MInv lam h qp) = qp

/-- Target 17 (`nuts.rs:4292–4445`): `omelyan_mn2_step_in_place` preserves Lebesgue measure
on phase space `ℝ^d × ℝ^d` for any measurable gradient `g`, any matrix `MInv`, and any `lam, h`. -/
def omelyanMn2VolumePreserving : Prop :=
  ∀ {d : ℕ} (g : Vec d → Vec d) (_hg : Measurable g)
    (MInv : Matrix (Fin d) (Fin d) ℝ) (lam h : ℝ),
    MeasurePreserving (omelyanMn2Step g MInv lam h)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d))

/-- Target 18 (`nuts.rs:4632–4815`): exact WALNUTS macro-step involution:
for any time-reversible integrator `step` and momentum-even Hamiltonian `H(q, -p) = H(q, p)`,
whenever `walnutsStep` accepts `z` at level `k` producing `z'`, calling `walnutsStep` from
`momFlip z'` ALSO accepts at the EXACT SAME level `k` and returns `momFlip z`! -/
def walnutsForwardBackwardInvolution : Prop :=
  ∀ {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (_hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (H : Vec d × Vec d → ℝ) (_hHeven : ∀ z, H (momFlip z) = H z)
    (tol h : ℝ) (kMax : ℕ) (z z' : Vec d × Vec d) (k : ℕ),
    walnutsStep step H tol h kMax z = some (z', k) →
    walnutsStep step H tol h kMax (momFlip z') = some (momFlip z, k)

/-- Target 19 (`nuts.rs:4632–4815`): WALNUTS accepted-region volume preservation:
extending `momFlip ∘ walnutsStep` by `id` on rejected states yields a Lebesgue-measure-preserving
involution on `ℝ^d × ℝ^d`! -/
def walnutsVolumePreserving : Prop :=
  ∀ {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (_hMeas : ∀ r, Measurable (step r))
    (_hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (_hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (H : Vec d × Vec d → ℝ) (_hHMeas : Measurable H) (_hHeven : ∀ z, H (momFlip z) = H z)
    (tol h : ℝ) (kMax : ℕ),
    let Ψ : Vec d × Vec d → Vec d × Vec d := fun z =>
      match walnutsStep step H tol h kMax z with
      | some (z', _) => momFlip z'
      | none => z
    (∀ z, Ψ (Ψ z) = z) ∧ MeasurePreserving Ψ volume volume

/-- Target 20 (`nuts.rs:4632–4815`): WALNUTS-proposal Metropolis–Hastings leaves the
canonical Boltzmann measure `exp(-H(q, p)) dq dp` strictly invariant. -/
def walnutsMhInvariant : Prop :=
  ∀ {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (_hMeas : ∀ r, Measurable (step r))
    (_hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (_hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (H : Vec d × Vec d → ℝ) (_hHMeas : Measurable H) (_hHeven : ∀ z, H (momFlip z) = H z)
    (tol h : ℝ) (kMax : ℕ),
    IsInvariantOp (volume.withDensity fun z => ENNReal.ofReal (Real.exp (-H z)))
      (walnutsMhExpect step H tol h kMax)

/-! ## Section 4: Multinomial NUTS Orbit Invariance (`nuts.rs:3670–3933, 4820–5175`) -/

/-- Generalized momentum-sum U-turn criterion (`no_u_turn_rho`, `nuts.rs:3678–3893`):
`⟨ρ, M⁻¹ p_-⟩ ≥ 0 ∧ ⟨ρ, M⁻¹ p_+⟩ ≥ 0`. -/
def noUTurnRho {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (rho pMinus pPlus : Vec d) : Prop :=
  0 ≤ vecDot rho (MInv *ᵥ pMinus) ∧ 0 ≤ vecDot rho (MInv *ᵥ pPlus)

/-- Full merged + optional cross-boundary generalized U-turn check
(`check_merged_no_u_turn`, `nuts.rs:3899–3932`). -/
def mergedNoUTurn {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (checkCross : Bool)
    (lMinus lPlus lSum rMinus rPlus rSum : Vec d) : Prop :=
  noUTurnRho MInv (lSum + rSum) lMinus rPlus ∧
  (checkCross = true →
    noUTurnRho MInv (lSum + rMinus) lMinus rMinus ∧
    noUTurnRho MInv (lPlus + rSum) lPlus rPlus)

/-- Subtree summary needed for orbit-reversal symmetry of `mergedNoUTurn`. -/
structure SubTreeMom (d : ℕ) where
  pMinus : Vec d
  pPlus : Vec d
  pSum : Vec d

/-- Reversing an orbit maps a subtree `(p_-, p_+, ρ)` to `(-p_+, -p_-, -ρ)`. -/
def SubTreeMom.reverse {d : ℕ} (t : SubTreeMom d) : SubTreeMom d :=
  ⟨-t.pPlus, -t.pMinus, -t.pSum⟩

/-- Orbit energy-diameter & edge-difference divergence guard on a finite orbit
`H : Fin n → ℝ` (`nuts.rs:4844–4847, 4963–4967, 5088–5096`). -/
def orbitEnergyGuard {n : ℕ} (H : Fin n → ℝ) (maxDeltaH : ℝ) : Prop :=
  (∀ i j : Fin n, H i - H j ≤ maxDeltaH) ∧
  (∀ (i : ℕ) (hi : i + 1 < n), |H ⟨i + 1, hi⟩ - H ⟨i, Nat.lt_of_succ_lt hi⟩| ≤ maxDeltaH)

/-- Recursive dyadic multinomial tree distribution (`build_tree`, `nuts.rs:4821–4960`):
at depth `0`, deterministic point mass at the unique leaf; at depth `d + 1`, merges the
left and right `2^d`-leaf subtrees with selection probability `W_R / (W_L + W_R)`.
Returns the probability `P(X = i)` for each leaf `i : Fin (2 ^ d)`. -/
def buildTreeProb : ∀ (d : ℕ), (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ
  | 0, _, _ => 1
  | d + 1, w, idx =>
      let wL : Fin (2 ^ d) → ℝ := fun j => w ⟨j.1, by omega⟩
      let wR : Fin (2 ^ d) → ℝ := fun j => w ⟨2 ^ d + j.1, by omega⟩
      let sumL := ∑ j : Fin (2 ^ d), wL j
      let sumR := ∑ j : Fin (2 ^ d), wR j
      if h : idx.1 < 2 ^ d then
        (sumL / (sumL + sumR)) * buildTreeProb d wL ⟨idx.1, h⟩
      else
        (sumR / (sumL + sumR)) * buildTreeProb d wR ⟨idx.1 - 2 ^ d, by omega⟩

/-- Recursive biased progressive dyadic doubling kernel `K_D(i, j)` (`nuts_transition`,
`nuts.rs:5064–5167`) on a dyadic orbit of length `2^D` with positive weights `w`,
orbit-intrinsic subtree validity `valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop`,
and symmetric merge-bridge acceptance `bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop`
(capturing connecting-edge divergence, WALNUTS reversibility, and merged diameter `≤ max_delta_h`).

Returns the exact transition probability `K_D(i, j)` from starting index `i` to output
index `j` in `Fin (2 ^ D)`! -/
def nutsDoublingKernel {α : Type*}
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop) :
    ∀ (D : ℕ), (Fin (2 ^ D) → α) → (Fin (2 ^ D) → ℝ) → Fin (2 ^ D) → Fin (2 ^ D) → ℝ
  | 0, _, _, _, _ => 1
  | D + 1, orb, w, i, j =>
      open Classical in
      let orbL : Fin (2 ^ D) → α := fun k => orb ⟨k.1, by omega⟩
      let orbR : Fin (2 ^ D) → α := fun k => orb ⟨2 ^ D + k.1, by omega⟩
      let wL : Fin (2 ^ D) → ℝ := fun k => w ⟨k.1, by omega⟩
      let wR : Fin (2 ^ D) → ℝ := fun k => w ⟨2 ^ D + k.1, by omega⟩
      let sumL := ∑ k : Fin (2 ^ D), wL k
      let sumR := ∑ k : Fin (2 ^ D), wR k
      let canCross := valid D orbL ∧ valid D orbR ∧ bridgeOk D orbL orbR
      if hi : i.1 < 2 ^ D then
        if hj : j.1 < 2 ^ D then
          let kL := nutsDoublingKernel valid bridgeOk D orbL wL ⟨i.1, hi⟩ ⟨j.1, hj⟩
          if canCross then (1 - min 1 (sumR / sumL)) * kL else kL
        else
          if canCross then min 1 (sumR / sumL) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR) else 0
      else
        if hj : j.1 < 2 ^ D then
          if canCross then min 1 (sumL / sumR) * (wL ⟨j.1, hj⟩ / sumL) else 0
        else
          let kR := nutsDoublingKernel valid bridgeOk D orbR wR
            ⟨i.1 - 2 ^ D, by omega⟩ ⟨j.1 - 2 ^ D, by omega⟩
          if canCross then (1 - min 1 (sumL / sumR)) * kR else kR

/-- `k`-fold iterate of an invertible phase-space map `(Φ, ΦInv)` for `k : ℤ`. -/
def zIter {α : Type*} (Φ ΦInv : α → α) : ℤ → α → α
  | Int.ofNat n, x => Φ^[n] x
  | Int.negSucc n, x => ΦInv^[n + 1] x

/-- Continuous phase-space NUTS orbit transition expectation (`nuts_transition`,
`nuts.rs:5064–5167`): draws uniform random position `i ∈ Fin (2^D)` (encoding the `D`
independent fair direction coins), constructs the length-`2^D` orbit centered at `z`
via `z_k = Φ^{k - i}(z)`, and applies `nutsDoublingKernel`. -/
def nutsOrbitExpect {α : Type*} (Φ ΦInv : α → α) (H : α → ℝ)
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (D : ℕ) (f : α → ℝ≥0∞) (z : α) : ℝ≥0∞ :=
  ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ i : Fin (2 ^ D),
      let orb : Fin (2 ^ D) → α := fun k => zIter Φ ΦInv ((k.1 : ℤ) - (i.1 : ℤ)) z
      let w : Fin (2 ^ D) → ℝ := fun k => Real.exp (-H (orb k))
      ∑ j : Fin (2 ^ D),
        ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D orb w i j) * f (orb j)

/-- Full NUTS transition on position space `θ` (`nuts_transition`, `nuts.rs:5019–5175`):
refresh momentum `p ~ μ_p`, apply the phase-space orbit kernel `T_orb`, and discard `p`. -/
def nutsMarginalExpect {α β : Type*} [MeasurableSpace β] (μp : Measure β)
    (Torb : (α × β → ℝ≥0∞) → (α × β → ℝ≥0∞))
    (f : α → ℝ≥0∞) (θ : α) : ℝ≥0∞ :=
  ∫⁻ p, Torb (fun qp => f qp.1) (θ, p) ∂μp

/-- Target 21 (`nuts.rs:3678–3893`): `no_u_turn_rho` is strictly invariant under orbit
reversal `(ρ, p_-, p_+) ↦ (-ρ, -p_+, -p_-)` for any symmetric inverse mass matrix `M⁻¹`. -/
def noUTurnRhoReversalSym : Prop :=
  ∀ {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (_hSym : MInvᵀ = MInv)
    (rho pMinus pPlus : Vec d),
    noUTurnRho MInv (-rho) (-pPlus) (-pMinus) ↔ noUTurnRho MInv rho pMinus pPlus

/-- Target 22 (`nuts.rs:3899–3932`): `check_merged_no_u_turn` (with and without cross-boundary
checks) is strictly invariant under reversing and swapping the left and right subtrees. -/
def mergedNoUTurnReversalSym : Prop :=
  ∀ {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (_hSym : MInvᵀ = MInv)
    (checkCross : Bool) (L R : SubTreeMom d),
    let L' := R.reverse
    let R' := L.reverse
    mergedNoUTurn MInv checkCross L'.pMinus L'.pPlus L'.pSum R'.pMinus R'.pPlus R'.pSum ↔
      mergedNoUTurn MInv checkCross L.pMinus L.pPlus L.pSum R.pMinus R.pPlus R.pSum

/-- Target 23 (`nuts.rs:4844–4847, 4963–4967, 5088–5096`): the merged energy-diameter and
adjacent edge-difference divergence guard is strictly invariant under reversing the orbit. -/
def orbitDiameterReversalSym : Prop :=
  ∀ {n : ℕ} (H : Fin n → ℝ) (maxDeltaH : ℝ),
    orbitEnergyGuard (fun i : Fin n => H ⟨n - 1 - i.1, by omega⟩) maxDeltaH ↔
      orbitEnergyGuard H maxDeltaH

/-- Target 24 (`nuts.rs:4821–4960`): `build_tree` multinomial merging produces the exact
Boltzmann categorical distribution `w_i / ∑_j w_j` on every valid dyadic subtree of depth `d`. -/
def buildTreeMultinomialExact : Prop :=
  ∀ (d : ℕ) (w : Fin (2 ^ d) → ℝ),
    (∀ i, 0 < w i) →
    ∀ i : Fin (2 ^ d), buildTreeProb d w i = w i / ∑ j : Fin (2 ^ d), w j

/-- Target 25 (`nuts.rs:5064–5167`, Betancourt 2017 / Durmus et al. 2023):
biased progressive dyadic doubling leaves the Boltzmann weights `w` strictly invariant
for every tree depth `D : ℕ`, every positive weight vector `w`, and every symmetric
merge-bridge predicate `bridgeOk`! -/
def biasedProgressiveBoltzmannInvariant : Prop :=
  ∀ {α : Type*}
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → α) (w : Fin (2 ^ D) → ℝ),
    (∀ i, 0 < w i) →
    (∀ i j, 0 ≤ nutsDoublingKernel valid bridgeOk D orb w i j) ∧
    (∀ i, ∑ j : Fin (2 ^ D), nutsDoublingKernel valid bridgeOk D orb w i j = 1) ∧
    (∀ j, ∑ i : Fin (2 ^ D), w i * nutsDoublingKernel valid bridgeOk D orb w i j = w j)

/-- Target 26 (`nuts.rs:5064–5167`): lifting `nutsDoublingKernel` along ANY
measure-preserving invertible integrator `(Φ, ΦInv)` (such as Leapfrog or Omelyan MN2)
leaves the canonical Boltzmann measure `volume.withDensity (exp (-H ·))` strictly invariant! -/
def nutsOrbitKernelInvariant : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (Φ ΦInv : α → α)
    (_hΦMeas : Measurable Φ) (_hInvMeas : Measurable ΦInv)
    (_hLeft : ∀ z, ΦInv (Φ z) = z) (_hRight : ∀ z, Φ (ΦInv z) = z)
    (_hMP : MeasurePreserving Φ μ₀ μ₀)
    (H : α → ℝ) (_hHMeas : Measurable H)
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (_hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : α =>
        let orb : Fin (2 ^ D) → α := fun k => zIter Φ ΦInv ((k.1 : ℤ) - (i.1 : ℤ)) z
        nutsDoublingKernel valid bridgeOk D orb (fun k => Real.exp (-H (orb k))) i j)
    (D : ℕ),
    IsInvariantOp (μ₀.withDensity fun z => ENNReal.ofReal (Real.exp (-H z)))
      (nutsOrbitExpect Φ ΦInv H valid bridgeOk D)

/-- Target 27 (`nuts.rs:5019–5175`): refreshing momentum `p ~ μp` (probability measure)
followed by any `(μθ.prod μp)`-invariant phase-space kernel `Torb` leaves the target
marginal `μθ` strictly invariant. -/
def nutsTransitionMarginalInvariant : Prop :=
  ∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μθ : Measure α) (μp : Measure β) [IsProbabilityMeasure μp] [SFinite μθ]
    (Torb : (α × β → ℝ≥0∞) → (α × β → ℝ≥0∞)),
    (∀ g : α × β → ℝ≥0∞, Measurable g → Measurable (Torb g)) →
    IsInvariantOp (μθ.prod μp) Torb →
    IsInvariantOp μθ (nutsMarginalExpect μp Torb)

end Cascade
