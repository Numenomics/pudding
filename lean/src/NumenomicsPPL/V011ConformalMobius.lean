import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010MamsGuard

/-!
# `NumenomicsPPL.V011ConformalMobius` — `Spin+(D, 1)` Conformal Möbius Bijections & Stereographic MAMS

Formalizes exact algebraic, differential, measure-theoretic, and asymptotic soundness for two
`Spin+(D, 1)` conformal geometry methods:

## Part 1 — Exact `O(D)` Cancellation-Free Conformal Möbius Bijection (`conformal_mobius.rs`)
* **Poincaré-ball radial diffeomorphism** `poincarePhi u = u / √(1 + ‖u‖²)` and its inverse
  `poincarePhiInv y = y / √(1 - ‖y‖²)`: exact squared norm, strict unit-ball image, and
  left/right inverses (`poincarePhi_normSq`, `poincarePhi_normSq_lt_one`,
  `poincarePhi_one_sub_normSq`, `poincarePhiInv_poincarePhi`, `poincarePhi_poincarePhiInv`).
* **Poincaré-ball Möbius translation** `mobiusAdd a x = ((1 + 2⟨a, x⟩ + ‖x‖²) a + (1 - ‖a‖²) x) / Δ(a, x)`:
  Cauchy–Schwarz denominator bounds `(1 - ‖a‖ ‖x‖)² ≤ Δ(a, x) ≤ (1 + ‖a‖ ‖x‖)²`, strict
  positivity, exact conformal hyperbolic identity
  `1 - ‖a ⊕ x‖² = (1 - ‖a‖²)(1 - ‖x‖²) / Δ(a, x)`, identity `0 ⊕ x = x`, reciprocal
  denominator identity `Δ(-a, a ⊕ x) * Δ(a, x) = (1 - ‖a‖²)²`, and exact left/right inverses.
* **Cancellation-free `O(D)` bijection** `conformalMobius a u`: exact algebraic equivalence
  `conformalMobius a u = poincarePhiInv (mobiusAdd a (poincarePhi u))`, identity at `a = 0`,
  and exact global analytical inverse `conformalMobius (-a)`.
* **Genuine Fréchet derivatives & closed-form log-Jacobian determinant:**
  rank-1 determinant lemma (`det_one_add_smul_outer`), exact `HasFDerivAt` for `poincarePhi`,
  `poincarePhiInv`, `mobiusAdd a`, and `conformalMobius a`, exact orthogonality of the
  normalized Möbius Jacobian factor `Q(a, x)ᵀ * Q(a, x) = 1`, exact signed and absolute
  determinant
  `det(D T_a(u)) = ((1 - ‖a‖²) / Δ(a, φ(u)))^((D - 2) / 2)`,
  closed-form `log |det(D T_a(u))| = ((D - 2) / 2) * (log(1 - ‖a‖²) - log Δ(a, φ(u)))`,
  exact `D = 2` volume preservation, exact inverse log-Jacobian cancellation, sharp uniform
  regularity bound `|log |det D T_a(u)|| ≤ (|D - 2| / 2) * log((1 + r_max) / (1 - r_max))`,
  strict ball-vector parameterization `conformalMobiusBallVec`, exact Lebesgue change of
  variables, pushforward density normalization, and `SoundRewrite` equivalence.

## Part 2 — Stereographic `Spin+(D, 1)` Conformal MAMS (`H2b`, Yang et al.)
* **Stereographic bijection `ℝ^D ↔ S^D \ {N}`** (`stereoInv`, `stereoFwd`): exact unit-sphere
  norm, strict North-Pole avoidance `s_last < 1`, exact `1 - s_last = 2 / (1 + ‖z‖²)`, left/right
  inverses, genuine `HasFDerivAt`, exact conformal metric identity
  `⟨D Π⁻¹[v], D Π⁻¹[w]⟩ = ((1 - s_last) / R)² ⟨v, w⟩`, Jacobian factor identity, and
  pushforward log-density relation.
* **Exact North-Pole `ν ≥ D` Student-t threshold:** exact algebraic profile in `t = 1 - s_last`,
  explicit finite uniform upper bound `(max 1 ν)^((ν + D) / 2)` on `(0, 2]` for `ν ≥ D`, exact
  North-Pole limits `0` (`ν > D`) and `D^D` (`ν = D`), and divergence to `+∞` for `0 < ν < D`.
* **Exact great-circle geodesic drift + rational `Spin+(D, 1)` spherical Möbius kick + palindromic
  `MN2` rollout on `T_1 S^D`:** exact unit-tangent-bundle preservation, geodesic group law and
  velocity-flip reversibility, rapidity-capped ball parameter (`‖p‖² < 1`, odd in force),
  spherical Möbius kick unit norm, tangency, exact inverse, velocity-flip conjugation, exact
  conformal log-Jacobian antisymmetry under both `-p` and velocity-flip reversal, full
  `L`-step palindromic `MN2` preservation, time-reversibility, log-Jacobian/`ΔH` antisymmetry,
  and Jacobian-weighted MH detailed balance (both unguarded and with `symGuardAccept B`).
* **Concrete non-vacuity witnesses** for `D = 2` volume preservation, `D = 3` non-trivial
  round-trip & nonzero log-Jacobian, and the `D = 2` Student-t `ν = 2` vs `ν = 1` threshold.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Helper Linear-Algebra & Inner-Product Identities -/

private lemma vecDot_comm' {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma vecDot_add_left {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot (u + v) w = vecDot u w + vecDot v w := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma vecDot_add_right {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot u (v + w) = vecDot u v + vecDot u w := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma vecDot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot u (c • v) = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma vecDot_neg_left' {d : ℕ} (u v : Fin d → ℝ) :
    vecDot (-u) v = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma vecDot_neg_right' {d : ℕ} (u v : Fin d → ℝ) :
    vecDot u (-v) = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma vecDot_zero_left {d : ℕ} (v : Fin d → ℝ) : vecDot 0 v = 0 := by
  simp [vecDot]

private lemma vecDot_zero_right {d : ℕ} (u : Fin d → ℝ) : vecDot u 0 = 0 := by
  simp [vecDot]

private lemma vecNormSq_nonneg' {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma vecNormSq_neg' {d : ℕ} (u : Fin d → ℝ) : vecNormSq (-u) = vecNormSq u := by
  simp [vecNormSq, vecDot]

private lemma vecNormSq_zero {d : ℕ} : vecNormSq (0 : Fin d → ℝ) = 0 := by
  simp [vecNormSq, vecDot]

private lemma vecNormSq_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  unfold vecNormSq
  rw [vecDot_smul_left, vecDot_smul_right]
  ring

private lemma vecNormSq_add {d : ℕ} (u v : Fin d → ℝ) :
    vecNormSq (u + v) = vecNormSq u + 2 * vecDot u v + vecNormSq v := by
  unfold vecNormSq
  rw [vecDot_add_left, vecDot_add_right, vecDot_add_right, vecDot_comm' v u]
  ring

private lemma vecDot_cauchy_schwarz {d : ℕ} (a x : Fin d → ℝ) :
    |vecDot a x| ≤ Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x) := by
  have hcs : (vecDot a x) ^ 2 ≤ vecNormSq a * vecNormSq x := by
    simpa [vecDot, vecNormSq, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a x
  have hha : 0 ≤ vecNormSq a := vecNormSq_nonneg' a
  have hhx : 0 ≤ vecNormSq x := vecNormSq_nonneg' x
  have hsq : |vecDot a x| ^ 2 ≤ (Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hha, Real.sq_sqrt hhx]
    exact hcs
  have hrhs : 0 ≤ Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x) := by positivity
  nlinarith [abs_nonneg (vecDot a x)]

/-- Coordinate projection `(Fin d → ℝ) →L[ℝ] ℝ` onto index `i`. -/
def coordProj {d : ℕ} (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

private lemma vecDot_linear_clm {d : ℕ} (c u : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ => vecDot c x)
      (∑ i : Fin d, c i • coordProj i) u := by
  unfold vecDot
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hproj : HasFDerivAt (fun x : Fin d → ℝ => x i) (coordProj i) u :=
    hasFDerivAt_apply i u
  simpa using hproj.const_mul (c i)

private lemma vecNormSq_hasFDerivAt {d : ℕ} (u : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ => vecNormSq x)
      (∑ i : Fin d, (2 * u i) • coordProj i) u := by
  unfold vecNormSq vecDot
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hproj : HasFDerivAt (fun x : Fin d → ℝ => x i) (coordProj i) u :=
    hasFDerivAt_apply i u
  have hmul := hproj.mul hproj
  convert hmul using 1
  ext v
  simp [coordProj]
  ring

private lemma sum_proj_apply {d : ℕ} (c v : Fin d → ℝ) :
    (∑ i : Fin d, c i • coordProj i) v = vecDot c v := by
  simp [coordProj, vecDot]

private lemma hasFDerivAt_div' {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    {f' g' : (Fin d → ℝ) →L[ℝ] ℝ} {u : Fin d → ℝ}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hg0 : g u ≠ 0) :
    HasFDerivAt (fun x => f x / g x)
      ((g u ^ 2)⁻¹ • (g u • f' - f u • g')) u := by
  have hinv : HasFDerivAt (fun x => (g x)⁻¹) (-((g u ^ 2)⁻¹ • g')) u := by
    have h := HasDerivAt.comp_hasFDerivAt u (hasDerivAt_inv hg0) hg
    simpa [Function.comp_def, div_eq_inv_mul] using h
  have hmul := hf.mul hinv
  have hfun : (f * fun x => (g x)⁻¹) = fun x => f x / g x := by
    funext x; simp [div_eq_mul_inv]
  rw [hfun] at hmul
  convert hmul using 1
  ext v
  simp
  field_simp [hg0]
  ring

private lemma toLin'_clm_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (Matrix.toLin' M).toContinuousLinearMap v = M *ᵥ v := rfl

private lemma toLin'_clm_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ((Matrix.toLin' M).toContinuousLinearMap).det = M.det := by
  change LinearMap.det (Matrix.mulVecLin M) = M.det
  exact Matrix.det_mulVecLin M

/-! ## Part 1: Exact `O(D)` Cancellation-Free `Spin+(D, 1)` Conformal Möbius Bijection -/

/-- Poincaré-ball radial diffeomorphism `φ(u) = u / √(1 + ‖u‖²)`. -/
def poincarePhi {D : ℕ} (u : Fin D → ℝ) : Fin D → ℝ :=
  fun i => u i / Real.sqrt (1 + vecNormSq u)

/-- Inverse Poincaré-ball radial diffeomorphism `φ⁻¹(y) = y / √(1 - ‖y‖²)`. -/
def poincarePhiInv {D : ℕ} (y : Fin D → ℝ) : Fin D → ℝ :=
  fun i => y i / Real.sqrt (1 - vecNormSq y)

/-- Poincaré-ball Möbius addition denominator `Δ(a, x) = 1 + 2⟨a, x⟩ + ‖a‖² ‖x‖²`. -/
def mobiusDenom {D : ℕ} (a x : Fin D → ℝ) : ℝ :=
  1 + 2 * vecDot a x + vecNormSq a * vecNormSq x

/-- Poincaré-ball Möbius addition
`a ⊕ x = ((1 + 2⟨a, x⟩ + ‖x‖²) a + (1 - ‖a‖²) x) / Δ(a, x)`. -/
def mobiusAdd {D : ℕ} (a x : Fin D → ℝ) : Fin D → ℝ :=
  let Δ := mobiusDenom a x
  let ca := 1 + 2 * vecDot a x + vecNormSq x
  let cx := 1 - vecNormSq a
  fun i => (ca * a i + cx * x i) / Δ

/-- Exact `O(D)` cancellation-free conformal Möbius bijection `T_a(u)` matching
`conformal_mobius_forward_f64`:
`x = φ(u)`, `T_a(u) = (√(1 + ‖u‖²) / √((1 - ‖a‖²) Δ(a, x))) * ((1 + 2⟨a, x⟩ + ‖x‖²) a + (1 - ‖a‖²) x)`. -/
def conformalMobius {D : ℕ} (a u : Fin D → ℝ) : Fin D → ℝ :=
  let x := poincarePhi u
  let scale := Real.sqrt (1 + vecNormSq u) / Real.sqrt ((1 - vecNormSq a) * mobiusDenom a x)
  let ca := 1 + 2 * vecDot a x + vecNormSq x
  let cx := 1 - vecNormSq a
  fun i => scale * (ca * a i + cx * x i)

/-- Strict open-ball parameterization `a(w) = (r_max / √(1 + ‖w‖²)) • w` matching
`ConformalMobiusLayer::ball_vector`. -/
def conformalMobiusBallVec {D : ℕ} (rMax : ℝ) (w : Fin D → ℝ) : Fin D → ℝ :=
  (rMax / Real.sqrt (1 + vecNormSq w)) • w

/-- Jacobian matrix `Dφ(u) = s⁻¹ (I - s⁻² u uᵀ)` where `s = √(1 + ‖u‖²)`. -/
def poincarePhiJac {D : ℕ} (u : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let s := Real.sqrt (1 + vecNormSq u)
  s⁻¹ • ((1 : Matrix (Fin D) (Fin D) ℝ) + (-(1 + vecNormSq u)⁻¹) • Matrix.of fun i j => u i * u j)

/-- Jacobian matrix `Dφ⁻¹(y) = t⁻¹ (I + t⁻² y yᵀ)` where `t = √(1 - ‖y‖²)`. -/
def poincarePhiInvJac {D : ℕ} (y : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let t := Real.sqrt (1 - vecNormSq y)
  t⁻¹ • ((1 : Matrix (Fin D) (Fin D) ℝ) + (1 - vecNormSq y)⁻¹ • Matrix.of fun i j => y i * y j)

/-- Orthogonal matrix factor `Q(a, x)` of the Möbius addition Jacobian `D(a ⊕ ·)(x)`. -/
def mobiusAddOrthMat {D : ℕ} (a x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let Δ := mobiusDenom a x
  let α := vecNormSq a
  let ξ := vecNormSq x
  let γ := vecDot a x
  (1 : Matrix (Fin D) (Fin D) ℝ) +
    (2 / Δ) • Matrix.of fun i j =>
      ((1 + 2 * γ) * x j - ξ * a j) * a i - (a j + α * x j) * x i

/-- Jacobian matrix `D(a ⊕ ·)(x) = ((1 - ‖a‖²) / Δ(a, x)) • Q(a, x)`. -/
def mobiusAddJac {D : ℕ} (a x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  ((1 - vecNormSq a) / mobiusDenom a x) • mobiusAddOrthMat a x

/-- Composite Jacobian matrix `D T_a(u) = Dφ⁻¹(a ⊕ φ(u)) * D(a ⊕ ·)(φ(u)) * Dφ(u)`. -/
def conformalMobiusJac {D : ℕ} (a u : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  poincarePhiInvJac (mobiusAdd a (poincarePhi u)) *
    mobiusAddJac a (poincarePhi u) *
    poincarePhiJac u

/-- Closed-form log-Jacobian determinant
`((D - 2) / 2) * (log(1 - ‖a‖²) - log Δ(a, φ(u)))`. -/
def conformalMobiusLogAbsDet {D : ℕ} (a u : Fin D → ℝ) : ℝ :=
  (((D : ℝ) - 2) / 2) * (Real.log (1 - vecNormSq a) - Real.log (mobiusDenom a (poincarePhi u)))

/-! ### 1.1 Poincaré-Ball Radial Diffeomorphism -/

theorem poincarePhi_normSq {D : ℕ} (u : Fin D → ℝ) :
    vecNormSq (poincarePhi u) = vecNormSq u / (1 + vecNormSq u) := by
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have hdiv : (∑ i : Fin D, (u i / Real.sqrt (1 + vecNormSq u)) *
      (u i / Real.sqrt (1 + vecNormSq u))) =
      vecNormSq u / (Real.sqrt (1 + vecNormSq u)) ^ 2 := by
    unfold vecNormSq vecDot
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ i : Fin D, (u i / Real.sqrt (1 + vecNormSq u)) *
      (u i / Real.sqrt (1 + vecNormSq u))) = vecNormSq u / (1 + vecNormSq u)
  rw [hdiv, Real.sq_sqrt hpos.le]

theorem poincarePhi_normSq_lt_one {D : ℕ} (u : Fin D → ℝ) :
    vecNormSq (poincarePhi u) < 1 := by
  rw [poincarePhi_normSq]
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  rw [div_lt_one hpos]
  linarith

theorem poincarePhi_one_sub_normSq {D : ℕ} (u : Fin D → ℝ) :
    1 - vecNormSq (poincarePhi u) = 1 / (1 + vecNormSq u) := by
  rw [poincarePhi_normSq]
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  field_simp [hpos.ne']
  ring

theorem poincarePhiInv_poincarePhi {D : ℕ} (u : Fin D → ℝ) :
    poincarePhiInv (poincarePhi u) = u := by
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have hsqrt_pos : 0 < Real.sqrt (1 + vecNormSq u) := Real.sqrt_pos.mpr hpos
  funext i
  unfold poincarePhiInv
  rw [poincarePhi_one_sub_normSq u, Real.sqrt_div zero_le_one, Real.sqrt_one]
  unfold poincarePhi
  field_simp [hsqrt_pos.ne']

theorem poincarePhi_poincarePhiInv {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    poincarePhi (poincarePhiInv y) = y := by
  have hpos : 0 < 1 - vecNormSq y := sub_pos.mpr hy
  have hsqrt_pos : 0 < Real.sqrt (1 - vecNormSq y) := Real.sqrt_pos.mpr hpos
  have hnorm : vecNormSq (poincarePhiInv y) = vecNormSq y / (1 - vecNormSq y) := by
    have hdiv : (∑ i : Fin D, (y i / Real.sqrt (1 - vecNormSq y)) *
        (y i / Real.sqrt (1 - vecNormSq y))) =
        vecNormSq y / (Real.sqrt (1 - vecNormSq y)) ^ 2 := by
      unfold vecNormSq vecDot
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∑ i : Fin D, (y i / Real.sqrt (1 - vecNormSq y)) *
        (y i / Real.sqrt (1 - vecNormSq y))) = vecNormSq y / (1 - vecNormSq y)
    rw [hdiv, Real.sq_sqrt hpos.le]
  have h1 : 1 + vecNormSq (poincarePhiInv y) = 1 / (1 - vecNormSq y) := by
    rw [hnorm]
    field_simp [hpos.ne']
    ring
  funext i
  unfold poincarePhi
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
  unfold poincarePhiInv
  field_simp [hsqrt_pos.ne']

/-! ### 1.2 Poincaré-Ball Möbius Translation -/

theorem mobiusDenom_bounds {D : ℕ} (a x : Fin D → ℝ) :
    (1 - Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 ≤ mobiusDenom a x ∧
      mobiusDenom a x ≤ (1 + Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 := by
  have hcs := vecDot_cauchy_schwarz a x
  have habs := abs_le.mp hcs
  have ha : 0 ≤ vecNormSq a := vecNormSq_nonneg' a
  have hx : 0 ≤ vecNormSq x := vecNormSq_nonneg' x
  have hprod : (Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 =
      vecNormSq a * vecNormSq x := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hx]
  unfold mobiusDenom
  constructor <;> nlinarith [habs.1, habs.2, hprod]

theorem mobiusDenom_pos {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    0 < mobiusDenom a x := by
  have hlb := (mobiusDenom_bounds a x).1
  have hsa : Real.sqrt (vecNormSq a) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using ha
  have hsx : Real.sqrt (vecNormSq x) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hx
  have hprod_lt : Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x) < 1 := by
    calc
      Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)
          ≤ Real.sqrt (vecNormSq a) * 1 :=
            mul_le_mul_of_nonneg_left hsx (Real.sqrt_nonneg _)
      _ = Real.sqrt (vecNormSq a) := mul_one _
      _ < 1 := hsa
  have hsq : 0 < (1 - Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hprod_lt)
  linarith

private lemma mobius_num_normSq {D : ℕ} (a x : Fin D → ℝ) :
    vecNormSq (fun i => (1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i) =
      mobiusDenom a x * (vecNormSq a + 2 * vecDot a x + vecNormSq x) := by
  set ca := 1 + 2 * vecDot a x + vecNormSq x
  set cx := 1 - vecNormSq a
  have h : (fun i => ca * a i + cx * x i) = ca • a + cx • x := rfl
  rw [h, vecNormSq_add, vecNormSq_smul, vecNormSq_smul, vecDot_smul_left, vecDot_smul_right]
  unfold mobiusDenom
  dsimp only [ca, cx]
  ring

theorem mobiusAdd_one_sub_normSq {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    1 - vecNormSq (mobiusAdd a x) = (1 - vecNormSq a) * (1 - vecNormSq x) / mobiusDenom a x := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx
  set Δ := mobiusDenom a x
  set N : Fin D → ℝ := fun i => (1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i
  have hnorm : vecNormSq (mobiusAdd a x) = vecNormSq N / Δ ^ 2 := by
    have hfun : mobiusAdd a x = Δ⁻¹ • N := by
      funext i
      simp [mobiusAdd, N, Δ, div_eq_inv_mul]
    rw [hfun, vecNormSq_smul, inv_pow, inv_mul_eq_div]
  rw [hnorm, mobius_num_normSq a x]
  have hΔne : Δ ≠ 0 := hΔpos.ne'
  field_simp [hΔne]
  dsimp only [Δ, mobiusDenom]
  ring

theorem mobiusAdd_normSq_lt_one {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x < 1) :
    vecNormSq (mobiusAdd a x) < 1 := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx.le
  have h1 := mobiusAdd_one_sub_normSq ha hx.le
  have hrhs : 0 < (1 - vecNormSq a) * (1 - vecNormSq x) / mobiusDenom a x :=
    div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx)) hΔpos
  linarith

theorem mobiusAdd_zero_left {D : ℕ} (x : Fin D → ℝ) :
    mobiusAdd 0 x = x := by
  funext i
  simp [mobiusAdd, mobiusDenom, vecDot_zero_left, vecNormSq_zero]

private lemma vecDot_a_mobiusAdd {D : ℕ} (a x : Fin D → ℝ) :
    vecDot a (mobiusAdd a x) =
      (vecNormSq a + vecDot a x + vecNormSq a * vecDot a x + vecNormSq a * vecNormSq x) /
        mobiusDenom a x := by
  set Δ := mobiusDenom a x
  set ca := 1 + 2 * vecDot a x + vecNormSq x
  set cx := 1 - vecNormSq a
  have hfun : mobiusAdd a x = Δ⁻¹ • (ca • a + cx • x) := by
    funext i
    simp [mobiusAdd, Δ, ca, cx, div_eq_inv_mul]
  rw [hfun, vecDot_smul_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
  change Δ⁻¹ * (ca * vecNormSq a + cx * vecDot a x) = _
  rw [inv_mul_eq_div]
  congr 1
  dsimp only [ca, cx]
  ring

theorem mobiusDenom_neg_mobiusAdd_mul {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    mobiusDenom (-a) (mobiusAdd a x) * mobiusDenom a x = (1 - vecNormSq a) ^ 2 := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx
  have hnorm_y : vecNormSq (mobiusAdd a x) =
      (vecNormSq a + 2 * vecDot a x + vecNormSq x) / mobiusDenom a x := by
    have h1 := mobiusAdd_one_sub_normSq ha hx
    have hΔne : mobiusDenom a x ≠ 0 := hΔpos.ne'
    have h2 : vecNormSq (mobiusAdd a x) =
        1 - (1 - vecNormSq a) * (1 - vecNormSq x) / mobiusDenom a x := by linarith
    rw [h2]
    field_simp [hΔne]
    unfold mobiusDenom
    ring
  unfold mobiusDenom
  rw [vecDot_neg_left', vecNormSq_neg', vecDot_a_mobiusAdd a x, hnorm_y]
  have hΔne : mobiusDenom a x ≠ 0 := hΔpos.ne'
  field_simp [hΔne]
  unfold mobiusDenom
  ring

theorem mobiusAdd_neg_left_cancel {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    mobiusAdd (-a) (mobiusAdd a x) = x := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx
  have hmul : mobiusDenom (-a) (mobiusAdd a x) * mobiusDenom a x = (1 - vecNormSq a) ^ 2 :=
    mobiusDenom_neg_mobiusAdd_mul ha hx
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have hΔrev : mobiusDenom (-a) (mobiusAdd a x) = (1 - vecNormSq a) ^ 2 / mobiusDenom a x :=
    eq_div_of_mul_eq hΔpos.ne' hmul
  have hnorm_y : vecNormSq (mobiusAdd a x) =
      (vecNormSq a + 2 * vecDot a x + vecNormSq x) / mobiusDenom a x := by
    have h1 := mobiusAdd_one_sub_normSq ha hx
    have h2 : vecNormSq (mobiusAdd a x) =
        1 - (1 - vecNormSq a) * (1 - vecNormSq x) / mobiusDenom a x := by linarith
    rw [h2]
    field_simp [hΔpos.ne']
    unfold mobiusDenom
    ring
  set y := mobiusAdd a x
  funext i
  change ((1 + 2 * vecDot (-a) y + vecNormSq y) * (-a) i + (1 - vecNormSq (-a)) * y i) /
      mobiusDenom (-a) y = x i
  have hyi : y i = ((1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i) /
      mobiusDenom a x := rfl
  rw [vecDot_neg_left', vecNormSq_neg', vecDot_a_mobiusAdd a x, hnorm_y, hΔrev, hyi]
  have hΔne : mobiusDenom a x ≠ 0 := hΔpos.ne'
  have h1ma_ne : 1 - vecNormSq a ≠ 0 := h1ma_pos.ne'
  simp only [Pi.neg_apply]
  field_simp [hΔne, h1ma_ne]
  unfold mobiusDenom
  ring

theorem mobiusAdd_neg_right_cancel {D : ℕ} {a y : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hy : vecNormSq y ≤ 1) :
    mobiusAdd a (mobiusAdd (-a) y) = y := by
  have hneg : vecNormSq (-a) < 1 := by rwa [vecNormSq_neg']
  have h := mobiusAdd_neg_left_cancel hneg hy
  simpa using h

/-! ### 1.3 Cancellation-Free `O(D)` Conformal Möbius Bijection -/

theorem conformalMobius_eq_conj {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobius a u = poincarePhiInv (mobiusAdd a (poincarePhi u)) := by
  set x := poincarePhi u
  have hx : vecNormSq x < 1 := poincarePhi_normSq_lt_one u
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx.le
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have hu_pos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have h1my : 1 - vecNormSq (mobiusAdd a x) =
      (1 - vecNormSq a) / ((1 + vecNormSq u) * mobiusDenom a x) := by
    rw [mobiusAdd_one_sub_normSq ha hx.le, poincarePhi_one_sub_normSq u]
    field_simp [hΔpos.ne', hu_pos.ne']
  have hsqrt_y : Real.sqrt (1 - vecNormSq (mobiusAdd a x)) =
      Real.sqrt (1 - vecNormSq a) / (Real.sqrt (1 + vecNormSq u) * Real.sqrt (mobiusDenom a x)) := by
    rw [h1my, Real.sqrt_div h1ma_pos.le, Real.sqrt_mul hu_pos.le]
  set y := mobiusAdd a x
  funext i
  change (Real.sqrt (1 + vecNormSq u) / Real.sqrt ((1 - vecNormSq a) * mobiusDenom a x)) *
      ((1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i) =
    y i / Real.sqrt (1 - vecNormSq y)
  have hyi : y i = ((1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i) /
      mobiusDenom a x := rfl
  rw [hsqrt_y, hyi, Real.sqrt_mul h1ma_pos.le]
  have hΔsqrt_pos : 0 < Real.sqrt (mobiusDenom a x) := Real.sqrt_pos.mpr hΔpos
  have h1ma_sqrt_pos : 0 < Real.sqrt (1 - vecNormSq a) := Real.sqrt_pos.mpr h1ma_pos
  have hu_sqrt_pos : 0 < Real.sqrt (1 + vecNormSq u) := Real.sqrt_pos.mpr hu_pos
  have hΔne : mobiusDenom a x ≠ 0 := hΔpos.ne'
  field_simp [hΔne, hΔsqrt_pos.ne', h1ma_sqrt_pos.ne', hu_sqrt_pos.ne']
  rw [Real.sq_sqrt hΔpos.le]
  ring

theorem conformalMobius_zero {D : ℕ} (u : Fin D → ℝ) :
    conformalMobius 0 u = u := by
  have h0 : vecNormSq (0 : Fin D → ℝ) < 1 := by simp [vecNormSq_zero]
  rw [conformalMobius_eq_conj h0 u, mobiusAdd_zero_left, poincarePhiInv_poincarePhi]

theorem conformalMobius_left_inv {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobius (-a) (conformalMobius a u) = u := by
  have hneg : vecNormSq (-a) < 1 := by rwa [vecNormSq_neg']
  have hx : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hy : vecNormSq (mobiusAdd a (poincarePhi u)) < 1 := mobiusAdd_normSq_lt_one ha hx
  rw [conformalMobius_eq_conj hneg, conformalMobius_eq_conj ha,
    poincarePhi_poincarePhiInv hy, mobiusAdd_neg_left_cancel ha hx.le,
    poincarePhiInv_poincarePhi]

theorem conformalMobius_right_inv {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (v : Fin D → ℝ) :
    conformalMobius a (conformalMobius (-a) v) = v := by
  have hneg : vecNormSq (-a) < 1 := by rwa [vecNormSq_neg']
  have h := conformalMobius_left_inv hneg v
  simpa using h

/-! ### 1.4 Exact Fréchet Derivatives & Closed-Form Log-Jacobian Determinant -/

/-- **Rank-1 Matrix Determinant Lemma (Sylvester's Determinant Identity):**
For every `D : ℕ`, `c : ℝ`, and `u : Fin D → ℝ`,
`det(I_D + c · u uᵀ) = 1 + c ‖u‖²`. -/
theorem det_one_add_smul_outer {D : ℕ} (c : ℝ) (u : Fin D → ℝ) :
    ((1 : Matrix (Fin D) (Fin D) ℝ) + c • Matrix.of fun i j => u i * u j).det =
      1 + c * vecNormSq u := by
  let colU : Matrix (Fin D) Unit ℝ := Matrix.of fun i _ => u i
  let rowU : Matrix Unit (Fin D) ℝ := Matrix.of fun _ j => u j
  let M : Matrix (Fin D ⊕ Unit) (Fin D ⊕ Unit) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ) (-(c • colU)) rowU (1 : Matrix Unit Unit ℝ)
  let L₁ : Matrix (Fin D ⊕ Unit) (Fin D ⊕ Unit) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ) (c • colU) 0 (1 : Matrix Unit Unit ℝ)
  let L₂ : Matrix (Fin D ⊕ Unit) (Fin D ⊕ Unit) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ) 0 (-rowU) (1 : Matrix Unit Unit ℝ)
  have hL₁_det : L₁.det = 1 := by
    simp [L₁]
  have hL₂_det : L₂.det = 1 := by
    simp [L₂]
  have hmul₁ : L₁ * M =
      Matrix.fromBlocks ((1 : Matrix (Fin D) (Fin D) ℝ) + c • Matrix.of fun i j => u i * u j)
        0 rowU (1 : Matrix Unit Unit ℝ) := by
    simp only [L₁, M, Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp [colU, rowU, Matrix.mul_apply, mul_assoc]
    · ext i j
      simp
    · simp
    · simp
  have hmul₂ : L₂ * M =
      Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ) (-(c • colU))
        0 (Matrix.of fun (_ _ : Unit) => 1 + c * vecNormSq u) := by
    simp only [L₂, M, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext i j
      simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply, rowU, colU, vecNormSq, vecDot,
        neg_mul, mul_neg, neg_neg, mul_one]
      rw [Finset.mul_sum]
      have hsum : ∑ k : Fin D, u k * (c * u k) = ∑ k : Fin D, c * (u k * u k) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, add_comm]
  have hdet₁ : M.det = ((1 : Matrix (Fin D) (Fin D) ℝ) + c • Matrix.of fun i j => u i * u j).det := by
    have h := congrArg Matrix.det hmul₁
    rw [Matrix.det_mul, hL₁_det, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h
    exact h
  have hdet₂ : M.det = 1 + c * vecNormSq u := by
    have h := congrArg Matrix.det hmul₂
    rw [Matrix.det_mul, hL₂_det, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
    simpa [Matrix.det_unique] using h
  rw [← hdet₁, hdet₂]

theorem poincarePhi_hasFDerivAt {D : ℕ} (u : Fin D → ℝ) :
    HasFDerivAt (poincarePhi (D := D)) (Matrix.toLin' (poincarePhiJac u)).toContinuousLinearMap u := by
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have hsqrt_pos : 0 < Real.sqrt (1 + vecNormSq u) := Real.sqrt_pos.mpr hpos
  have hnorm_deriv : HasFDerivAt (fun x : Fin D → ℝ => 1 + vecNormSq x)
      (∑ j : Fin D, (2 * u j) • coordProj j) u :=
    (vecNormSq_hasFDerivAt u).const_add 1
  have hsqrt_deriv : HasFDerivAt (fun x : Fin D → ℝ => Real.sqrt (1 + vecNormSq x))
      ((1 / (2 * Real.sqrt (1 + vecNormSq u))) •
        (∑ j : Fin D, (2 * u j) • coordProj j)) u :=
    HasDerivAt.comp_hasFDerivAt u (Real.hasDerivAt_sqrt hpos.ne') hnorm_deriv
  have hcoord : ∀ i : Fin D, HasFDerivAt (fun x : Fin D → ℝ => poincarePhi x i)
      (((Real.sqrt (1 + vecNormSq u)) ^ 2)⁻¹ •
        ((Real.sqrt (1 + vecNormSq u)) • coordProj i -
          u i • ((1 / (2 * Real.sqrt (1 + vecNormSq u))) •
            (∑ j : Fin D, (2 * u j) • coordProj j)))) u := by
    intro i
    have hnum : HasFDerivAt (fun x : Fin D → ℝ => x i) (coordProj i) u :=
      hasFDerivAt_apply i u
    exact hasFDerivAt_div' hnum hsqrt_deriv hsqrt_pos.ne'
  have hpi := hasFDerivAt_pi.mpr hcoord
  convert hpi using 1
  ext v i
  rw [toLin'_clm_apply]
  simp only [ContinuousLinearMap.pi_apply]
  have hmv : (poincarePhiJac u *ᵥ v) i =
      (Real.sqrt (1 + vecNormSq u))⁻¹ * (v i - (1 + vecNormSq u)⁻¹ * (u i * vecDot u v)) := by
    unfold poincarePhiJac
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, vecDot]
    have hsplit : ∀ j : Fin D,
        (Real.sqrt (1 + vecNormSq u))⁻¹ *
          ((if i = j then (1 : ℝ) else 0) + -(1 + vecNormSq u)⁻¹ * (u i * u j)) * v j =
          (Real.sqrt (1 + vecNormSq u))⁻¹ *
            ((if i = j then v j else 0) - (1 + vecNormSq u)⁻¹ * u i * (u j * v j)) := by
      intro j; split_ifs <;> ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum]
    ring
  rw [hmv]
  have hrhs : ((((Real.sqrt (1 + vecNormSq u)) ^ 2)⁻¹ •
      ((Real.sqrt (1 + vecNormSq u)) • coordProj i -
        u i • ((1 / (2 * Real.sqrt (1 + vecNormSq u))) •
          (∑ j : Fin D, (2 * u j) • coordProj j)))) v) =
      (1 + vecNormSq u)⁻¹ * (Real.sqrt (1 + vecNormSq u) * v i -
        u i * ((1 / (2 * Real.sqrt (1 + vecNormSq u))) * (2 * vecDot u v))) := by
    have hdot2 : ∑ j : Fin D, 2 * u j * v j = 2 * vecDot u v := by
      unfold vecDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp [coordProj, Real.sq_sqrt hpos.le, hdot2]
  rw [hrhs]
  field_simp [hpos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hpos.le]

theorem poincarePhiJac_det {D : ℕ} (u : Fin D → ℝ) :
    (poincarePhiJac u).det = (1 + vecNormSq u) ^ (-((D : ℝ) + 2) / 2) := by
  have hpos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have hsqrt_pos : 0 < Real.sqrt (1 + vecNormSq u) := Real.sqrt_pos.mpr hpos
  unfold poincarePhiJac
  rw [Matrix.det_smul, Fintype.card_fin, det_one_add_smul_outer]
  have hfac : 1 + -(1 + vecNormSq u)⁻¹ * vecNormSq u = (1 + vecNormSq u)⁻¹ := by
    field_simp [hpos.ne']
    ring
  rw [hfac, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
  congr 1
  ring

theorem poincarePhiInv_hasFDerivAt {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    HasFDerivAt (poincarePhiInv (D := D))
      (Matrix.toLin' (poincarePhiInvJac y)).toContinuousLinearMap y := by
  have hpos : 0 < 1 - vecNormSq y := sub_pos.mpr hy
  have hsqrt_pos : 0 < Real.sqrt (1 - vecNormSq y) := Real.sqrt_pos.mpr hpos
  have hnorm_deriv : HasFDerivAt (fun x : Fin D → ℝ => 1 - vecNormSq x)
      (-(∑ j : Fin D, (2 * y j) • coordProj j)) y := by
    have h := ((vecNormSq_hasFDerivAt y).neg).const_add 1
    simpa [sub_eq_add_neg] using h
  have hsqrt_deriv : HasFDerivAt (fun x : Fin D → ℝ => Real.sqrt (1 - vecNormSq x))
      ((1 / (2 * Real.sqrt (1 - vecNormSq y))) •
        (-(∑ j : Fin D, (2 * y j) • coordProj j))) y :=
    HasDerivAt.comp_hasFDerivAt y (Real.hasDerivAt_sqrt hpos.ne') hnorm_deriv
  have hcoord : ∀ i : Fin D, HasFDerivAt (fun x : Fin D → ℝ => poincarePhiInv x i)
      (((Real.sqrt (1 - vecNormSq y)) ^ 2)⁻¹ •
        ((Real.sqrt (1 - vecNormSq y)) • coordProj i -
          y i • ((1 / (2 * Real.sqrt (1 - vecNormSq y))) •
            (-(∑ j : Fin D, (2 * y j) • coordProj j))))) y := by
    intro i
    have hnum : HasFDerivAt (fun x : Fin D → ℝ => x i) (coordProj i) y :=
      hasFDerivAt_apply i y
    exact hasFDerivAt_div' hnum hsqrt_deriv hsqrt_pos.ne'
  have hpi := hasFDerivAt_pi.mpr hcoord
  convert hpi using 1
  ext v i
  rw [toLin'_clm_apply]
  simp only [ContinuousLinearMap.pi_apply]
  have hmv : (poincarePhiInvJac y *ᵥ v) i =
      (Real.sqrt (1 - vecNormSq y))⁻¹ * (v i + (1 - vecNormSq y)⁻¹ * (y i * vecDot y v)) := by
    unfold poincarePhiInvJac
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, vecDot]
    have hsplit : ∀ j : Fin D,
        (Real.sqrt (1 - vecNormSq y))⁻¹ *
          ((if i = j then (1 : ℝ) else 0) + (1 - vecNormSq y)⁻¹ * (y i * y j)) * v j =
          (Real.sqrt (1 - vecNormSq y))⁻¹ *
            ((if i = j then v j else 0) + (1 - vecNormSq y)⁻¹ * y i * (y j * v j)) := by
      intro j; split_ifs <;> ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum]
    ring
  rw [hmv]
  have hrhs : ((((Real.sqrt (1 - vecNormSq y)) ^ 2)⁻¹ •
      ((Real.sqrt (1 - vecNormSq y)) • coordProj i -
        y i • ((1 / (2 * Real.sqrt (1 - vecNormSq y))) •
          (-(∑ j : Fin D, (2 * y j) • coordProj j))))) v) =
      (1 - vecNormSq y)⁻¹ * (Real.sqrt (1 - vecNormSq y) * v i -
        y i * ((1 / (2 * Real.sqrt (1 - vecNormSq y))) * (-(2 * vecDot y v)))) := by
    have hdot2 : ∑ j : Fin D, 2 * y j * v j = 2 * vecDot y v := by
      unfold vecDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp [coordProj, Real.sq_sqrt hpos.le, hdot2]
    ring
  rw [hrhs]
  field_simp [hpos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

theorem poincarePhiInvJac_det {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    (poincarePhiInvJac y).det = (1 - vecNormSq y) ^ (-((D : ℝ) + 2) / 2) := by
  have hpos : 0 < 1 - vecNormSq y := sub_pos.mpr hy
  unfold poincarePhiInvJac
  rw [Matrix.det_smul, Fintype.card_fin, det_one_add_smul_outer]
  have hfac : 1 + (1 - vecNormSq y)⁻¹ * vecNormSq y = (1 - vecNormSq y)⁻¹ := by
    field_simp [hpos.ne']
    ring
  rw [hfac, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
  congr 1
  ring

private lemma mobiusAddOrthMat_mulVec {D : ℕ} (a x v : Fin D → ℝ) :
    mobiusAddOrthMat a x *ᵥ v =
      v + (2 / mobiusDenom a x) •
        (((1 + 2 * vecDot a x) * vecDot x v - vecNormSq x * vecDot a v) • a -
          (vecDot a v + vecNormSq a * vecDot x v) • x) := by
  funext i
  unfold mobiusAddOrthMat
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ j : Fin D,
      ((if i = j then (1 : ℝ) else 0) +
        (2 / mobiusDenom a x) *
          (((1 + 2 * vecDot a x) * x j - vecNormSq x * a j) * a i -
            (a j + vecNormSq a * x j) * x i)) * v j =
      (if i = j then v j else 0) +
        (2 / mobiusDenom a x) *
          (((1 + 2 * vecDot a x) * a i - vecNormSq a * x i) * (x j * v j) -
            (vecNormSq x * a i + x i) * (a j * v j)) := by
    intro j; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change v i + 2 / mobiusDenom a x *
      (((1 + 2 * vecDot a x) * a i - vecNormSq a * x i) * vecDot x v -
        (vecNormSq x * a i + x i) * vecDot a v) = _
  ring

private lemma mobiusAddOrthMat_inner {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) (v w : Fin D → ℝ) :
    vecDot (mobiusAddOrthMat a x *ᵥ v) (mobiusAddOrthMat a x *ᵥ w) = vecDot v w := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx
  set Δ := mobiusDenom a x
  set α := vecNormSq a
  set ξ := vecNormSq x
  set γ := vecDot a x
  set c₁v := (1 + 2 * γ) * vecDot x v - ξ * vecDot a v
  set c₂v := -(vecDot a v + α * vecDot x v)
  set c₁w := (1 + 2 * γ) * vecDot x w - ξ * vecDot a w
  set c₂w := -(vecDot a w + α * vecDot x w)
  have hQv : mobiusAddOrthMat a x *ᵥ v = v + (2 / Δ) • (c₁v • a + c₂v • x) := by
    rw [mobiusAddOrthMat_mulVec]
    funext i
    simp [Δ, α, ξ, γ, c₁v, c₂v]
    ring
  have hQw : mobiusAddOrthMat a x *ᵥ w = w + (2 / Δ) • (c₁w • a + c₂w • x) := by
    rw [mobiusAddOrthMat_mulVec]
    funext i
    simp [Δ, α, ξ, γ, c₁w, c₂w]
    ring
  rw [hQv, hQw]
  simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right]
  rw [vecDot_comm' v a, vecDot_comm' v x, vecDot_comm' x a]
  have hΔne : Δ ≠ 0 := hΔpos.ne'
  field_simp [hΔne]
  have hΔdef : Δ = 1 + 2 * γ + α * ξ := rfl
  rw [hΔdef]
  dsimp only [c₁v, c₂v, c₁w, c₂w, α, ξ, γ]
  unfold vecNormSq
  ring

theorem mobiusAddOrthMat_orthogonal {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    (mobiusAddOrthMat a x)ᵀ * mobiusAddOrthMat a x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner := mobiusAddOrthMat_inner ha hx (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hlhs : vecDot (mobiusAddOrthMat a x *ᵥ Pi.single i (1 : ℝ))
      (mobiusAddOrthMat a x *ᵥ Pi.single j (1 : ℝ)) =
      ∑ k : Fin D, (mobiusAddOrthMat a x)ᵀ i k * mobiusAddOrthMat a x k j := by
    unfold vecDot
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrhs : vecDot (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
    unfold vecDot
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki; simp [Pi.single_apply, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hlhs, hinner, hrhs]

theorem mobiusAdd_hasFDerivAt {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x < 1) :
    HasFDerivAt (mobiusAdd a) (Matrix.toLin' (mobiusAddJac a x)).toContinuousLinearMap x := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx.le
  have hdot_a : HasFDerivAt (fun y : Fin D → ℝ => vecDot a y)
      (∑ j : Fin D, a j • coordProj j) x :=
    vecDot_linear_clm a x
  have hnorm : HasFDerivAt (fun y : Fin D → ℝ => vecNormSq y)
      (∑ j : Fin D, (2 * x j) • coordProj j) x :=
    vecNormSq_hasFDerivAt x
  have hΔ_deriv : HasFDerivAt (fun y : Fin D → ℝ => mobiusDenom a y)
      ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
        (vecNormSq a) • (∑ j : Fin D, (2 * x j) • coordProj j)) x := by
    unfold mobiusDenom
    exact ((hdot_a.const_mul 2).const_add 1).add (hnorm.const_mul (vecNormSq a))
  have hca_deriv : HasFDerivAt (fun y : Fin D → ℝ => 1 + 2 * vecDot a y + vecNormSq y)
      ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
        (∑ j : Fin D, (2 * x j) • coordProj j)) x :=
    ((hdot_a.const_mul 2).const_add 1).add hnorm
  have hcoord : ∀ i : Fin D, HasFDerivAt (fun y : Fin D → ℝ => mobiusAdd a y i)
      ((mobiusDenom a x ^ 2)⁻¹ •
        (mobiusDenom a x •
            (a i • ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
              (∑ j : Fin D, (2 * x j) • coordProj j)) +
              (1 - vecNormSq a) • coordProj i) -
          ((1 + 2 * vecDot a x + vecNormSq x) * a i + (1 - vecNormSq a) * x i) •
            ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
              (vecNormSq a) • (∑ j : Fin D, (2 * x j) • coordProj j)))) x := by
    intro i
    have hproj : HasFDerivAt (fun y : Fin D → ℝ => y i) (coordProj i) x :=
      hasFDerivAt_apply i x
    have hnum : HasFDerivAt
        (fun y : Fin D → ℝ => (1 + 2 * vecDot a y + vecNormSq y) * a i + (1 - vecNormSq a) * y i)
        (a i • ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
            (∑ j : Fin D, (2 * x j) • coordProj j)) +
          (1 - vecNormSq a) • coordProj i) x := by
      have h1 : HasFDerivAt (fun y : Fin D → ℝ => a i * (1 + 2 * vecDot a y + vecNormSq y))
          (a i • ((2 : ℝ) • (∑ j : Fin D, a j • coordProj j) +
            (∑ j : Fin D, (2 * x j) • coordProj j))) x :=
        hca_deriv.const_mul (a i)
      have h2 : HasFDerivAt (fun y : Fin D → ℝ => (1 - vecNormSq a) * y i)
          ((1 - vecNormSq a) • coordProj i) x :=
        hproj.const_mul (1 - vecNormSq a)
      have hadd := h1.add h2
      have hfun : (fun y : Fin D → ℝ =>
          a i * (1 + 2 * vecDot a y + vecNormSq y) + (1 - vecNormSq a) * y i) =
          fun y : Fin D → ℝ =>
            (1 + 2 * vecDot a y + vecNormSq y) * a i + (1 - vecNormSq a) * y i := by
        funext y; ring
      rwa [← hfun]
    exact hasFDerivAt_div' hnum hΔ_deriv hΔpos.ne'
  have hpi := hasFDerivAt_pi.mpr hcoord
  convert hpi using 1
  ext v i
  rw [toLin'_clm_apply]
  unfold mobiusAddJac
  rw [Matrix.smul_mulVec, mobiusAddOrthMat_mulVec]
  have hdot2x : ∑ j : Fin D, 2 * x j * v j = 2 * vecDot x v := by
    unfold vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdota : ∑ j : Fin D, a j * v j = vecDot a v := rfl
  simp [coordProj, hdot2x, hdota]
  have hΔne : mobiusDenom a x ≠ 0 := hΔpos.ne'
  field_simp [hΔne]
  unfold mobiusDenom
  ring

theorem mobiusAddJac_abs_det {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    |(mobiusAddJac a x).det| = ((1 - vecNormSq a) / mobiusDenom a x) ^ D := by
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have horth := mobiusAddOrthMat_orthogonal ha hx
  have hQdet_sq : (mobiusAddOrthMat a x).det ^ 2 = 1 := by
    have h := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  have hQabs : |(mobiusAddOrthMat a x).det| = 1 := by
    have h : |(mobiusAddOrthMat a x).det| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using hQdet_sq
    nlinarith [abs_nonneg (mobiusAddOrthMat a x).det]
  unfold mobiusAddJac
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, hQabs, mul_one,
    abs_of_pos (pow_pos (div_pos h1ma_pos hΔpos) D)]

theorem mobiusAddJac_det_pos {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    (mobiusAddJac a x).det = ((1 - vecNormSq a) / mobiusDenom a x) ^ D := by
  have hQ1 : (mobiusAddOrthMat a x).det = 1 := by
    let g : ℝ → ℝ := fun t => (mobiusAddOrthMat (t • a) x).det
    have hta_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, vecNormSq (t • a) < 1 := by
      intro t ht
      rw [vecNormSq_smul]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [vecNormSq_nonneg' a]
    have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      set α := vecNormSq a
      set ξ := vecNormSq x
      set γ := vecDot a x
      have hentry : ∀ i j : Fin D, ContinuousOn (fun t : ℝ => mobiusAddOrthMat (t • a) x i j)
          (Set.Icc (0 : ℝ) 1) := by
        intro i j
        have heq : (fun t : ℝ => mobiusAddOrthMat (t • a) x i j) =
            fun t : ℝ =>
              (if i = j then (1 : ℝ) else 0) +
                (2 / (1 + 2 * (t * γ) + t ^ 2 * α * ξ)) *
                  (((1 + 2 * (t * γ)) * x j - ξ * (t * a j)) * (t * a i) -
                    (t * a j + t ^ 2 * α * x j) * x i) := by
          funext t
          unfold mobiusAddOrthMat mobiusDenom
          simp [Matrix.one_apply, vecDot_smul_left, vecNormSq_smul, α, ξ, γ]
        rw [heq]
        have hΔ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + 2 * (t * γ) + t ^ 2 * α * ξ ≠ 0 := by
          intro t ht
          have hpos := mobiusDenom_pos (hta_lt t ht) hx
          unfold mobiusDenom at hpos
          rw [vecDot_smul_left, vecNormSq_smul] at hpos
          exact hpos.ne'
        have hΔ_cont : ContinuousOn (fun t : ℝ => 1 + 2 * (t * γ) + t ^ 2 * α * ξ)
            (Set.Icc 0 1) := by
          have : Continuous (fun t : ℝ => 1 + 2 * (t * γ) + t ^ 2 * α * ξ) := by fun_prop
          exact this.continuousOn
        have hnum_cont : ContinuousOn
            (fun t : ℝ =>
              ((1 + 2 * (t * γ)) * x j - ξ * (t * a j)) * (t * a i) -
                (t * a j + t ^ 2 * α * x j) * x i) (Set.Icc 0 1) := by
          have : Continuous (fun t : ℝ =>
              ((1 + 2 * (t * γ)) * x j - ξ * (t * a j)) * (t * a i) -
                (t * a j + t ^ 2 * α * x j) * x i) := by fun_prop
          exact this.continuousOn
        exact continuousOn_const.add ((continuousOn_const.div hΔ_cont hΔ_ne).mul hnum_cont)
      have hmat : ContinuousOn (fun t : ℝ => mobiusAddOrthMat (t • a) x) (Set.Icc 0 1) :=
        continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hentry i j
      exact (continuous_id.matrix_det).comp_continuousOn hmat
    have hval_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 ∨ g t = -1 := by
      intro t ht
      have horth := mobiusAddOrthMat_orthogonal (hta_lt t ht) hx
      have h := congrArg Matrix.det horth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      have hsq : g t ^ 2 = 1 := by simpa [g, sq] using h
      exact sq_eq_one_iff.mp hsq
    have hg0 : g 0 = 1 := by
      have hM : mobiusAddOrthMat (0 : Fin D → ℝ) x = 1 := by
        ext i j
        simp [mobiusAddOrthMat, mobiusDenom, vecDot_zero_left, vecNormSq_zero]
      simp [g, hM]
    by_contra hne1
    have hg1 : g 1 = -1 := by
      rcases hval_sq 1 ⟨zero_le_one, le_rfl⟩ with h1 | h1
      · exfalso; apply hne1; simpa [g] using h1
      · exact h1
    have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 1 := by
      have hsub := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
      apply hsub
      rw [hg0, hg1]
      exact ⟨by norm_num, by norm_num⟩
    rcases h0_mem with ⟨t, ht, hgt⟩
    rcases hval_sq t ht with h1 | h1 <;> linarith
  unfold mobiusAddJac
  rw [Matrix.det_smul, Fintype.card_fin, hQ1, mul_one]

theorem conformalMobius_hasFDerivAt {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    HasFDerivAt (conformalMobius a)
      (Matrix.toLin' (conformalMobiusJac a u)).toContinuousLinearMap u := by
  have hfun : conformalMobius a = poincarePhiInv ∘ (mobiusAdd a ∘ poincarePhi) := by
    funext w
    exact conformalMobius_eq_conj ha w
  rw [hfun]
  have hx : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hy : vecNormSq (mobiusAdd a (poincarePhi u)) < 1 := mobiusAdd_normSq_lt_one ha hx
  have h1 := poincarePhi_hasFDerivAt u
  have h2 := mobiusAdd_hasFDerivAt ha hx
  have h3 := poincarePhiInv_hasFDerivAt hy
  have hcomp := h3.comp u (h2.comp u h1)
  convert hcomp using 1
  ext v i
  change (conformalMobiusJac a u *ᵥ v) i =
    (poincarePhiInvJac (mobiusAdd a (poincarePhi u)) *ᵥ
      (mobiusAddJac a (poincarePhi u) *ᵥ (poincarePhiJac u *ᵥ v))) i
  unfold conformalMobiusJac
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem conformalMobiusJac_det {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    (conformalMobiusJac a u).det =
      ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) ^ (((D : ℝ) - 2) / 2) := by
  set x := poincarePhi u
  set y := mobiusAdd a x
  have hx : vecNormSq x < 1 := poincarePhi_normSq_lt_one u
  have hy : vecNormSq y < 1 := mobiusAdd_normSq_lt_one ha hx
  have hΔpos : 0 < mobiusDenom a x := mobiusDenom_pos ha hx.le
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have hu_pos : 0 < 1 + vecNormSq u := by linarith [vecNormSq_nonneg' u]
  have hratio_pos : 0 < (1 - vecNormSq a) / mobiusDenom a x := div_pos h1ma_pos hΔpos
  have h1my : 1 - vecNormSq y = ((1 - vecNormSq a) / mobiusDenom a x) * (1 + vecNormSq u)⁻¹ := by
    rw [mobiusAdd_one_sub_normSq ha hx.le, poincarePhi_one_sub_normSq u]
    field_simp [hΔpos.ne', hu_pos.ne']
  unfold conformalMobiusJac
  rw [Matrix.det_mul, Matrix.det_mul, poincarePhiInvJac_det hy, mobiusAddJac_det_pos ha hx.le,
    poincarePhiJac_det u]
  change (1 - vecNormSq y) ^ (-((D : ℝ) + 2) / 2) *
      ((1 - vecNormSq a) / mobiusDenom a x) ^ D *
      (1 + vecNormSq u) ^ (-((D : ℝ) + 2) / 2) = _
  rw [h1my, Real.mul_rpow hratio_pos.le (inv_nonneg.mpr hu_pos.le),
    Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le,
    ← Real.rpow_natCast ((1 - vecNormSq a) / mobiusDenom a x) D]
  calc
    ((1 - vecNormSq a) / mobiusDenom a x) ^ (-((D : ℝ) + 2) / 2) *
        (1 + vecNormSq u) ^ (-(-((D : ℝ) + 2) / 2)) *
        ((1 - vecNormSq a) / mobiusDenom a x) ^ (D : ℝ) *
        (1 + vecNormSq u) ^ (-((D : ℝ) + 2) / 2)
        = (((1 - vecNormSq a) / mobiusDenom a x) ^ (-((D : ℝ) + 2) / 2) *
            ((1 - vecNormSq a) / mobiusDenom a x) ^ (D : ℝ)) *
          ((1 + vecNormSq u) ^ (-(-((D : ℝ) + 2) / 2)) *
            (1 + vecNormSq u) ^ (-((D : ℝ) + 2) / 2)) := by ring
    _ = ((1 - vecNormSq a) / mobiusDenom a x) ^ (-((D : ℝ) + 2) / 2 + (D : ℝ)) *
          (1 + vecNormSq u) ^ (-(-((D : ℝ) + 2) / 2) + -((D : ℝ) + 2) / 2) := by
          rw [← Real.rpow_add hratio_pos, ← Real.rpow_add hu_pos]
    _ = ((1 - vecNormSq a) / mobiusDenom a x) ^ (((D : ℝ) - 2) / 2) := by
          rw [neg_add_cancel, Real.rpow_zero, mul_one]
          congr 1
          ring

theorem conformalMobiusJac_abs_det {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    |(conformalMobiusJac a u).det| =
      ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) ^ (((D : ℝ) - 2) / 2) := by
  have hx : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hpos : 0 < (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) :=
    div_pos (sub_pos.mpr ha) (mobiusDenom_pos ha hx.le)
  rw [conformalMobiusJac_det ha u, abs_of_pos (Real.rpow_pos_of_pos hpos _)]

theorem conformalMobiusJac_log_abs_det {D : ℕ} {a : Fin D → ℝ}
    (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    Real.log |(conformalMobiusJac a u).det| = conformalMobiusLogAbsDet a u := by
  have hx : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hΔpos : 0 < mobiusDenom a (poincarePhi u) := mobiusDenom_pos ha hx.le
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have hratio_pos : 0 < (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) :=
    div_pos h1ma_pos hΔpos
  rw [conformalMobiusJac_abs_det ha u, Real.log_rpow hratio_pos,
    Real.log_div h1ma_pos.ne' hΔpos.ne']
  unfold conformalMobiusLogAbsDet
  ring

theorem conformalMobius_dim2_volume_preserving {a : Fin 2 → ℝ}
    (ha : vecNormSq a < 1) (u : Fin 2 → ℝ) :
    conformalMobiusLogAbsDet a u = 0 ∧ |(conformalMobiusJac a u).det| = 1 := by
  constructor
  · unfold conformalMobiusLogAbsDet
    norm_num
  · rw [conformalMobiusJac_abs_det ha u]
    norm_num

theorem conformalMobius_logAbsDet_inv_cancel {D : ℕ} {a : Fin D → ℝ}
    (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobiusLogAbsDet (-a) (conformalMobius a u) + conformalMobiusLogAbsDet a u = 0 := by
  have hx : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hy : vecNormSq (mobiusAdd a (poincarePhi u)) < 1 := mobiusAdd_normSq_lt_one ha hx
  have hΔpos : 0 < mobiusDenom a (poincarePhi u) := mobiusDenom_pos ha hx.le
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha
  have hphi_T : poincarePhi (conformalMobius a u) = mobiusAdd a (poincarePhi u) := by
    rw [conformalMobius_eq_conj ha u, poincarePhi_poincarePhiInv hy]
  have hΔrev : mobiusDenom (-a) (mobiusAdd a (poincarePhi u)) =
      (1 - vecNormSq a) ^ 2 / mobiusDenom a (poincarePhi u) :=
    eq_div_of_mul_eq hΔpos.ne' (mobiusDenom_neg_mobiusAdd_mul ha hx.le)
  unfold conformalMobiusLogAbsDet
  rw [vecNormSq_neg', hphi_T, hΔrev, Real.log_div (pow_ne_zero 2 h1ma_pos.ne') hΔpos.ne',
    Real.log_pow]
  push_cast
  ring

theorem conformalMobius_logAbsDet_uniform_bound {D : ℕ} {a : Fin D → ℝ} {rMax : ℝ}
    (hr0 : 0 ≤ rMax) (hr1 : rMax < 1) (ha : vecNormSq a ≤ rMax ^ 2) (u : Fin D → ℝ) :
    |conformalMobiusLogAbsDet a u| ≤
      (|(D : ℝ) - 2| / 2) * Real.log ((1 + rMax) / (1 - rMax)) := by
  have ha_lt : vecNormSq a < 1 := by nlinarith
  have hx_lt : vecNormSq (poincarePhi u) < 1 := poincarePhi_normSq_lt_one u
  have hΔpos : 0 < mobiusDenom a (poincarePhi u) := mobiusDenom_pos ha_lt hx_lt.le
  have h1ma_pos : 0 < 1 - vecNormSq a := sub_pos.mpr ha_lt
  set r := Real.sqrt (vecNormSq a)
  set s := Real.sqrt (vecNormSq (poincarePhi u))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ rMax := by
    rw [Real.sqrt_le_iff]
    exact ⟨hr0, ha⟩
  have hr_lt : r < 1 := lt_of_le_of_lt hr_le hr1
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hx_lt
  have hbounds := mobiusDenom_bounds a (poincarePhi u)
  have hΔ_lo : (1 - r) ^ 2 ≤ mobiusDenom a (poincarePhi u) := by
    have h1 : 1 - r ≤ 1 - r * s := by nlinarith
    have h2 : (1 - r) ^ 2 ≤ (1 - r * s) ^ 2 := by nlinarith
    exact le_trans h2 hbounds.1
  have hΔ_hi : mobiusDenom a (poincarePhi u) ≤ (1 + r) ^ 2 := by
    have h1 : 1 + r * s ≤ 1 + r := by nlinarith
    have h2 : (1 + r * s) ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    exact le_trans hbounds.2 h2
  have h1ma_eq : 1 - vecNormSq a = (1 - r) * (1 + r) := by
    have hsq : r ^ 2 = vecNormSq a := Real.sq_sqrt (vecNormSq_nonneg' a)
    nlinarith
  have hratio_hi : (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) ≤ (1 + rMax) / (1 - rMax) := by
    have h1 : (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) ≤ (1 + r) / (1 - r) := by
      rw [h1ma_eq, div_le_div_iff₀ hΔpos (sub_pos.mpr hr_lt)]
      nlinarith
    have h2 : (1 + r) / (1 - r) ≤ (1 + rMax) / (1 - rMax) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr_lt) (sub_pos.mpr hr1)]
      nlinarith
    exact le_trans h1 h2
  have hratio_lo : (1 - rMax) / (1 + rMax) ≤ (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) := by
    have h1 : (1 - rMax) / (1 + rMax) ≤ (1 - r) / (1 + r) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h2 : (1 - r) / (1 + r) ≤ (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) := by
      rw [h1ma_eq, div_le_div_iff₀ (by linarith) hΔpos]
      nlinarith
    exact le_trans h1 h2
  have hratio_pos : 0 < (1 - vecNormSq a) / mobiusDenom a (poincarePhi u) :=
    div_pos h1ma_pos hΔpos
  have hlog_hi : Real.log ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) ≤
      Real.log ((1 + rMax) / (1 - rMax)) :=
    Real.log_le_log hratio_pos hratio_hi
  have hlog_lo : -Real.log ((1 + rMax) / (1 - rMax)) ≤
      Real.log ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) := by
    have hinv : -Real.log ((1 + rMax) / (1 - rMax)) = Real.log ((1 - rMax) / (1 + rMax)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    exact Real.log_le_log (div_pos (sub_pos.mpr hr1) (by linarith)) hratio_lo
  have hlog_abs : |Real.log (1 - vecNormSq a) - Real.log (mobiusDenom a (poincarePhi u))| ≤
      Real.log ((1 + rMax) / (1 - rMax)) := by
    rw [← Real.log_div h1ma_pos.ne' hΔpos.ne', abs_le]
    exact ⟨hlog_lo, hlog_hi⟩
  unfold conformalMobiusLogAbsDet
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hlog_abs (div_nonneg (abs_nonneg _) (by norm_num))

theorem conformalMobiusBallVec_normSq_lt {D : ℕ} {rMax : ℝ}
    (hr0 : 0 < rMax) (hr1 : rMax < 1) (w : Fin D → ℝ) :
    vecNormSq (conformalMobiusBallVec rMax w) < rMax ^ 2 ∧
      vecNormSq (conformalMobiusBallVec rMax w) < 1 := by
  have hpos : 0 < 1 + vecNormSq w := by linarith [vecNormSq_nonneg' w]
  have hnorm : vecNormSq (conformalMobiusBallVec rMax w) =
      rMax ^ 2 * (vecNormSq w / (1 + vecNormSq w)) := by
    unfold conformalMobiusBallVec
    rw [vecNormSq_smul, div_pow, Real.sq_sqrt hpos.le]
    ring
  have hfrac : vecNormSq w / (1 + vecNormSq w) < 1 := by
    rw [div_lt_one hpos]
    linarith
  have hlt1 : vecNormSq (conformalMobiusBallVec rMax w) < rMax ^ 2 := by
    rw [hnorm]
    nlinarith [sq_pos_of_pos hr0]
  exact ⟨hlt1, lt_trans hlt1 (by nlinarith)⟩

/-! ### 1.5 Exact Change of Variables, Pushforward Density Normalization & `SoundRewrite` -/

theorem conformalMobius_change_of_variables {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (g : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin D → ℝ, g v ∂volume =
      ∫⁻ u : Fin D → ℝ, ENNReal.ofReal |(conformalMobiusJac a u).det| *
        g (conformalMobius a u) ∂volume := by
  have himg : conformalMobius a '' (Set.univ : Set (Fin D → ℝ)) = Set.univ := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨conformalMobius (-a) v, conformalMobius_right_inv ha v⟩
  have hinj : Set.InjOn (conformalMobius a) Set.univ := by
    intro u₁ _ u₂ _ h
    calc
      u₁ = conformalMobius (-a) (conformalMobius a u₁) := (conformalMobius_left_inv ha u₁).symm
      _ = conformalMobius (-a) (conformalMobius a u₂) := by rw [h]
      _ = u₂ := conformalMobius_left_inv ha u₂
  have hf' : ∀ u ∈ (Set.univ : Set (Fin D → ℝ)),
      HasFDerivWithinAt (conformalMobius a)
        (Matrix.toLin' (conformalMobiusJac a u)).toContinuousLinearMap Set.univ u :=
    fun u _ => (conformalMobius_hasFDerivAt ha u).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin D → ℝ))) MeasurableSet.univ hf' hinj g
  rw [himg, Measure.restrict_univ] at hcov
  simpa only [toLin'_clm_det] using hcov

theorem conformalMobius_pushforward_density_norm {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (p : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin D → ℝ,
        p (conformalMobius (-a) v) * ENNReal.ofReal |(conformalMobiusJac (-a) v).det| ∂volume =
      ∫⁻ u : Fin D → ℝ, p u ∂volume := by
  have hneg : vecNormSq (-a) < 1 := by rwa [vecNormSq_neg']
  have hcov := conformalMobius_change_of_variables hneg p
  rw [hcov]
  refine lintegral_congr fun v => mul_comm _ _

theorem conformalMobius_soundRewrite {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (target : (Fin D → ℝ) → ℝ≥0∞) (_htarget : Measurable target) :
    SoundRewrite
      ((volume : Measure (Fin D → ℝ)).withDensity target)
      ((volume : Measure (Fin D → ℝ)).withDensity
        (fun u => target (conformalMobius a u) *
          ENNReal.ofReal |(conformalMobiusJac a u).det|))
      (ProbabilityTheory.Kernel.deterministic (conformalMobius a)
        (continuous_iff_continuousAt.mpr fun u =>
          (conformalMobius_hasFDerivAt ha u).continuousAt).measurable) := by
  have hmeas : Measurable (conformalMobius a) :=
    (continuous_iff_continuousAt.mpr fun u =>
      (conformalMobius_hasFDerivAt ha u).continuousAt).measurable
  refine SoundRewrite.ofDeterministic (conformalMobius a) hmeas ?_
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hcov := conformalMobius_change_of_variables ha (s.indicator target)
  rw [hcov]
  refine lintegral_congr fun u => ?_
  by_cases hu : conformalMobius a u ∈ s
  · have hu' : u ∈ conformalMobius a ⁻¹' s := hu
    rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu, mul_comm]
  · have hu' : u ∉ conformalMobius a ⁻¹' s := hu
    rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]

/-! ## Part 2: Stereographic `Spin+(D, 1)` Conformal MAMS (`H2b`, Yang et al.) -/

/-! ### 2.1 Stereographic Bijection `ℝ^D ↔ S^D \ {N}` & Conformal Metric -/

/-- Inverse stereographic projection `Π⁻¹_{μ, R} : ℝ^D → S^D \ {N}` represented in
`(Fin D → ℝ) × ℝ` as `(s_head, s_last)`. -/
def stereoInv {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (x : Fin D → ℝ) : (Fin D → ℝ) × ℝ :=
  let z : Fin D → ℝ := fun i => (x i - mu i) / R
  let d := 1 + vecNormSq z
  (fun i => 2 * z i / d, (vecNormSq z - 1) / d)

/-- Forward stereographic projection `Π_{μ, R} : S^D \ {N} → ℝ^D`. -/
def stereoFwd {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (s : (Fin D → ℝ) × ℝ) : Fin D → ℝ :=
  fun i => mu i + R * (s.1 i / (1 - s.2))

/-- Exact Fréchet derivative of `stereoInv mu R` at `x`. -/
def stereoInvFDeriv {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (x : Fin D → ℝ) :
    (Fin D → ℝ) →L[ℝ] ((Fin D → ℝ) × ℝ) :=
  let z : Fin D → ℝ := fun i => (x i - mu i) / R
  let d := 1 + vecNormSq z
  let headCLM : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (2 / (R * d)) • coordProj i -
        (4 * z i / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)
  let lastCLM : (Fin D → ℝ) →L[ℝ] ℝ :=
    (4 / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)
  headCLM.prod lastCLM

/-- Stereographic pushforward log-density relation on `S^D \ {N}`:
`log π_S(s) = log π(Π(s)) + D log R - D log(1 - s_last)`. -/
def stereoPushforwardLogDensity {D : ℕ} (logPi : (Fin D → ℝ) → ℝ)
    (mu : Fin D → ℝ) (R : ℝ) (s : (Fin D → ℝ) × ℝ) : ℝ :=
  logPi (stereoFwd mu R s) + (D : ℝ) * Real.log R - (D : ℝ) * Real.log (1 - s.2)

theorem stereoInv_unit_sphere {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (_hR : R ≠ 0) (x : Fin D → ℝ) :
    vecNormSq (stereoInv mu R x).1 + (stereoInv mu R x).2 ^ 2 = 1 := by
  set z : Fin D → ℝ := fun i => (x i - mu i) / R
  set d := 1 + vecNormSq z
  have hd_pos : 0 < d := by linarith [vecNormSq_nonneg' z]
  have hhead : vecNormSq (stereoInv mu R x).1 = 4 * vecNormSq z / d ^ 2 := by
    have hfun : (stereoInv mu R x).1 = (2 / d) • z := by
      funext i
      change 2 * z i / d = (2 / d) * z i
      ring
    rw [hfun, vecNormSq_smul, div_pow]
    ring
  rw [hhead]
  change 4 * vecNormSq z / d ^ 2 + ((vecNormSq z - 1) / d) ^ 2 = 1
  field_simp [hd_pos.ne']
  dsimp only [d]
  ring

theorem stereoInv_one_sub_last {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (_hR : R ≠ 0) (x : Fin D → ℝ) :
    1 - (stereoInv mu R x).2 = 2 / (1 + vecNormSq (fun i => (x i - mu i) / R)) := by
  set z : Fin D → ℝ := fun i => (x i - mu i) / R
  have hd_pos : 0 < 1 + vecNormSq z := by linarith [vecNormSq_nonneg' z]
  change 1 - (vecNormSq z - 1) / (1 + vecNormSq z) = 2 / (1 + vecNormSq z)
  field_simp [hd_pos.ne']
  ring

theorem stereoInv_last_lt_one {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    (stereoInv mu R x).2 < 1 := by
  have h := stereoInv_one_sub_last mu hR x
  have hpos : 0 < 2 / (1 + vecNormSq (fun i => (x i - mu i) / R)) :=
    div_pos (by norm_num) (by linarith [vecNormSq_nonneg' (fun i => (x i - mu i) / R)])
  linarith

theorem stereoFwd_stereoInv {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    stereoFwd mu R (stereoInv mu R x) = x := by
  set z : Fin D → ℝ := fun i => (x i - mu i) / R
  have hd_pos : 0 < 1 + vecNormSq z := by linarith [vecNormSq_nonneg' z]
  funext i
  unfold stereoFwd
  rw [stereoInv_one_sub_last mu hR x]
  change mu i + R * (2 * z i / (1 + vecNormSq z) / (2 / (1 + vecNormSq z))) = x i
  have hcancel : 2 * z i / (1 + vecNormSq z) / (2 / (1 + vecNormSq z)) = z i := by
    field_simp [hd_pos.ne']
  rw [hcancel]
  dsimp only [z]
  field_simp [hR]
  ring

theorem stereoInv_stereoFwd {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0)
    {s : (Fin D → ℝ) × ℝ} (hs_norm : vecNormSq s.1 + s.2 ^ 2 = 1) (hs_lt : s.2 < 1) :
    stereoInv mu R (stereoFwd mu R s) = s := by
  have h1ms : 0 < 1 - s.2 := sub_pos.mpr hs_lt
  have hz : (fun i => (stereoFwd mu R s i - mu i) / R) = (1 - s.2)⁻¹ • s.1 := by
    funext i
    simp only [stereoFwd, Pi.smul_apply, smul_eq_mul]
    field_simp [hR, h1ms.ne']
    ring
  have hz_norm : vecNormSq (fun i => (stereoFwd mu R s i - mu i) / R) =
      (1 + s.2) / (1 - s.2) := by
    rw [hz, vecNormSq_smul]
    have hs1 : vecNormSq s.1 = 1 - s.2 ^ 2 := by linarith
    rw [hs1]
    field_simp [h1ms.ne']
    ring
  have hd : 1 + vecNormSq (fun i => (stereoFwd mu R s i - mu i) / R) = 2 / (1 - s.2) := by
    rw [hz_norm]
    field_simp [h1ms.ne']
    ring
  rcases s with ⟨sh, sl⟩
  apply Prod.ext
  · funext i
    change 2 * ((stereoFwd mu R (sh, sl) i - mu i) / R) /
        (1 + vecNormSq (fun j => (stereoFwd mu R (sh, sl) j - mu j) / R)) = sh i
    rw [hd]
    have hzi : (stereoFwd mu R (sh, sl) i - mu i) / R = sh i / (1 - sl) := by
      have := congrFun hz i
      simpa [div_eq_inv_mul] using this
    rw [hzi]
    field_simp [h1ms.ne']
  · change (vecNormSq (fun j => (stereoFwd mu R (sh, sl) j - mu j) / R) - 1) /
        (1 + vecNormSq (fun j => (stereoFwd mu R (sh, sl) j - mu j) / R)) = sl
    rw [hz_norm]
    field_simp [h1ms.ne']
    ring

theorem stereoInv_hasFDerivAt {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    HasFDerivAt (stereoInv mu R) (stereoInvFDeriv mu R x) x := by
  set z : Fin D → ℝ := fun i => (x i - mu i) / R
  set d := 1 + vecNormSq z
  have hd_pos : 0 < d := by linarith [vecNormSq_nonneg' z]
  have hz_deriv : ∀ i : Fin D, HasFDerivAt (fun y : Fin D → ℝ => (y i - mu i) / R)
      (R⁻¹ • coordProj i) x := by
    intro i
    have hsub : HasFDerivAt (fun y : Fin D → ℝ => y i - mu i) (coordProj i) x :=
      (hasFDerivAt_apply i x).sub_const (mu i)
    have h1 : HasFDerivAt (fun y : Fin D → ℝ => R⁻¹ * (y i - mu i)) (R⁻¹ • coordProj i) x :=
      hsub.const_mul R⁻¹
    have hfun : (fun y : Fin D → ℝ => R⁻¹ * (y i - mu i)) =
        (fun y : Fin D → ℝ => (y i - mu i) / R) := by
      funext y; rw [div_eq_inv_mul]
    rwa [hfun] at h1
  have hznorm_deriv : HasFDerivAt (fun y : Fin D → ℝ => vecNormSq (fun i => (y i - mu i) / R))
      ((2 / R) • (∑ j : Fin D, z j • coordProj j)) x := by
    unfold vecNormSq vecDot
    have hsum : HasFDerivAt
        (fun y : Fin D → ℝ => ∑ j : Fin D, ((y j - mu j) / R) * ((y j - mu j) / R))
        (∑ j : Fin D, ((2 * z j / R) • coordProj j)) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hmul := (hz_deriv j).mul (hz_deriv j)
      convert hmul using 1
      ext v
      simp [coordProj, z]
      ring
    convert hsum using 1
    ext v
    have hdot : (∑ j : Fin D, (2 * z j / R) • coordProj j) v =
        (2 / R) * vecDot z v := by
      rw [sum_proj_apply]
      unfold vecDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hdotz : ∑ j : Fin D, z j * v j = vecDot z v := rfl
    rw [hdot]
    simp [coordProj, hdotz]
  have hd_deriv : HasFDerivAt (fun y : Fin D → ℝ => 1 + vecNormSq (fun i => (y i - mu i) / R))
      ((2 / R) • (∑ j : Fin D, z j • coordProj j)) x :=
    hznorm_deriv.const_add 1
  have hhead : HasFDerivAt (fun y => (stereoInv mu R y).1)
      (ContinuousLinearMap.pi fun i =>
        (2 / (R * d)) • coordProj i -
          (4 * z i / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hnum : HasFDerivAt (fun y : Fin D → ℝ => 2 * ((y i - mu i) / R))
        ((2 : ℝ) • (R⁻¹ • coordProj i)) x :=
      (hz_deriv i).const_mul 2
    have hdiv : HasFDerivAt (fun y : Fin D → ℝ => (stereoInv mu R y).1 i)
        ((d ^ 2)⁻¹ • (d • ((2 : ℝ) • (R⁻¹ • coordProj i)) -
          (2 * z i) • ((2 / R) • (∑ j : Fin D, z j • coordProj j)))) x :=
      hasFDerivAt_div' hnum hd_deriv hd_pos.ne'
    convert hdiv using 1
    ext v
    have hdotz : ∑ j : Fin D, z j * v j = vecDot z v := rfl
    simp [coordProj, hdotz]
    field_simp [hR, hd_pos.ne']
    ring
  have hlast : HasFDerivAt (fun y => (stereoInv mu R y).2)
      ((4 / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) x := by
    have hnum : HasFDerivAt (fun y : Fin D → ℝ => vecNormSq (fun i => (y i - mu i) / R) - 1)
        ((2 / R) • (∑ j : Fin D, z j • coordProj j)) x :=
      hznorm_deriv.sub_const 1
    have hdiv : HasFDerivAt (fun y : Fin D → ℝ => (stereoInv mu R y).2)
        ((d ^ 2)⁻¹ • (d • ((2 / R) • (∑ j : Fin D, z j • coordProj j)) -
          (vecNormSq z - 1) • ((2 / R) • (∑ j : Fin D, z j • coordProj j)))) x :=
      hasFDerivAt_div' hnum hd_deriv hd_pos.ne'
    convert hdiv using 1
    ext v
    have hdotz : ∑ j : Fin D, z j * v j = vecDot z v := rfl
    simp [coordProj, hdotz]
    field_simp [hR, hd_pos.ne']
    dsimp only [d]
    ring
  exact hhead.prodMk hlast

theorem stereoInv_conformal_metric {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0)
    (x v w : Fin D → ℝ) :
    vecDot (stereoInvFDeriv mu R x v).1 (stereoInvFDeriv mu R x w).1 +
        (stereoInvFDeriv mu R x v).2 * (stereoInvFDeriv mu R x w).2 =
      ((1 - (stereoInv mu R x).2) / R) ^ 2 * vecDot v w := by
  set z : Fin D → ℝ := fun i => (x i - mu i) / R
  set d := 1 + vecNormSq z
  have hd_pos : 0 < d := by linarith [vecNormSq_nonneg' z]
  have h1ms : 1 - (stereoInv mu R x).2 = 2 / d := stereoInv_one_sub_last mu hR x
  have hhead_v : (stereoInvFDeriv mu R x v).1 =
      (2 / (R * d)) • v + (-(4 * vecDot z v / (R * d ^ 2))) • z := by
    funext i
    change ((2 / (R * d)) • coordProj i -
        (4 * z i / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) v =
      (2 / (R * d)) * v i + (-(4 * vecDot z v / (R * d ^ 2))) * z i
    have hdotz : ∑ j : Fin D, z j * v j = vecDot z v := rfl
    simp [coordProj, hdotz]
    ring
  have hhead_w : (stereoInvFDeriv mu R x w).1 =
      (2 / (R * d)) • w + (-(4 * vecDot z w / (R * d ^ 2))) • z := by
    funext i
    change ((2 / (R * d)) • coordProj i -
        (4 * z i / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) w =
      (2 / (R * d)) * w i + (-(4 * vecDot z w / (R * d ^ 2))) * z i
    have hdotz : ∑ j : Fin D, z j * w j = vecDot z w := rfl
    simp [coordProj, hdotz]
    ring
  have hlast_v : (stereoInvFDeriv mu R x v).2 = 4 / (R * d ^ 2) * vecDot z v := by
    change ((4 / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) v =
      4 / (R * d ^ 2) * vecDot z v
    have hdotz : ∑ j : Fin D, z j * v j = vecDot z v := rfl
    simp [coordProj, hdotz]
  have hlast_w : (stereoInvFDeriv mu R x w).2 = 4 / (R * d ^ 2) * vecDot z w := by
    change ((4 / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)) w =
      4 / (R * d ^ 2) * vecDot z w
    have hdotz : ∑ j : Fin D, z j * w j = vecDot z w := rfl
    simp [coordProj, hdotz]
  rw [hhead_v, hhead_w, hlast_v, hlast_w, h1ms,
    vecDot_add_left, vecDot_add_right, vecDot_add_right,
    vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
    vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
    vecDot_comm' v z]
  change 2 / (R * d) * (2 / (R * d) * vecDot v w) +
      2 / (R * d) * (-(4 * vecDot z w / (R * d ^ 2)) * vecDot z v) +
      (-(4 * vecDot z v / (R * d ^ 2)) * (2 / (R * d) * vecDot z w) +
        -(4 * vecDot z v / (R * d ^ 2)) * (-(4 * vecDot z w / (R * d ^ 2)) * vecNormSq z)) +
      4 / (R * d ^ 2) * vecDot z v * (4 / (R * d ^ 2) * vecDot z w) =
    (2 / d / R) ^ 2 * vecDot v w
  field_simp [hR, hd_pos.ne']
  dsimp only [d]
  ring

theorem stereoInv_jacobian_factor_eq {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : 0 < R) (x : Fin D → ℝ) :
    (2 / (1 + vecNormSq (fun i => (x i - mu i) / R))) ^ D = (1 - (stereoInv mu R x).2) ^ D := by
  rw [stereoInv_one_sub_last mu hR.ne']

theorem stereoPushforwardLogDensity_eq {D : ℕ} (logPi : (Fin D → ℝ) → ℝ)
    (mu : Fin D → ℝ) {R : ℝ} (hR : 0 < R) (x : Fin D → ℝ) :
    stereoPushforwardLogDensity logPi mu R (stereoInv mu R x) =
      logPi x + (D : ℝ) * Real.log R +
        (D : ℝ) * Real.log (1 + vecNormSq (fun i => (x i - mu i) / R)) -
        (D : ℝ) * Real.log 2 := by
  have hd_pos : 0 < 1 + vecNormSq (fun i => (x i - mu i) / R) := by
    linarith [vecNormSq_nonneg' (fun i => (x i - mu i) / R)]
  unfold stereoPushforwardLogDensity
  rw [stereoFwd_stereoInv mu hR.ne' x, stereoInv_one_sub_last mu hR.ne' x,
    Real.log_div (by norm_num) hd_pos.ne']
  ring

/-! ### 2.2 Exact North-Pole (`ν ≥ D`) Student-t Integrability & Boundedness Threshold -/

/-- `D`-dimensional Student-`t_ν` radial density profile `(1 + ‖z‖² / ν)^(-(ν + D) / 2)`. -/
def studentTRadial {D : ℕ} (nu : ℝ) (z : Fin D → ℝ) : ℝ :=
  (1 + vecNormSq z / nu) ^ (-(nu + (D : ℝ)) / 2)

/-- Exact stereographic pushforward density profile on `S^D \ {N}` as a function of the
North-Pole height `t = 1 - s_last ∈ (0, 2]`:
`2^D * ν^((ν + D) / 2) * t^((ν - D) / 2) / (ν t + 2 - t)^((ν + D) / 2)`. -/
def stereoStudentTProfile (D : ℕ) (nu t : ℝ) : ℝ :=
  (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
    (t ^ ((nu - (D : ℝ)) / 2) / (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))

theorem stereo_studentT_pushforward_eq {D : ℕ} (mu : Fin D → ℝ) {R nu : ℝ}
    (hnu : 0 < nu) (hR : 0 < R) (x : Fin D → ℝ) :
    let z : Fin D → ℝ := fun i => (x i - mu i) / R
    let t := 1 - (stereoInv mu R x).2
    studentTRadial nu z * (2 / t) ^ D = stereoStudentTProfile D nu t := by
  intro z t
  have hd_pos : 0 < 1 + vecNormSq z := by linarith [vecNormSq_nonneg' z]
  have ht_eq : t = 2 / (1 + vecNormSq z) := stereoInv_one_sub_last mu hR.ne' x
  have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos (by norm_num) hd_pos
  have hz_sq : vecNormSq z = (2 - t) / t := by
    rw [ht_eq]
    field_simp [hd_pos.ne']
    ring
  have hden_pos : 0 < nu * t + 2 - t := by
    have hle : t ≤ 2 := by
      rw [ht_eq, div_le_iff₀ hd_pos]
      linarith [vecNormSq_nonneg' z]
    nlinarith
  have hbase : 1 + vecNormSq z / nu = (nu * t + 2 - t) / (nu * t) := by
    rw [hz_sq]
    field_simp [hnu.ne', ht_pos.ne']
    ring
  have h2t : (2 / t) ^ D = (2 : ℝ) ^ D * t ^ (-(D : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  unfold studentTRadial stereoStudentTProfile
  rw [hbase, h2t, Real.div_rpow hden_pos.le (mul_pos hnu ht_pos).le,
    Real.mul_rpow hnu.le ht_pos.le]
  have hexp_neg : -(nu + (D : ℝ)) / 2 = -((nu + (D : ℝ)) / 2) := by ring
  rw [hexp_neg, Real.rpow_neg hden_pos.le, Real.rpow_neg hnu.le, Real.rpow_neg ht_pos.le]
  have hpow_t : t ^ ((nu + (D : ℝ)) / 2) * t ^ (-(D : ℝ)) = t ^ ((nu - (D : ℝ)) / 2) := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    ring
  rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
  calc
    ((nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))⁻¹ *
        (nu ^ ((nu + (D : ℝ)) / 2) * t ^ ((nu + (D : ℝ)) / 2)) *
        ((2 : ℝ) ^ D * t ^ (-(D : ℝ)))
        = (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
          ((t ^ ((nu + (D : ℝ)) / 2) * t ^ (-(D : ℝ))) *
            ((nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))⁻¹) := by ring
    _ = (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
          (t ^ ((nu - (D : ℝ)) / 2) / (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2)) := by
          rw [hpow_t]
          ring

theorem stereoStudentTProfile_uniform_bound (D : ℕ) {nu t : ℝ}
    (hnu : 0 < nu) (hge : (D : ℝ) ≤ nu) (ht0 : 0 < t) (ht2 : t ≤ 2) :
    0 < stereoStudentTProfile D nu t ∧
      stereoStudentTProfile D nu t ≤ (max 1 nu) ^ ((nu + (D : ℝ)) / 2) := by
  have hden_lb : 2 * min 1 nu ≤ nu * t + 2 - t := by
    have h1 : min 1 nu ≤ nu := min_le_right 1 nu
    have h2 : min 1 nu ≤ 1 := min_le_left 1 nu
    nlinarith
  have hmin_pos : 0 < min 1 nu := lt_min zero_lt_one hnu
  have hden_pos : 0 < nu * t + 2 - t := by linarith
  have hexp1 : 0 ≤ (nu - (D : ℝ)) / 2 := by linarith
  have hexp2 : 0 ≤ (nu + (D : ℝ)) / 2 := by positivity
  constructor
  · unfold stereoStudentTProfile
    positivity
  · unfold stereoStudentTProfile
    have ht_le : t ^ ((nu - (D : ℝ)) / 2) ≤ (2 : ℝ) ^ ((nu - (D : ℝ)) / 2) :=
      Real.rpow_le_rpow ht0.le ht2 hexp1
    have hden_pow : (2 * min 1 nu) ^ ((nu + (D : ℝ)) / 2) ≤
        (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2) :=
      Real.rpow_le_rpow (by positivity) hden_lb hexp2
    have hfrac_le : t ^ ((nu - (D : ℝ)) / 2) / (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2) ≤
        (2 : ℝ) ^ ((nu - (D : ℝ)) / 2) / (2 * min 1 nu) ^ ((nu + (D : ℝ)) / 2) :=
      div_le_div₀ (by positivity) ht_le (Real.rpow_pos_of_pos (by positivity) _) hden_pow
    have hstep : (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
        (t ^ ((nu - (D : ℝ)) / 2) / (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2)) ≤
        (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
          ((2 : ℝ) ^ ((nu - (D : ℝ)) / 2) / (2 * min 1 nu) ^ ((nu + (D : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    refine le_trans hstep (le_of_eq ?_)
    have h2pow : (2 : ℝ) ^ D * (2 : ℝ) ^ ((nu - (D : ℝ)) / 2) =
        (2 : ℝ) ^ ((nu + (D : ℝ)) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hnum_div_min : nu / min 1 nu = max 1 nu := by
      rcases le_total 1 nu with h1 | h1
      · rw [min_eq_left h1, max_eq_right h1, div_one]
      · rw [min_eq_right h1, max_eq_left h1, div_self hnu.ne']
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hmin_pos.le]
    have h2ne : (2 : ℝ) ^ ((nu + (D : ℝ)) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    calc
      (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
          ((2 : ℝ) ^ ((nu - (D : ℝ)) / 2) /
            ((2 : ℝ) ^ ((nu + (D : ℝ)) / 2) * (min 1 nu) ^ ((nu + (D : ℝ)) / 2)))
          = ((2 : ℝ) ^ D * (2 : ℝ) ^ ((nu - (D : ℝ)) / 2)) / (2 : ℝ) ^ ((nu + (D : ℝ)) / 2) *
              (nu ^ ((nu + (D : ℝ)) / 2) / (min 1 nu) ^ ((nu + (D : ℝ)) / 2)) := by ring
      _ = 1 * (nu / min 1 nu) ^ ((nu + (D : ℝ)) / 2) := by
            rw [h2pow, div_self h2ne, ← Real.div_rpow hnu.le hmin_pos.le]
      _ = (max 1 nu) ^ ((nu + (D : ℝ)) / 2) := by rw [one_mul, hnum_div_min]

theorem stereoStudentTProfile_tendsto_zero_of_gt (D : ℕ) {nu : ℝ} (hgt : (D : ℝ) < nu) :
    Tendsto (stereoStudentTProfile D nu) (𝓝[>] 0) (𝓝 0) := by
  have hexp_pos : 0 < (nu - (D : ℝ)) / 2 := by linarith
  have hnum : Tendsto (fun t : ℝ => t ^ ((nu - (D : ℝ)) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => t ^ ((nu - (D : ℝ)) / 2)) :=
      Real.continuous_rpow_const hexp_pos.le
    have h0 : (0 : ℝ) ^ ((nu - (D : ℝ)) / 2) = 0 := Real.zero_rpow hexp_pos.ne'
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_base : Tendsto (fun t : ℝ => nu * t + 2 - t) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (fun t : ℝ => nu * t + 2 - t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ => (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ ((nu + (D : ℝ)) / 2))) :=
    (Real.continuousAt_rpow_const 2 ((nu + (D : ℝ)) / 2) (Or.inl (by norm_num))).tendsto.comp
      hden_base
  have hquot := hnum.div hden (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hmul := (tendsto_const_nhds (x := (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2))).mul hquot
  have hlim : (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
      (0 / (2 : ℝ) ^ ((nu + (D : ℝ)) / 2)) = 0 := by simp
  rw [hlim] at hmul
  exact hmul

theorem stereoStudentTProfile_tendsto_const_of_eq {D : ℕ} (hD : 0 < D) :
    Tendsto (stereoStudentTProfile D (D : ℝ)) (𝓝[>] 0) (𝓝 ((D : ℝ) ^ D)) := by
  have _hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnum : Tendsto (fun t : ℝ => t ^ (((D : ℝ) - (D : ℝ)) / 2)) (𝓝[>] 0) (𝓝 1) := by
    simp only [sub_self, zero_div, Real.rpow_zero]
    exact tendsto_const_nhds
  have hden_base : Tendsto (fun t : ℝ => (D : ℝ) * t + 2 - t) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (fun t : ℝ => (D : ℝ) * t + 2 - t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ => ((D : ℝ) * t + 2 - t) ^ (((D : ℝ) + (D : ℝ)) / 2))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (((D : ℝ) + (D : ℝ)) / 2))) :=
    (Real.continuousAt_rpow_const 2 (((D : ℝ) + (D : ℝ)) / 2)
      (Or.inl (by norm_num))).tendsto.comp hden_base
  have hquot := hnum.div hden (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hmul := (tendsto_const_nhds (x := (2 : ℝ) ^ D * (D : ℝ) ^ (((D : ℝ) + (D : ℝ)) / 2))).mul
    hquot
  have hlim : (2 : ℝ) ^ D * (D : ℝ) ^ (((D : ℝ) + (D : ℝ)) / 2) *
      (1 / (2 : ℝ) ^ (((D : ℝ) + (D : ℝ)) / 2)) = (D : ℝ) ^ D := by
    have hhalf : ((D : ℝ) + (D : ℝ)) / 2 = (D : ℝ) := by ring
    rw [hhalf, Real.rpow_natCast, Real.rpow_natCast]
    have h2ne : (2 : ℝ) ^ D ≠ 0 := pow_ne_zero D (by norm_num)
    field_simp [h2ne]
  rw [hlim] at hmul
  exact hmul

theorem stereoStudentTProfile_tendsto_atTop_of_lt (D : ℕ) {nu : ℝ}
    (hnu : 0 < nu) (hlt : nu < (D : ℝ)) :
    Tendsto (stereoStudentTProfile D nu) (𝓝[>] 0) atTop := by
  set α := ((D : ℝ) - nu) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hpow_zero : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => t ^ α) := Real.continuous_rpow_const hα_pos.le
      have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα_pos.ne'
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos ht α
  have hpow_top : Tendsto (fun t : ℝ => t ^ ((nu - (D : ℝ)) / 2)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ => (t ^ α)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hpow_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hneg : (nu - (D : ℝ)) / 2 = -α := by dsimp [α]; ring
    rw [hneg, Real.rpow_neg (le_of_lt ht)]
  have hden_base : Tendsto (fun t : ℝ => nu * t + 2 - t) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (fun t : ℝ => nu * t + 2 - t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ => (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ ((nu + (D : ℝ)) / 2))) :=
    (Real.continuousAt_rpow_const 2 ((nu + (D : ℝ)) / 2) (Or.inl (by norm_num))).tendsto.comp
      hden_base
  have hc_pos : 0 < (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) /
      (2 : ℝ) ^ ((nu + (D : ℝ)) / 2) := by positivity
  have hfac : Tendsto (fun t : ℝ => (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) /
        (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))
      (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) / (2 : ℝ) ^ ((nu + (D : ℝ)) / 2))) :=
    tendsto_const_nhds.div hden (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hprod := Filter.Tendsto.pos_mul_atTop hc_pos hfac hpow_top
  refine hprod.congr fun t => ?_
  unfold stereoStudentTProfile
  ring

/-! ### 2.3 Exact Great-Circle Geodesic Drift, Rational `Spin+(D, 1)` Kick & Palindromic `MN2` on `T_1 S^D` -/

/-- Unit tangent bundle predicate `(s, v) ∈ T_1 S^{n-1} ⊂ ℝ^n × ℝ^n`:
`‖s‖² = 1`, `‖v‖² = 1`, and `⟨s, v⟩ = 0`. -/
def OnUnitTangentSphere {n : ℕ} (sv : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  vecNormSq sv.1 = 1 ∧ vecNormSq sv.2 = 1 ∧ vecDot sv.1 sv.2 = 0

/-- Exact great-circle geodesic drift `D_h(s, v) = (cos h · s + sin h · v, -sin h · s + cos h · v)`. -/
def geodesicDrift {n : ℕ} (h : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => Real.cos h * sv.1 i + Real.sin h * sv.2 i,
   fun i => -Real.sin h * sv.1 i + Real.cos h * sv.2 i)

/-- Rational `Spin+(D, 1)` spherical Möbius kick denominator `Δ_B(p, u) = 1 + 2⟨p, u⟩ + ‖p‖²`. -/
def sphereMobiusDenom {n : ℕ} (p u : Fin n → ℝ) : ℝ :=
  1 + 2 * vecDot p u + vecNormSq p

/-- Rational `Spin+(D, 1)` spherical Möbius kick on the unit sphere:
`B_p(u) = ((1 - ‖p‖²) u + 2 (1 + ⟨p, u⟩) p) / (1 + 2⟨p, u⟩ + ‖p‖²)`. -/
def sphereMobiusKick {n : ℕ} (p u : Fin n → ℝ) : Fin n → ℝ :=
  let Δ := sphereMobiusDenom p u
  fun i => ((1 - vecNormSq p) * u i + 2 * (1 + vecDot p u) * p i) / Δ

/-- Rapidity-capped force-to-ball parameter `p(f, c) = (tanh(min(‖f‖, c) / 2) / ‖f‖) • f`. -/
def rapidityBallParam {n : ℕ} (f : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  (Real.tanh (min (Real.sqrt (vecNormSq f)) c / 2) / Real.sqrt (vecNormSq f)) • f

/-- Exact spherical conformal log-Jacobian on `T_1 S^D`:
`log J_B(D, u, p) = (D - 1) * log((1 - ‖p‖²) / (1 + 2⟨p, u⟩ + ‖p‖²))`. -/
def sphereMobiusLogJac (D : ℕ) (u p : Fin (D + 1) → ℝ) : ℝ :=
  ((D : ℝ) - 1) * Real.log ((1 - vecNormSq p) / sphereMobiusDenom p u)

/-- Tangent-projected rapidity-capped boost parameter at position `s ∈ S^D`. -/
def sphereKickParam {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (s : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  rapidityBallParam (δ • tangentialProj s (F s)) c

/-- Single tangent-space spherical Möbius kick `(s, v) ↦ (s, B_{p(s)}(v))`. -/
def sphereKick {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) :
    (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) :=
  (sv.1, sphereMobiusKick (sphereKickParam F c δ sv.1) sv.2)

/-- Log-Jacobian of a single tangent-space spherical Möbius kick. -/
def sphereKickLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  sphereMobiusLogJac D sv.2 (sphereKickParam F c δ sv.1)

/-- Palindromic 5-stage `MN2` geodesic step on `T_1 S^D`:
`B(λ h) ∘ D(h / 2) ∘ B((1 - 2 λ) h) ∘ D(h / 2) ∘ B(λ h)`. -/
def sphereMn2Step {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) :
    (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) :=
  sphereKick F c (lam * h)
    (geodesicDrift (h / 2)
      (sphereKick F c ((1 - 2 * lam) * h)
        (geodesicDrift (h / 2)
          (sphereKick F c (lam * h) sv))))

/-- Accumulated log-Jacobian of one palindromic 5-stage `MN2` geodesic step on `T_1 S^D`. -/
def sphereMn2StepLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  let s1 := sphereKick F c (lam * h) sv
  let s2 := geodesicDrift (h / 2) s1
  let s3 := sphereKick F c ((1 - 2 * lam) * h) s2
  let s4 := geodesicDrift (h / 2) s3
  sphereKickLogJac D F c (lam * h) sv +
    sphereKickLogJac D F c ((1 - 2 * lam) * h) s2 +
    sphereKickLogJac D F c (lam * h) s4

/-- `L`-step palindromic `MN2` geodesic rollout on `T_1 S^D`. -/
def sphereMn2Rollout {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) :
    ℕ → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)
  | 0, sv => sv
  | L + 1, sv => sphereMn2Step F c h lam (sphereMn2Rollout F c h lam L sv)

/-- Accumulated log-Jacobian of an `L`-step palindromic `MN2` geodesic rollout on `T_1 S^D`. -/
def sphereMn2RolloutLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) :
    ℕ → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, sv =>
      sphereMn2RolloutLogJac D F c h lam L sv +
        sphereMn2StepLogJac D F c h lam (sphereMn2Rollout F c h lam L sv)

/-- Energy change `ΔH = (U s_L - U s_0) - logJac_L` for an `L`-step spherical `MN2` rollout. -/
def sphereMn2RolloutDeltaH (D : ℕ) (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  (U (sphereMn2Rollout F c h lam L sv).1 - U sv.1) - sphereMn2RolloutLogJac D F c h lam L sv

theorem geodesicDrift_onUnitTangentSphere {n : ℕ} (h : ℝ)
    {sv : (Fin n → ℝ) × (Fin n → ℝ)} (hsv : OnUnitTangentSphere sv) :
    OnUnitTangentSphere (geodesicDrift h sv) := by
  rcases hsv with ⟨hs, hv, hdot⟩
  have h1 : (geodesicDrift h sv).1 = Real.cos h • sv.1 + Real.sin h • sv.2 := rfl
  have h2 : (geodesicDrift h sv).2 = (-Real.sin h) • sv.1 + Real.cos h • sv.2 := rfl
  have hcs := Real.sin_sq_add_cos_sq h
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, vecNormSq_add, vecNormSq_smul, vecNormSq_smul, vecDot_smul_left, vecDot_smul_right,
      hs, hv, hdot]
    linarith
  · rw [h2, vecNormSq_add, vecNormSq_smul, vecNormSq_smul, vecDot_smul_left, vecDot_smul_right,
      hs, hv, hdot]
    linarith
  · rw [h1, h2, vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_comm' sv.2 sv.1]
    change Real.cos h * (-Real.sin h * vecNormSq sv.1) +
        Real.cos h * (Real.cos h * vecDot sv.1 sv.2) +
        (Real.sin h * (-Real.sin h * vecDot sv.1 sv.2) +
          Real.sin h * (Real.cos h * vecNormSq sv.2)) = 0
    rw [hs, hv, hdot]
    ring

theorem geodesicDrift_zero {n : ℕ} (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    geodesicDrift 0 sv = sv := by
  rcases sv with ⟨s, v⟩
  apply Prod.ext <;> funext i <;> simp [geodesicDrift]

theorem geodesicDrift_add {n : ℕ} (h₁ h₂ : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    geodesicDrift h₁ (geodesicDrift h₂ sv) = geodesicDrift (h₁ + h₂) sv := by
  rcases sv with ⟨s, v⟩
  apply Prod.ext <;> funext i <;> simp only [geodesicDrift, Real.cos_add, Real.sin_add] <;> ring

theorem geodesicDrift_reversible {n : ℕ} (h : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    mamsFlip (geodesicDrift h (mamsFlip sv)) = geodesicDrift (-h) sv ∧
      mamsFlip (geodesicDrift h (mamsFlip (geodesicDrift h sv))) = sv := by
  have hconj : ∀ x : (Fin n → ℝ) × (Fin n → ℝ),
      mamsFlip (geodesicDrift h (mamsFlip x)) = geodesicDrift (-h) x := by
    rintro ⟨s, v⟩
    apply Prod.ext <;> funext i <;>
      simp only [mamsFlip, geodesicDrift, Pi.neg_apply, Real.cos_neg, Real.sin_neg] <;> ring
  refine ⟨hconj sv, ?_⟩
  rw [hconj (geodesicDrift h sv), geodesicDrift_add, neg_add_cancel, geodesicDrift_zero]

theorem sphereMobiusDenom_pos {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    0 < sphereMobiusDenom p u := by
  have hcs := vecDot_cauchy_schwarz p u
  rw [hu, Real.sqrt_one, mul_one] at hcs
  have habs := abs_le.mp hcs
  have hsp : Real.sqrt (vecNormSq p) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hp
  have hsq : Real.sqrt (vecNormSq p) ^ 2 = vecNormSq p := Real.sq_sqrt (vecNormSq_nonneg' p)
  unfold sphereMobiusDenom
  nlinarith [sq_pos_of_pos (sub_pos.mpr hsp)]

theorem sphereMobiusKick_unit_norm {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    vecNormSq (sphereMobiusKick p u) = 1 := by
  have hΔpos : 0 < sphereMobiusDenom p u := sphereMobiusDenom_pos hp hu
  set Δ := sphereMobiusDenom p u
  have hfun : sphereMobiusKick p u =
      Δ⁻¹ • ((1 - vecNormSq p) • u + (2 * (1 + vecDot p u)) • p) := by
    funext i
    simp [sphereMobiusKick, Δ, div_eq_inv_mul]
  rw [hfun, vecNormSq_smul, vecNormSq_add, vecNormSq_smul, vecNormSq_smul,
    vecDot_smul_left, vecDot_smul_right, vecDot_comm' u p, hu]
  have hΔne : Δ ≠ 0 := hΔpos.ne'
  field_simp [hΔne]
  dsimp only [Δ, sphereMobiusDenom]
  ring

theorem sphereMobiusKick_orthogonal {n : ℕ} {p u s : Fin n → ℝ}
    (_hp : vecNormSq p < 1) (_hu : vecNormSq u = 1)
    (hus : vecDot u s = 0) (hps : vecDot p s = 0) :
    vecDot (sphereMobiusKick p u) s = 0 := by
  set Δ := sphereMobiusDenom p u
  have hfun : sphereMobiusKick p u =
      Δ⁻¹ • ((1 - vecNormSq p) • u + (2 * (1 + vecDot p u)) • p) := by
    funext i
    simp [sphereMobiusKick, Δ, div_eq_inv_mul]
  rw [hfun, vecDot_smul_left, vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hus, hps]
  ring

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  have h := Real.cosh_sq_sub_sinh_sq x
  linarith

theorem rapidityBallParam_normSq_lt_one {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    vecNormSq (rapidityBallParam f c) < 1 := by
  unfold rapidityBallParam
  rw [vecNormSq_smul, div_pow]
  by_cases hf : vecNormSq f = 0
  · simp [hf]
  · have hpos : 0 < vecNormSq f := lt_of_le_of_ne (vecNormSq_nonneg' f) (Ne.symm hf)
    rw [Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hf]
    exact tanh_sq_lt_one _

theorem rapidityBallParam_neg {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    rapidityBallParam (-f) c = -rapidityBallParam f c := by
  unfold rapidityBallParam
  rw [vecNormSq_neg', smul_neg]

private lemma vecDot_p_sphereMobiusKick {n : ℕ} (p u : Fin n → ℝ) :
    vecDot p (sphereMobiusKick p u) =
      (vecDot p u + 2 * vecNormSq p + vecNormSq p * vecDot p u) / sphereMobiusDenom p u := by
  set Δ := sphereMobiusDenom p u
  have hfun : sphereMobiusKick p u =
      Δ⁻¹ • ((1 - vecNormSq p) • u + (2 * (1 + vecDot p u)) • p) := by
    funext i
    simp [sphereMobiusKick, Δ, div_eq_inv_mul]
  rw [hfun, vecDot_smul_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
  change Δ⁻¹ * ((1 - vecNormSq p) * vecDot p u + 2 * (1 + vecDot p u) * vecNormSq p) = _
  rw [inv_mul_eq_div]
  congr 1
  ring

theorem sphereMobiusDenom_neg_mul {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusDenom (-p) (sphereMobiusKick p u) * sphereMobiusDenom p u =
      (1 - vecNormSq p) ^ 2 := by
  have hΔpos : 0 < sphereMobiusDenom p u := sphereMobiusDenom_pos hp hu
  unfold sphereMobiusDenom
  rw [vecDot_neg_left', vecNormSq_neg', vecDot_p_sphereMobiusKick p u]
  field_simp [hΔpos.ne']
  unfold sphereMobiusDenom
  ring

theorem sphereMobiusKick_inv {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusKick (-p) (sphereMobiusKick p u) = u := by
  have hΔpos : 0 < sphereMobiusDenom p u := sphereMobiusDenom_pos hp hu
  have h1mp_pos : 0 < 1 - vecNormSq p := sub_pos.mpr hp
  have hΔrev : sphereMobiusDenom (-p) (sphereMobiusKick p u) =
      (1 - vecNormSq p) ^ 2 / sphereMobiusDenom p u :=
    eq_div_of_mul_eq hΔpos.ne' (sphereMobiusDenom_neg_mul hp hu)
  set u' := sphereMobiusKick p u
  funext i
  change ((1 - vecNormSq (-p)) * u' i + 2 * (1 + vecDot (-p) u') * (-p) i) /
      sphereMobiusDenom (-p) u' = u i
  have hu'i : u' i = ((1 - vecNormSq p) * u i + 2 * (1 + vecDot p u) * p i) /
      sphereMobiusDenom p u := rfl
  rw [vecNormSq_neg', vecDot_neg_left', vecDot_p_sphereMobiusKick p u, hΔrev, hu'i]
  simp only [Pi.neg_apply]
  field_simp [hΔpos.ne', h1mp_pos.ne']
  unfold sphereMobiusDenom
  ring

theorem sphereMobiusKick_flip_conj {n : ℕ} (p u : Fin n → ℝ) :
    -sphereMobiusKick p (-u) = sphereMobiusKick (-p) u := by
  funext i
  unfold sphereMobiusKick sphereMobiusDenom
  rw [vecDot_neg_right', vecDot_neg_left', vecNormSq_neg']
  simp only [Pi.neg_apply]
  ring

theorem sphereMobiusKick_reversible {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusKick p (-sphereMobiusKick p u) = -u := by
  have h1 : -sphereMobiusKick p (-sphereMobiusKick p u) = u := by
    rw [sphereMobiusKick_flip_conj, sphereMobiusKick_inv hp hu]
  have h2 := congrArg Neg.neg h1
  simpa using h2

theorem sphereMobiusLogJac_rev_neg_param {D : ℕ} {p u : Fin (D + 1) → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusLogJac D (sphereMobiusKick p u) (-p) = -sphereMobiusLogJac D u p := by
  have hΔpos : 0 < sphereMobiusDenom p u := sphereMobiusDenom_pos hp hu
  have h1mp_pos : 0 < 1 - vecNormSq p := sub_pos.mpr hp
  have hΔrev : sphereMobiusDenom (-p) (sphereMobiusKick p u) =
      (1 - vecNormSq p) ^ 2 / sphereMobiusDenom p u :=
    eq_div_of_mul_eq hΔpos.ne' (sphereMobiusDenom_neg_mul hp hu)
  unfold sphereMobiusLogJac
  rw [vecNormSq_neg', hΔrev]
  have hratio : (1 - vecNormSq p) / ((1 - vecNormSq p) ^ 2 / sphereMobiusDenom p u) =
      ((1 - vecNormSq p) / sphereMobiusDenom p u)⁻¹ := by
    field_simp [hΔpos.ne', h1mp_pos.ne']
  rw [hratio, Real.log_inv]
  ring

theorem sphereMobiusLogJac_rev_flip {D : ℕ} {p u : Fin (D + 1) → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusLogJac D (-sphereMobiusKick p u) p = -sphereMobiusLogJac D u p := by
  have hden : sphereMobiusDenom p (-sphereMobiusKick p u) =
      sphereMobiusDenom (-p) (sphereMobiusKick p u) := by
    unfold sphereMobiusDenom
    rw [vecDot_neg_right', vecDot_neg_left', vecNormSq_neg']
  have h := sphereMobiusLogJac_rev_neg_param (D := D) hp hu
  unfold sphereMobiusLogJac at h ⊢
  rw [hden]
  simpa [vecNormSq_neg'] using h

private lemma sphereKickParam_normSq_lt_one {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c δ : ℝ) (s : Fin (D + 1) → ℝ) :
    vecNormSq (sphereKickParam F c δ s) < 1 :=
  rapidityBallParam_normSq_lt_one _ c

private lemma sphereKickParam_orthogonal {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c δ : ℝ) {s : Fin (D + 1) → ℝ}
    (hs : vecNormSq s = 1) :
    vecDot (sphereKickParam F c δ s) s = 0 := by
  unfold sphereKickParam rapidityBallParam
  rw [vecDot_smul_left, vecDot_smul_left, vecDot_comm', tangentialProj_orthogonal s (F s) hs]
  ring

private lemma sphereKick_onUnitTangentSphere {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c δ : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    OnUnitTangentSphere (sphereKick F c δ sv) := by
  rcases hsv with ⟨hs, hv, hdot⟩
  refine ⟨hs, ?_, ?_⟩
  · exact sphereMobiusKick_unit_norm (sphereKickParam_normSq_lt_one F c δ sv.1) hv
  · rw [vecDot_comm']
    exact sphereMobiusKick_orthogonal (sphereKickParam_normSq_lt_one F c δ sv.1) hv
      (by rwa [vecDot_comm']) (sphereKickParam_orthogonal F c δ hs)

private lemma sphereKick_reversible {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c δ : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    mamsFlip (sphereKick F c δ (mamsFlip (sphereKick F c δ sv))) = sv := by
  rcases sv with ⟨s, v⟩
  apply Prod.ext
  · rfl
  · change -sphereMobiusKick (sphereKickParam F c δ s)
      (-sphereMobiusKick (sphereKickParam F c δ s) v) = v
    rw [sphereMobiusKick_reversible (sphereKickParam_normSq_lt_one F c δ s) hsv.2.1, neg_neg]

private lemma sphereKickLogJac_rev {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c δ : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    sphereKickLogJac D F c δ (mamsFlip (sphereKick F c δ sv)) =
      -sphereKickLogJac D F c δ sv := by
  exact sphereMobiusLogJac_rev_flip (sphereKickParam_normSq_lt_one F c δ sv.1) hsv.2.1

theorem sphereMn2Step_onUnitTangentSphere {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    OnUnitTangentSphere (sphereMn2Step F c h lam sv) := by
  unfold sphereMn2Step
  exact sphereKick_onUnitTangentSphere F c (lam * h)
    (geodesicDrift_onUnitTangentSphere (h / 2)
      (sphereKick_onUnitTangentSphere F c ((1 - 2 * lam) * h)
        (geodesicDrift_onUnitTangentSphere (h / 2)
          (sphereKick_onUnitTangentSphere F c (lam * h) hsv))))

theorem sphereMn2Rollout_onUnitTangentSphere {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv → OnUnitTangentSphere (sphereMn2Rollout F c h lam L sv)
  | 0, _, hsv => hsv
  | L + 1, sv, hsv =>
      sphereMn2Step_onUnitTangentSphere F c h lam
        (sphereMn2Rollout_onUnitTangentSphere F c h lam L sv hsv)

private lemma flip_conj_step {n : ℕ}
    {f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {sv : (Fin n → ℝ) × (Fin n → ℝ)}
    (hrev : mamsFlip (f (mamsFlip (f sv))) = sv) :
    f (mamsFlip (f sv)) = mamsFlip sv := by
  calc
    f (mamsFlip (f sv)) = mamsFlip (mamsFlip (f (mamsFlip (f sv)))) := (mamsFlip_involutive _).symm
    _ = mamsFlip sv := by rw [hrev]

theorem sphereMn2Step_reversible {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    mamsFlip (sphereMn2Step F c h lam (mamsFlip (sphereMn2Step F c h lam sv))) = sv := by
  set s1 := sphereKick F c (lam * h) sv
  have hs1 : OnUnitTangentSphere s1 := sphereKick_onUnitTangentSphere F c (lam * h) hsv
  set s2 := geodesicDrift (h / 2) s1
  have hs2 : OnUnitTangentSphere s2 := geodesicDrift_onUnitTangentSphere (h / 2) hs1
  set s3 := sphereKick F c ((1 - 2 * lam) * h) s2
  have hs3 : OnUnitTangentSphere s3 := sphereKick_onUnitTangentSphere F c ((1 - 2 * lam) * h) hs2
  set s4 := geodesicDrift (h / 2) s3
  have hs4 : OnUnitTangentSphere s4 := geodesicDrift_onUnitTangentSphere (h / 2) hs3
  have h1 : sphereKick F c (lam * h) (mamsFlip (sphereKick F c (lam * h) s4)) = mamsFlip s4 :=
    flip_conj_step (sphereKick_reversible F c (lam * h) hs4)
  have h2 : geodesicDrift (h / 2) (mamsFlip s4) = mamsFlip s3 :=
    flip_conj_step (geodesicDrift_reversible (h / 2) s3).2
  have h3 : sphereKick F c ((1 - 2 * lam) * h) (mamsFlip s3) = mamsFlip s2 :=
    flip_conj_step (sphereKick_reversible F c ((1 - 2 * lam) * h) hs2)
  have h4 : geodesicDrift (h / 2) (mamsFlip s2) = mamsFlip s1 :=
    flip_conj_step (geodesicDrift_reversible (h / 2) s1).2
  change mamsFlip (sphereKick F c (lam * h) (geodesicDrift (h / 2)
    (sphereKick F c ((1 - 2 * lam) * h) (geodesicDrift (h / 2)
      (sphereKick F c (lam * h) (mamsFlip (sphereKick F c (lam * h) s4))))))) = sv
  rw [h1, h2, h3, h4]
  exact sphereKick_reversible F c (lam * h) hsv

theorem sphereMn2StepLogJac_rev {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    sphereMn2StepLogJac D F c h lam (mamsFlip (sphereMn2Step F c h lam sv)) =
      -sphereMn2StepLogJac D F c h lam sv := by
  set s1 := sphereKick F c (lam * h) sv
  have hs1 : OnUnitTangentSphere s1 := sphereKick_onUnitTangentSphere F c (lam * h) hsv
  set s2 := geodesicDrift (h / 2) s1
  have hs2 : OnUnitTangentSphere s2 := geodesicDrift_onUnitTangentSphere (h / 2) hs1
  set s3 := sphereKick F c ((1 - 2 * lam) * h) s2
  have hs3 : OnUnitTangentSphere s3 := sphereKick_onUnitTangentSphere F c ((1 - 2 * lam) * h) hs2
  set s4 := geodesicDrift (h / 2) s3
  have hs4 : OnUnitTangentSphere s4 := geodesicDrift_onUnitTangentSphere (h / 2) hs3
  have h1 : sphereKick F c (lam * h) (mamsFlip (sphereKick F c (lam * h) s4)) = mamsFlip s4 :=
    flip_conj_step (sphereKick_reversible F c (lam * h) hs4)
  have h2 : geodesicDrift (h / 2) (mamsFlip s4) = mamsFlip s3 :=
    flip_conj_step (geodesicDrift_reversible (h / 2) s3).2
  have h3 : sphereKick F c ((1 - 2 * lam) * h) (mamsFlip s3) = mamsFlip s2 :=
    flip_conj_step (sphereKick_reversible F c ((1 - 2 * lam) * h) hs2)
  have h4 : geodesicDrift (h / 2) (mamsFlip s2) = mamsFlip s1 :=
    flip_conj_step (geodesicDrift_reversible (h / 2) s1).2
  unfold sphereMn2StepLogJac sphereMn2Step
  change sphereKickLogJac D F c (lam * h) (mamsFlip (sphereKick F c (lam * h) s4)) +
      sphereKickLogJac D F c ((1 - 2 * lam) * h)
        (geodesicDrift (h / 2) (sphereKick F c (lam * h)
          (mamsFlip (sphereKick F c (lam * h) s4)))) +
      sphereKickLogJac D F c (lam * h)
        (geodesicDrift (h / 2) (sphereKick F c ((1 - 2 * lam) * h)
          (geodesicDrift (h / 2) (sphereKick F c (lam * h)
            (mamsFlip (sphereKick F c (lam * h) s4)))))) =
    -(sphereKickLogJac D F c (lam * h) sv +
      sphereKickLogJac D F c ((1 - 2 * lam) * h) s2 +
      sphereKickLogJac D F c (lam * h) s4)
  rw [h1, h2, h3, h4,
    sphereKickLogJac_rev F c (lam * h) hs4,
    sphereKickLogJac_rev F c ((1 - 2 * lam) * h) hs2,
    sphereKickLogJac_rev F c (lam * h) hsv]
  ring

private lemma sphereMn2Rollout_succ_comm {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (k : ℕ) (x : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      sphereMn2Rollout F c h lam (k + 1) x =
        sphereMn2Rollout F c h lam k (sphereMn2Step F c h lam x)
  | 0, _ => rfl
  | k + 1, x => by
      change sphereMn2Step F c h lam (sphereMn2Rollout F c h lam (k + 1) x) = _
      rw [sphereMn2Rollout_succ_comm F c h lam k x]
      rfl

private lemma sphereMn2RolloutLogJac_succ_comm {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (k : ℕ) (x : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      sphereMn2RolloutLogJac D F c h lam (k + 1) x =
        sphereMn2StepLogJac D F c h lam x +
          sphereMn2RolloutLogJac D F c h lam k (sphereMn2Step F c h lam x)
  | 0, _ => by simp [sphereMn2RolloutLogJac, sphereMn2Rollout]
  | k + 1, x => by
      change sphereMn2RolloutLogJac D F c h lam (k + 1) x +
          sphereMn2StepLogJac D F c h lam (sphereMn2Rollout F c h lam (k + 1) x) = _
      rw [sphereMn2RolloutLogJac_succ_comm F c h lam k x,
        sphereMn2Rollout_succ_comm F c h lam k x]
      simp only [sphereMn2RolloutLogJac]
      ring

theorem sphereMn2Rollout_reversible {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv →
      mamsFlip (sphereMn2Rollout F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv))) = sv
  | 0, sv, _ => by simp [sphereMn2Rollout]
  | L + 1, sv, hsv => by
      have hsvL := sphereMn2Rollout_onUnitTangentSphere F c h lam L sv hsv
      change mamsFlip (sphereMn2Rollout F c h lam (L + 1)
        (mamsFlip (sphereMn2Step F c h lam (sphereMn2Rollout F c h lam L sv)))) = sv
      rw [sphereMn2Rollout_succ_comm F c h lam L,
        flip_conj_step (sphereMn2Step_reversible F c h lam hsvL)]
      exact sphereMn2Rollout_reversible F c h lam L sv hsv

theorem sphereMn2RolloutLogJac_rev {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv →
      sphereMn2RolloutLogJac D F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv)) =
        -sphereMn2RolloutLogJac D F c h lam L sv
  | 0, _, _ => by simp [sphereMn2RolloutLogJac]
  | L + 1, sv, hsv => by
      have hsvL := sphereMn2Rollout_onUnitTangentSphere F c h lam L sv hsv
      change sphereMn2RolloutLogJac D F c h lam (L + 1)
        (mamsFlip (sphereMn2Step F c h lam (sphereMn2Rollout F c h lam L sv))) =
        -(sphereMn2RolloutLogJac D F c h lam L sv +
          sphereMn2StepLogJac D F c h lam (sphereMn2Rollout F c h lam L sv))
      rw [sphereMn2RolloutLogJac_succ_comm F c h lam L,
        flip_conj_step (sphereMn2Step_reversible F c h lam hsvL),
        sphereMn2StepLogJac_rev F c h lam hsvL,
        sphereMn2RolloutLogJac_rev F c h lam L sv hsv]
      ring

theorem sphereMn2RolloutDeltaH_rev {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv)) =
      -sphereMn2RolloutDeltaH D U F c h lam L sv := by
  unfold sphereMn2RolloutDeltaH
  have hrev := sphereMn2Rollout_reversible F c h lam L sv hsv
  have hpos : (sphereMn2Rollout F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv))).1 =
      sv.1 := by
    have := congrArg Prod.fst hrev
    simpa [mamsFlip] using this
  rw [hpos, sphereMn2RolloutLogJac_rev F c h lam L sv hsv]
  simp only [mamsFlip]
  ring

theorem sphereMn2Rollout_mh_detailed_balance {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    let sv' := sphereMn2Rollout F c h lam L sv
    let dH := sphereMn2RolloutDeltaH D U F c h lam L sv
    let dHrev := sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip sv')
    let logJ := sphereMn2RolloutLogJac D F c h lam L sv
    Real.exp (-U sv.1) * min 1 (Real.exp (-dH)) =
      Real.exp (-U sv'.1) * Real.exp logJ * min 1 (Real.exp (-dHrev)) := by
  intro sv' dH dHrev logJ
  have hdH : dHrev = -dH := sphereMn2RolloutDeltaH_rev U F c h lam L hsv
  rw [hdH, neg_neg,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
    mul_min_of_nonneg _ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, mul_one,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have h1 : -U sv.1 + -dH = -U sv'.1 + logJ := by
    dsimp only [dH, sphereMn2RolloutDeltaH, sv', logJ]; ring
  have h2 : -U sv'.1 + logJ + dH = -U sv.1 := by
    dsimp only [dH, sphereMn2RolloutDeltaH, sv', logJ]; ring
  rw [h1, h2, min_comm]

theorem sphereMn2Rollout_symGuard_detailed_balance {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam B : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    let sv' := sphereMn2Rollout F c h lam L sv
    let dH := sphereMn2RolloutDeltaH D U F c h lam L sv
    let dHrev := sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip sv')
    let logJ := sphereMn2RolloutLogJac D F c h lam L sv
    Real.exp (-U sv.1) * symGuardAccept B dH =
      Real.exp (-U sv'.1) * Real.exp logJ * symGuardAccept B dHrev := by
  intro sv' dH dHrev logJ
  have hdH : dHrev = -dH := sphereMn2RolloutDeltaH_rev U F c h lam L hsv
  rw [hdH, symGuardAccept_balance_ratio B dH, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hexp : -U sv.1 + -dH = -U sv'.1 + logJ := by
    dsimp only [dH, sphereMn2RolloutDeltaH, sv', logJ]; ring
  rw [hexp]

/-! ## Concrete Non-Vacuity Witnesses -/

theorem witness_conformalMobius_D2_volume_preserving :
    let a : Fin 2 → ℝ := ![1 / 2, 0]
    let u : Fin 2 → ℝ := ![1, 2]
    vecNormSq a < 1 ∧
      conformalMobiusLogAbsDet a u = 0 ∧
      |(conformalMobiusJac a u).det| = 1 ∧
      conformalMobius (-a) (conformalMobius a u) = u := by
  intro a u
  have ha : vecNormSq a < 1 := by
    simp [vecNormSq, vecDot, Fin.sum_univ_two, a]
    norm_num
  have hvp := conformalMobius_dim2_volume_preserving ha u
  exact ⟨ha, hvp.1, hvp.2, conformalMobius_left_inv ha u⟩

theorem witness_conformalMobius_D3_roundtrip :
    let a : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let u : Fin 3 → ℝ := ![0, 0, 0]
    vecNormSq a < 1 ∧
      conformalMobius (-a) (conformalMobius a u) = u ∧
      conformalMobiusLogAbsDet a u = (1 / 2 : ℝ) * Real.log (3 / 4) ∧
      conformalMobiusLogAbsDet a u ≠ 0 := by
  intro a u
  have ha_sq : vecNormSq a = 1 / 4 := by
    simp [vecNormSq, vecDot, Fin.sum_univ_three, a]
    norm_num
  have ha : vecNormSq a < 1 := by linarith
  have hu_phi : poincarePhi u = 0 := by
    funext i
    fin_cases i <;> simp [poincarePhi, u]
  have hΔ : mobiusDenom a (poincarePhi u) = 1 := by
    rw [hu_phi]
    simp [mobiusDenom, vecDot_zero_right, vecNormSq_zero]
  have hlog : conformalMobiusLogAbsDet a u = (1 / 2 : ℝ) * Real.log (3 / 4) := by
    unfold conformalMobiusLogAbsDet
    rw [ha_sq, hΔ, Real.log_one]
    norm_num
  have hne : conformalMobiusLogAbsDet a u ≠ 0 := by
    rw [hlog]
    have hneg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact ⟨ha, conformalMobius_left_inv ha u, hlog, hne⟩

theorem witness_stereographic_studentT_threshold :
    Tendsto (stereoStudentTProfile 2 2) (𝓝[>] 0) (𝓝 (4 : ℝ)) ∧
      Tendsto (stereoStudentTProfile 2 1) (𝓝[>] 0) atTop := by
  constructor
  · have h := stereoStudentTProfile_tendsto_const_of_eq (D := 2) (by norm_num)
    have h4 : ((2 : ℝ) ^ (2 : ℕ)) = 4 := by norm_num
    simpa [h4] using h
  · exact stereoStudentTProfile_tendsto_atTop_of_lt 2 (by norm_num) (by norm_num)

end NumenomicsPPL
