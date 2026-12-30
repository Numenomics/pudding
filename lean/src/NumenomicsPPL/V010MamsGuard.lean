import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# `NumenomicsPPL.V010MamsGuard` — Adjusted MAMS Spherical Integrator & Symmetric Divergence Guard

Formalizes the mathematical soundness invariants for `v0.10.0` Pillar 2 Part B:

## Section 1 — Isokinetic / Spherical-Momentum Microcanonical Step (`‖u‖² = 1`)
* `vecDot`, `vecNormSq`, `tangentialProj`, `tangentialProj_orthogonal` — Euclidean inner
  product and tangential projection `P_p g = g - (p · g) p` on `S^{d-1}`.
* `mamsDenom`, `mamsSphericalKick`, `mamsKickLogJac` — Robnik & Seljak (2023) / Adjusted MAMS
  exact analytical spherical momentum kick
  `u' = (u + (sinh δ + (cosh δ - 1) (e · u)) e) / (cosh δ + (e · u) sinh δ)`
  together with the closed-form algebraic log-Jacobian expression
  `mamsKickLogJac d e δ u = -((d : ℝ) - 1) * Real.log (mamsDenom e δ u)`.
* `vecDot_abs_le_one_of_unit`, `mamsDenom_pos`, `mamsSphericalKick_unit_norm` — positivity of
  the denominator and exact unit-norm preservation `‖u'‖² = 1` whenever `‖e‖² = 1` and `‖u‖² = 1`.
* `mamsSphericalKick_hasDerivAt_zero` — exact derivative at `δ = 0` equals the tangential
  projection `e - (u · e) u`.
* `mamsDenom_rev_mul`, `mamsKickLogJac_rev`, `mamsSphericalKick_reversible` — exact
  involution under momentum negation `u ↦ -u`, reciprocal denominator identity `D_rev * D = 1`,
  and exact `mamsKickLogJac` antisymmetry.
* `mamsDKDStep`, `mamsKDKStep`, `mamsKDKRollout`, `mamsKDKRolloutLogJac`,
  `mamsKDKRolloutDeltaH` — symmetric Drift–Kick–Drift (`DKD`) and Kick–Drift–Kick (`KDK`)
  position-force integrators and `L`-step rollouts, proving unit-sphere preservation,
  exact time-reversibility `R ∘ Φ^L ∘ R ∘ Φ^L = id`, antisymmetry of the accumulated
  `mamsKDKRolloutLogJac` and `ΔH = (U q' - U q) - logJac`, and the resulting Jacobian-weighted
  Adjusted MAMS MH detailed-balance ratio identity.

## Section 2 — Symmetric vs. Asymmetric `|ΔH| ≤ B` Divergence Guard (`numenomics#346`)
* `symGuardAccept`, `asymGuardAccept` — two-sided (`|ΔH| ≤ B`) vs. one-sided (`ΔH ≤ B`)
  divergence-guarded Metropolis–Hastings acceptance probabilities.
* `symGuardAccept_bounds`, `symGuardAccept_balance_ratio`, `symGuardAccept_mh_detailed_balance`,
  `symGuardAccept_mams_detailed_balance` — proof that the symmetric guard `|ΔH| ≤ B` preserves
  exact MH detailed balance and Adjusted MAMS Jacobian-weighted detailed balance.
* `asymGuardAccept_breaks_balance_ratio`, `asymGuardAccept_breaks_detailed_balance` —
  general violation theorem and explicit counterexample showing that an asymmetric one-sided
  guard (`ΔH ≤ B` only) breaks detailed balance whenever `dH < -B` and `dH ≤ B`.

**Modeling boundary:** `mamsKickLogJac` is defined as the closed-form Robnik–Seljak formula
`-(d - 1) * log(cosh δ + (e · u) sinh δ)`. This module proves exact unit-sphere preservation,
`δ = 0` tangent derivative, time-reversibility, `D_rev * D = 1`, log-Jacobian and `ΔH`
antisymmetry, and the exact MH balance identities over `ℝ`; the Riemannian surface-area
change-of-variables derivation on `S^{d-1}` is outside this module's scope.
-/

noncomputable section

open Real
open scoped BigOperators

namespace NumenomicsPPL

/-! ## Section 1: Isokinetic / Spherical-Momentum Microcanonical Step -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm `‖u‖² = u · u` on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  vecDot u u

/-- Tangential projection `P_p g = g - (p · g) p` onto `T_p S^{d-1}`. -/
def tangentialProj {d : ℕ} (p g : Fin d → ℝ) : Fin d → ℝ :=
  fun i => g i - vecDot p g * p i

private lemma vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma vecDot_neg_right {d : ℕ} (u v : Fin d → ℝ) : vecDot u (-v) = -vecDot u v := by
  simp [vecDot, Finset.sum_neg_distrib]

private lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma vecNormSq_neg {d : ℕ} (u : Fin d → ℝ) : vecNormSq (-u) = vecNormSq u := by
  simp [vecNormSq, vecDot]

/-- The tangential projection `P_p g = g - (p · g) p` is orthogonal to any unit vector `p`. -/
theorem tangentialProj_orthogonal {d : ℕ} (p g : Fin d → ℝ) (hp : vecNormSq p = 1) :
    vecDot p (tangentialProj p g) = 0 := by
  have h : (∑ i : Fin d, p i * (g i - vecDot p g * p i)) =
      (∑ i : Fin d, p i * g i) - vecDot p g * (∑ i : Fin d, p i * p i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  change ∑ i : Fin d, p i * (g i - vecDot p g * p i) = 0
  rw [h]
  change vecDot p g - vecDot p g * vecNormSq p = 0
  rw [hp, mul_one, sub_self]

/-- Cauchy–Schwarz bound on the unit sphere: `‖e‖² = 1` and `‖u‖² = 1` imply `|e · u| ≤ 1`. -/
theorem vecDot_abs_le_one_of_unit {d : ℕ} (e u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    |vecDot e u| ≤ 1 := by
  have hcs : (vecDot e u) ^ 2 ≤ vecNormSq e * vecNormSq u := by
    simpa [vecDot, vecNormSq, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) e u
  rw [he, hu, mul_one] at hcs
  have hsq : |vecDot e u| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hcs
  nlinarith [abs_nonneg (vecDot e u)]

/-- Adjusted MAMS spherical kick denominator `D(e, δ, u) = cosh δ + (e · u) sinh δ`. -/
def mamsDenom {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ) : ℝ :=
  Real.cosh δ + vecDot e u * Real.sinh δ

/-- Exact analytical spherical-momentum microcanonical kick on `S^{d-1}`:
`u' = (u + (sinh δ + (cosh δ - 1) (e · u)) e) / (cosh δ + (e · u) sinh δ)`. -/
def mamsSphericalKick {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  let D := mamsDenom e δ u
  let c := Real.sinh δ + (Real.cosh δ - 1) * vecDot e u
  fun i => (u i + c * e i) / D

/-- Exact log-Jacobian `-(d - 1) * log(cosh δ + (e · u) sinh δ)` of the spherical kick
on `S^{d-1}`. -/
def mamsKickLogJac (d : ℕ) (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ) : ℝ :=
  -((d : ℝ) - 1) * Real.log (mamsDenom e δ u)

/-- Strict positivity of the MAMS kick denominator for unit vectors `e, u ∈ S^{d-1}`. -/
theorem mamsDenom_pos {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    0 < mamsDenom e δ u := by
  unfold mamsDenom
  have habs : |vecDot e u| ≤ 1 := vecDot_abs_le_one_of_unit e u he hu
  have hcosh_pos : 0 < Real.cosh δ := Real.cosh_pos δ
  have hcs : |Real.sinh δ| < Real.cosh δ := by
    have hsq : Real.sinh δ ^ 2 < Real.cosh δ ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq δ
      linarith
    have hsq' : |Real.sinh δ| ^ 2 < Real.cosh δ ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (Real.sinh δ)]
  have hprod : |vecDot e u * Real.sinh δ| ≤ |Real.sinh δ| := by
    rw [abs_mul]
    calc
      |vecDot e u| * |Real.sinh δ| ≤ 1 * |Real.sinh δ| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |Real.sinh δ| := one_mul _
  have hneg : -(vecDot e u * Real.sinh δ) ≤ |Real.sinh δ| :=
    le_trans (neg_le_abs _) hprod
  linarith

/-- **Exact Unit-Norm Preservation of the Spherical Kick:**
Whenever `‖e‖² = 1` and `‖u‖² = 1`, `‖mamsSphericalKick e δ u‖² = 1` for every `δ : ℝ`. -/
theorem mamsSphericalKick_unit_norm {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    vecNormSq (mamsSphericalKick e δ u) = 1 := by
  have hDpos : 0 < mamsDenom e δ u := mamsDenom_pos e δ u he hu
  set D := mamsDenom e δ u
  set s := vecDot e u
  set c := Real.sinh δ + (Real.cosh δ - 1) * s
  have hnum : ∑ i : Fin d, (u i + c * e i) * (u i + c * e i) =
      vecNormSq u + 2 * c * s + c ^ 2 * vecNormSq e := by
    have hpt : ∀ i : Fin d, (u i + c * e i) * (u i + c * e i) =
        u i * u i + 2 * c * (e i * u i) + c ^ 2 * (e i * e i) := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hsq_eq : vecNormSq u + 2 * c * s + c ^ 2 * vecNormSq e = D ^ 2 := by
    rw [he, hu]
    have hch : Real.cosh δ ^ 2 - Real.sinh δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq δ
    dsimp only [D, mamsDenom, c, s]
    linear_combination (vecDot e u ^ 2 - 1) * hch
  unfold vecNormSq vecDot mamsSphericalKick
  have hdiv : (∑ i : Fin d, ((u i + c * e i) / D) * ((u i + c * e i) / D)) =
      (∑ i : Fin d, (u i + c * e i) * (u i + c * e i)) / D ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiv, hnum, hsq_eq, div_self (pow_ne_zero 2 hDpos.ne')]

/-- **Infinitesimal Generator of the Spherical Kick:**
At `δ = 0`, the derivative of `δ ↦ mamsSphericalKick e δ u i` is exactly the tangential
projection `tangentialProj u e i = e i - (u · e) u i`. -/
theorem mamsSphericalKick_hasDerivAt_zero {d : ℕ} (e u : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun δ => mamsSphericalKick e δ u i) (tangentialProj u e i) 0 := by
  set s := vecDot e u
  have hnum : HasDerivAt (fun δ => u i + (Real.sinh δ + (Real.cosh δ - 1) * s) * e i)
      (e i) 0 := by
    have h1 : HasDerivAt (fun δ => Real.sinh δ + (Real.cosh δ - 1) * s) 1 0 := by
      have hadd := (Real.hasDerivAt_sinh 0).add (((Real.hasDerivAt_cosh 0).sub_const 1).mul_const s)
      convert hadd using 1
      simp [Real.cosh_zero, Real.sinh_zero]
    have h2 := (h1.mul_const (e i)).const_add (u i)
    convert h2 using 1
    simp
  have hden : HasDerivAt (fun δ => mamsDenom e δ u) s 0 := by
    have hadd := (Real.hasDerivAt_cosh 0).add ((Real.hasDerivAt_sinh 0).const_mul s)
    have hadd' : HasDerivAt (fun δ => Real.cosh δ + s * Real.sinh δ) s 0 := by
      convert hadd using 1
      simp [Real.sinh_zero, Real.cosh_zero]
    exact hadd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ => by
      simp [mamsDenom, s])
  have hden0 : mamsDenom e 0 u = 1 := by
    simp [mamsDenom, Real.cosh_zero, Real.sinh_zero]
  have hq := hnum.div hden (by rw [hden0]; norm_num)
  have hval : (e i * mamsDenom e 0 u -
      (u i + (Real.sinh 0 + (Real.cosh 0 - 1) * s) * e i) * s) / mamsDenom e 0 u ^ 2 =
      tangentialProj u e i := by
    rw [hden0, Real.sinh_zero, Real.cosh_zero]
    unfold tangentialProj
    rw [vecDot_comm u e]
    change (e i * 1 - (u i + (0 + (1 - 1) * s) * e i) * s) / 1 ^ 2 = e i - s * u i
    ring
  rw [hval] at hq
  exact hq

private lemma vecDot_e_mamsSphericalKick {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) :
    vecDot e (mamsSphericalKick e δ u) =
      (Real.sinh δ + vecDot e u * Real.cosh δ) / mamsDenom e δ u := by
  set D := mamsDenom e δ u
  set s := vecDot e u
  set c := Real.sinh δ + (Real.cosh δ - 1) * s
  unfold vecDot mamsSphericalKick
  have h : (∑ i : Fin d, e i * ((u i + c * e i) / D)) =
      (∑ i : Fin d, (e i * u i + c * (e i * e i))) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (s + c * vecNormSq e) / D = _
  rw [he, mul_one]
  congr 1
  dsimp only [c]
  ring

/-- **Reciprocal Denominator Identity under Momentum Flip:**
`mamsDenom e δ (-mamsSphericalKick e δ u) * mamsDenom e δ u = 1`. -/
theorem mamsDenom_rev_mul {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    mamsDenom e δ (-mamsSphericalKick e δ u) * mamsDenom e δ u = 1 := by
  have hDpos : 0 < mamsDenom e δ u := mamsDenom_pos e δ u he hu
  have hdot : vecDot e (-mamsSphericalKick e δ u) =
      -(Real.sinh δ + vecDot e u * Real.cosh δ) / mamsDenom e δ u := by
    rw [vecDot_neg_right, vecDot_e_mamsSphericalKick e δ u he, neg_div]
  have hch : Real.cosh δ ^ 2 - Real.sinh δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq δ
  set D := mamsDenom e δ u
  have hDdef : D = Real.cosh δ + vecDot e u * Real.sinh δ := rfl
  change (Real.cosh δ + vecDot e (-mamsSphericalKick e δ u) * Real.sinh δ) * D = 1
  rw [hdot]
  have hDne : D ≠ 0 := hDpos.ne'
  field_simp [hDne]
  rw [hDdef]
  linear_combination hch

/-- **Exact Log-Jacobian Antisymmetry under Momentum Flip:**
`mamsKickLogJac d e δ (-mamsSphericalKick e δ u) = -mamsKickLogJac d e δ u`. -/
theorem mamsKickLogJac_rev {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    mamsKickLogJac d e δ (-mamsSphericalKick e δ u) = -mamsKickLogJac d e δ u := by
  have hDpos : 0 < mamsDenom e δ u := mamsDenom_pos e δ u he hu
  have hmul : mamsDenom e δ (-mamsSphericalKick e δ u) * mamsDenom e δ u = 1 :=
    mamsDenom_rev_mul e δ u he hu
  have hDrev : mamsDenom e δ (-mamsSphericalKick e δ u) = (mamsDenom e δ u)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  unfold mamsKickLogJac
  rw [hDrev, Real.log_inv]
  ring

/-- **Exact Time-Reversibility of the Spherical Kick under Momentum Flip:**
`mamsSphericalKick e δ (-mamsSphericalKick e δ u) = -u`. -/
theorem mamsSphericalKick_reversible {d : ℕ} (e : Fin d → ℝ) (δ : ℝ) (u : Fin d → ℝ)
    (he : vecNormSq e = 1) (hu : vecNormSq u = 1) :
    mamsSphericalKick e δ (-mamsSphericalKick e δ u) = -u := by
  set u' := mamsSphericalKick e δ u
  set D := mamsDenom e δ u
  have hDpos : 0 < D := mamsDenom_pos e δ u he hu
  have hmul : mamsDenom e δ (-u') * D = 1 := mamsDenom_rev_mul e δ u he hu
  have hDrev : mamsDenom e δ (-u') = D⁻¹ := eq_inv_of_mul_eq_one_left hmul
  have hdot : vecDot e (-u') = -(Real.sinh δ + vecDot e u * Real.cosh δ) / D := by
    rw [vecDot_neg_right, vecDot_e_mamsSphericalKick e δ u he, neg_div]
  have hch : Real.cosh δ ^ 2 - Real.sinh δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq δ
  have hDdef : D = Real.cosh δ + vecDot e u * Real.sinh δ := rfl
  ext i
  change (-u' i + (Real.sinh δ + (Real.cosh δ - 1) * vecDot e (-u')) * e i) /
      mamsDenom e δ (-u') = -u i
  rw [hDrev, hdot, div_inv_eq_mul]
  change (-((u i + (Real.sinh δ + (Real.cosh δ - 1) * vecDot e u) * e i) / D) +
      (Real.sinh δ + (Real.cosh δ - 1) * (-(Real.sinh δ + vecDot e u * Real.cosh δ) / D)) * e i) *
      D = -u i
  have hDne : D ≠ 0 := hDpos.ne'
  field_simp [hDne]
  rw [hDdef]
  linear_combination -(vecDot e u * e i) * hch

/-! ### Position-Force Microcanonical Integrators (`DKD` and `KDK`) -/

/-- Unit force direction `f / ‖f‖₂` (returning `0` when `f = 0`). -/
def mamsUnitForce {d : ℕ} (f : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (Real.sqrt (vecNormSq f))⁻¹ * f i

/-- Microcanonical kick rapidity `δ = ε * ‖f‖₂ / (d - 1)`.
The physical microcanonical sampler domain is `d ≥ 2`; at `d = 1`, Lean's totalized division
by `0` sets `mamsStepDelta = 0` (the algebraic identities below remain valid). -/
def mamsStepDelta (d : ℕ) (f : Fin d → ℝ) (ε : ℝ) : ℝ :=
  ε * Real.sqrt (vecNormSq f) / ((d : ℝ) - 1)

private lemma mamsUnitForce_norm_sq {d : ℕ} (f : Fin d → ℝ) (hf : vecNormSq f ≠ 0) :
    vecNormSq (mamsUnitForce f) = 1 := by
  have hpos : 0 < vecNormSq f := lt_of_le_of_ne (vecNormSq_nonneg f) (Ne.symm hf)
  have hsqrt : Real.sqrt (vecNormSq f) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold vecNormSq vecDot mamsUnitForce
  have h : (∑ i : Fin d, ((Real.sqrt (vecNormSq f))⁻¹ * f i) *
      ((Real.sqrt (vecNormSq f))⁻¹ * f i)) =
      (Real.sqrt (vecNormSq f) ^ 2)⁻¹ * vecNormSq f := by
    unfold vecNormSq vecDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hf]

/-- Momentum negation involution `R(q, u) = (q, -u)`. -/
def mamsFlip {d : ℕ} (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, -s.2)

@[simp]
theorem mamsFlip_involutive {d : ℕ} (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    mamsFlip (mamsFlip s) = s := by
  rcases s with ⟨q, u⟩
  simp [mamsFlip]

/-- Position drift `(q, u) ↦ (q + ε • u, u)`. -/
def mamsDrift {d : ℕ} (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => s.1 i + ε * s.2 i, s.2)

/-- Position-only force spherical kick `(q, u) ↦ (q, mamsSphericalKick e(q) δ(q, ε) u)`. -/
def mamsForceKick {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, mamsSphericalKick (mamsUnitForce (F s.1)) (mamsStepDelta d (F s.1) ε) s.2)

/-- Log-Jacobian of one position-force spherical kick. -/
def mamsForceKickLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  mamsKickLogJac d (mamsUnitForce (F s.1)) (mamsStepDelta d (F s.1) ε) s.2

private lemma mamsForceKick_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsForceKick F ε s).2 = 1 := by
  by_cases hf : vecNormSq (F s.1) = 0
  · have hδ : mamsStepDelta d (F s.1) ε = 0 := by simp [mamsStepDelta, hf]
    have hk : (mamsForceKick F ε s).2 = s.2 := by
      ext i
      simp [mamsForceKick, hδ, mamsSphericalKick, mamsDenom, Real.cosh_zero, Real.sinh_zero]
    rw [hk, hu]
  · exact mamsSphericalKick_unit_norm _ _ _ (mamsUnitForce_norm_sq _ hf) hu

private lemma mamsForceKick_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsForceKick F ε (mamsFlip (mamsForceKick F ε s))) = s := by
  rcases s with ⟨q, u⟩
  by_cases hf : vecNormSq (F q) = 0
  · have hδ : mamsStepDelta d (F q) ε = 0 := by simp [mamsStepDelta, hf]
    ext i
    · rfl
    · simp [mamsFlip, mamsForceKick, hδ, mamsSphericalKick, mamsDenom,
        Real.cosh_zero, Real.sinh_zero]
  · have hrev := mamsSphericalKick_reversible
      (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u (mamsUnitForce_norm_sq _ hf) hu
    ext i
    · rfl
    · change -mamsSphericalKick (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε)
        (-mamsSphericalKick (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u) i = u i
      rw [hrev]
      simp

private lemma mamsForceKickLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsForceKickLogJac F ε (mamsFlip (mamsForceKick F ε s)) = -mamsForceKickLogJac F ε s := by
  rcases s with ⟨q, u⟩
  by_cases hf : vecNormSq (F q) = 0
  · have hδ : mamsStepDelta d (F q) ε = 0 := by simp [mamsStepDelta, hf]
    simp [mamsForceKickLogJac, mamsFlip, mamsForceKick, hδ, mamsKickLogJac, mamsDenom,
      Real.cosh_zero, Real.sinh_zero]
  · exact mamsKickLogJac_rev
      (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u (mamsUnitForce_norm_sq _ hf) hu

/-- Symmetric Drift–Kick–Drift (`DKD`) microcanonical step. -/
def mamsDKDStep {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  mamsDrift (ε / 2) (mamsForceKick F ε (mamsDrift (ε / 2) s))

/-- Symmetric Kick–Drift–Kick (`KDK`) microcanonical step. -/
def mamsKDKStep {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  mamsForceKick F (ε / 2) (mamsDrift ε (mamsForceKick F (ε / 2) s))

/-- Accumulated log-Jacobian of one `KDK` microcanonical step (sum of both half-kicks). -/
def mamsKDKStepLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  mamsForceKickLogJac F (ε / 2) s +
    mamsForceKickLogJac F (ε / 2) (mamsDrift ε (mamsForceKick F (ε / 2) s))

/-- Microcanonical energy change `ΔH = (U q' - U q) - logJac` for one `KDK` step. -/
def mamsKDKStepDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsKDKStep F ε s).1 - U s.1) - mamsKDKStepLogJac F ε s

/-- `L`-step `KDK` microcanonical rollout. -/
def mamsKDKRollout {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => mamsKDKStep F ε (mamsKDKRollout F ε L s)

/-- Accumulated log-Jacobian of an `L`-step `KDK` microcanonical rollout. -/
def mamsKDKRolloutLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, s => mamsKDKRolloutLogJac F ε L s + mamsKDKStepLogJac F ε (mamsKDKRollout F ε L s)

/-- Accumulated microcanonical energy change `ΔH = (U q_L - U q_0) - logJac_L` for an `L`-step
`KDK` rollout. -/
def mamsKDKRolloutDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsKDKRollout F ε L s).1 - U s.1) - mamsKDKRolloutLogJac F ε L s

theorem mamsDKDStep_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsDKDStep F ε s).2 = 1 :=
  mamsForceKick_unit_norm F ε (mamsDrift (ε / 2) s) hu

private lemma mamsDrift_reversible {d : ℕ} (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    mamsFlip (mamsDrift ε (mamsFlip (mamsDrift ε s))) = s := by
  rcases s with ⟨q, u⟩
  ext i
  · simp [mamsFlip, mamsDrift]
  · simp [mamsFlip, mamsDrift]

/-- **Exact Time-Reversibility of the `DKD` Microcanonical Step:**
`mamsFlip ∘ mamsDKDStep F ε ∘ mamsFlip ∘ mamsDKDStep F ε = id` on `ℝ^d × S^{d-1}`. -/
theorem mamsDKDStep_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsDKDStep F ε (mamsFlip (mamsDKDStep F ε s))) = s := by
  set s1 := mamsDrift (ε / 2) s
  set s2 := mamsForceKick F ε s1
  have h1 : mamsDrift (ε / 2) (mamsFlip (mamsDrift (ε / 2) s2)) = mamsFlip s2 := by
    have := mamsDrift_reversible (ε / 2) s2
    calc
      mamsDrift (ε / 2) (mamsFlip (mamsDrift (ε / 2) s2))
          = mamsFlip (mamsFlip (mamsDrift (ε / 2) (mamsFlip (mamsDrift (ε / 2) s2)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s2 := by rw [this]
  have h2 : mamsForceKick F ε (mamsFlip s2) = mamsFlip s1 := by
    have := mamsForceKick_reversible F ε s1 hu
    calc
      mamsForceKick F ε (mamsFlip s2)
          = mamsFlip (mamsFlip (mamsForceKick F ε (mamsFlip (mamsForceKick F ε s1)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s1 := by rw [this]
  change mamsFlip (mamsDrift (ε / 2) (mamsForceKick F ε
    (mamsDrift (ε / 2) (mamsFlip (mamsDrift (ε / 2) s2))))) = s
  rw [h1, h2]
  exact mamsDrift_reversible (ε / 2) s

theorem mamsKDKStep_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsKDKStep F ε s).2 = 1 := by
  have h1 : vecNormSq (mamsForceKick F (ε / 2) s).2 = 1 := mamsForceKick_unit_norm F (ε / 2) s hu
  exact mamsForceKick_unit_norm F (ε / 2) (mamsDrift ε (mamsForceKick F (ε / 2) s)) h1

/-- **Exact Time-Reversibility of the `KDK` Microcanonical Step:**
`mamsFlip ∘ mamsKDKStep F ε ∘ mamsFlip ∘ mamsKDKStep F ε = id` on `ℝ^d × S^{d-1}`. -/
theorem mamsKDKStep_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε s))) = s := by
  set s1 := mamsForceKick F (ε / 2) s
  have hu1 : vecNormSq s1.2 = 1 := mamsForceKick_unit_norm F (ε / 2) s hu
  set s2 := mamsDrift ε s1
  have hu2 : vecNormSq s2.2 = 1 := hu1
  have h1 : mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)) = mamsFlip s2 := by
    have := mamsForceKick_reversible F (ε / 2) s2 hu2
    calc
      mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2))
          = mamsFlip (mamsFlip (mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s2 := by rw [this]
  have h2 : mamsDrift ε (mamsFlip s2) = mamsFlip s1 := by
    have := mamsDrift_reversible ε s1
    calc
      mamsDrift ε (mamsFlip s2)
          = mamsFlip (mamsFlip (mamsDrift ε (mamsFlip (mamsDrift ε s1)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s1 := by rw [this]
  change mamsFlip (mamsForceKick F (ε / 2) (mamsDrift ε
    (mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2))))) = s
  rw [h1, h2]
  exact mamsForceKick_reversible F (ε / 2) s hu

/-- **Exact Log-Jacobian Antisymmetry of One `KDK` Step:** -/
theorem mamsKDKStepLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsKDKStepLogJac F ε (mamsFlip (mamsKDKStep F ε s)) = -mamsKDKStepLogJac F ε s := by
  set s1 := mamsForceKick F (ε / 2) s
  have hu1 : vecNormSq s1.2 = 1 := mamsForceKick_unit_norm F (ε / 2) s hu
  set s2 := mamsDrift ε s1
  have hu2 : vecNormSq s2.2 = 1 := hu1
  have h1 : mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)) = mamsFlip s2 := by
    have := mamsForceKick_reversible F (ε / 2) s2 hu2
    calc
      mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2))
          = mamsFlip (mamsFlip (mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s2 := by rw [this]
  have h2 : mamsDrift ε (mamsFlip s2) = mamsFlip s1 := by
    have := mamsDrift_reversible ε s1
    calc
      mamsDrift ε (mamsFlip s2)
          = mamsFlip (mamsFlip (mamsDrift ε (mamsFlip (mamsDrift ε s1)))) :=
            (mamsFlip_involutive _).symm
      _ = mamsFlip s1 := by rw [this]
  unfold mamsKDKStepLogJac mamsKDKStep
  change mamsForceKickLogJac F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)) +
      mamsForceKickLogJac F (ε / 2)
        (mamsDrift ε (mamsForceKick F (ε / 2) (mamsFlip (mamsForceKick F (ε / 2) s2)))) =
    -(mamsForceKickLogJac F (ε / 2) s + mamsForceKickLogJac F (ε / 2) s2)
  rw [h1, h2, mamsForceKickLogJac_rev F (ε / 2) s2 hu2, mamsForceKickLogJac_rev F (ε / 2) s hu]
  ring

/-- **Exact Energy-Change Antisymmetry of One `KDK` Step:** -/
theorem mamsKDKStepDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsKDKStepDeltaH U F ε (mamsFlip (mamsKDKStep F ε s)) = -mamsKDKStepDeltaH U F ε s := by
  unfold mamsKDKStepDeltaH
  have hrev := mamsKDKStep_reversible F ε s hu
  have hpos : (mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε s))).1 = s.1 := by
    have := congrArg Prod.fst hrev
    simpa [mamsFlip] using this
  rw [hpos, mamsKDKStepLogJac_rev F ε s hu]
  simp only [mamsFlip]
  ring

theorem mamsKDKRollout_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 → vecNormSq (mamsKDKRollout F ε L s).2 = 1
  | 0, _, hu => hu
  | L + 1, s, hu =>
    mamsKDKStep_unit_norm F ε _ (mamsKDKRollout_unit_norm F ε L s hu)

private lemma mamsKDKRollout_succ_comm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
      mamsKDKRollout F ε (k + 1) x = mamsKDKRollout F ε k (mamsKDKStep F ε x)
  | 0, _ => rfl
  | k + 1, x => by
    change mamsKDKStep F ε (mamsKDKRollout F ε (k + 1) x) = _
    rw [mamsKDKRollout_succ_comm F ε k x]
    rfl

private lemma mamsKDKRolloutLogJac_succ_comm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
      mamsKDKRolloutLogJac F ε (k + 1) x =
        mamsKDKStepLogJac F ε x + mamsKDKRolloutLogJac F ε k (mamsKDKStep F ε x)
  | 0, _ => by simp [mamsKDKRolloutLogJac, mamsKDKRollout]
  | k + 1, x => by
    change mamsKDKRolloutLogJac F ε (k + 1) x +
        mamsKDKStepLogJac F ε (mamsKDKRollout F ε (k + 1) x) = _
    rw [mamsKDKRolloutLogJac_succ_comm F ε k x, mamsKDKRollout_succ_comm F ε k x]
    simp only [mamsKDKRolloutLogJac]
    ring

/-- **Exact Time-Reversibility of an `L`-Step `KDK` Rollout:** -/
theorem mamsKDKRollout_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsFlip (mamsKDKRollout F ε L (mamsFlip (mamsKDKRollout F ε L s))) = s
  | 0, s, _ => by simp [mamsKDKRollout]
  | L + 1, s, hu => by
    have huL : vecNormSq (mamsKDKRollout F ε L s).2 = 1 :=
      mamsKDKRollout_unit_norm F ε L s hu
    change mamsFlip (mamsKDKRollout F ε (L + 1)
      (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s)))) = s
    rw [mamsKDKRollout_succ_comm F ε L]
    have hstep := mamsKDKStep_reversible F ε (mamsKDKRollout F ε L s) huL
    have hinner : mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s))) =
        mamsFlip (mamsKDKRollout F ε L s) := by
      calc
        mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s)))
            = mamsFlip (mamsFlip (mamsKDKStep F ε
                (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s))))) :=
              (mamsFlip_involutive _).symm
        _ = mamsFlip (mamsKDKRollout F ε L s) := by rw [hstep]
    rw [hinner]
    exact mamsKDKRollout_reversible F ε L s hu

/-- **Exact Log-Jacobian Antisymmetry of an `L`-Step `KDK` Rollout:** -/
theorem mamsKDKRolloutLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsKDKRolloutLogJac F ε L (mamsFlip (mamsKDKRollout F ε L s)) =
        -mamsKDKRolloutLogJac F ε L s
  | 0, _, _ => by simp [mamsKDKRolloutLogJac]
  | L + 1, s, hu => by
    have huL : vecNormSq (mamsKDKRollout F ε L s).2 = 1 :=
      mamsKDKRollout_unit_norm F ε L s hu
    change mamsKDKRolloutLogJac F ε (L + 1)
      (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s))) =
      -(mamsKDKRolloutLogJac F ε L s + mamsKDKStepLogJac F ε (mamsKDKRollout F ε L s))
    rw [mamsKDKRolloutLogJac_succ_comm F ε L]
    have hstep := mamsKDKStep_reversible F ε (mamsKDKRollout F ε L s) huL
    have hinner : mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s))) =
        mamsFlip (mamsKDKRollout F ε L s) := by
      calc
        mamsKDKStep F ε (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s)))
            = mamsFlip (mamsFlip (mamsKDKStep F ε
                (mamsFlip (mamsKDKStep F ε (mamsKDKRollout F ε L s))))) :=
              (mamsFlip_involutive _).symm
        _ = mamsFlip (mamsKDKRollout F ε L s) := by rw [hstep]
    rw [hinner, mamsKDKStepLogJac_rev F ε (mamsKDKRollout F ε L s) huL,
      mamsKDKRolloutLogJac_rev F ε L s hu]
    ring

/-- **Exact Energy-Change Antisymmetry of an `L`-Step `KDK` Rollout:** -/
theorem mamsKDKRolloutDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsKDKRolloutDeltaH U F ε L (mamsFlip (mamsKDKRollout F ε L s)) =
      -mamsKDKRolloutDeltaH U F ε L s := by
  unfold mamsKDKRolloutDeltaH
  have hrev := mamsKDKRollout_reversible F ε L s hu
  have hpos : (mamsKDKRollout F ε L (mamsFlip (mamsKDKRollout F ε L s))).1 = s.1 := by
    have := congrArg Prod.fst hrev
    simpa [mamsFlip] using this
  rw [hpos, mamsKDKRolloutLogJac_rev F ε L s hu]
  simp only [mamsFlip]
  ring

/-- **Adjusted MAMS MH Detailed-Balance Identity:**
For any `L`-step `KDK` rollout `Φ = mamsKDKRollout F ε L` on `ℝ^d × S^{d-1}`, the target density
`exp(-U q)`, forward acceptance `min 1 (exp (-ΔH))`, Jacobian factor `exp logJac`, and reverse
acceptance `min 1 (exp (-ΔH_rev))` satisfy exact Jacobian-weighted skew detailed balance. -/
theorem mamsKDKRollout_mh_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsKDKRollout F ε L s
    let dH := mamsKDKRolloutDeltaH U F ε L s
    let dHrev := mamsKDKRolloutDeltaH U F ε L (mamsFlip s')
    let logJ := mamsKDKRolloutLogJac F ε L s
    Real.exp (-U s.1) * min 1 (Real.exp (-dH)) =
      Real.exp (-U s'.1) * Real.exp logJ * min 1 (Real.exp (-dHrev)) := by
  intro s' dH dHrev logJ
  have hdH : dHrev = -dH := mamsKDKRolloutDeltaH_rev U F ε L s hu
  rw [hdH, neg_neg]
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
    mul_min_of_nonneg _ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, mul_one]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have h1 : -U s.1 + -dH = -U s'.1 + logJ := by
    dsimp only [dH, mamsKDKRolloutDeltaH, s', logJ]; ring
  have h2 : -U s'.1 + logJ + dH = -U s.1 := by
    dsimp only [dH, mamsKDKRolloutDeltaH, s', logJ]; ring
  rw [h1, h2, min_comm]

/-! ## Section 2: Symmetric vs. Asymmetric `|ΔH| ≤ B` Divergence Guard (`numenomics#346`) -/

/-- Symmetric divergence-guarded MH acceptance: rejects whenever `|ΔH| > B`
(both `ΔH > B` and `ΔH < -B`). -/
def symGuardAccept (B dH : ℝ) : ℝ :=
  if |dH| ≤ B then min 1 (Real.exp (-dH)) else 0

/-- Asymmetric (one-sided) divergence-guarded MH acceptance: rejects only when `ΔH > B`. -/
def asymGuardAccept (B dH : ℝ) : ℝ :=
  if dH ≤ B then min 1 (Real.exp (-dH)) else 0

theorem symGuardAccept_bounds (B dH : ℝ) :
    0 ≤ symGuardAccept B dH ∧ symGuardAccept B dH ≤ 1 := by
  unfold symGuardAccept
  split_ifs
  · exact ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **Exact Detailed-Balance Ratio Identity for the Symmetric Guard `|ΔH| ≤ B`:**
For every threshold `B` and energy change `dH`,
`symGuardAccept B dH = Real.exp (-dH) * symGuardAccept B (-dH)`. -/
theorem symGuardAccept_balance_ratio (B dH : ℝ) :
    symGuardAccept B dH = Real.exp (-dH) * symGuardAccept B (-dH) := by
  unfold symGuardAccept
  rw [abs_neg]
  split_ifs
  · rw [neg_neg, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, min_comm]
  · simp

/-- **Exact MH Detailed Balance under Symmetric Divergence Guard `|ΔH| ≤ B`:**
For any energy function `H : X → ℝ` with Boltzmann target `π x = exp (-H x)` and
`ΔH x y = H y - H x`, the symmetric guard preserves `π x * α_sym(x, y) = π y * α_sym(y, x)`. -/
theorem symGuardAccept_mh_detailed_balance {X : Type*} (H : X → ℝ) (B : ℝ) (x y : X) :
    Real.exp (-H x) * symGuardAccept B (H y - H x) =
      Real.exp (-H y) * symGuardAccept B (H x - H y) := by
  have hneg : H x - H y = -(H y - H x) := by ring
  rw [symGuardAccept_balance_ratio B (H y - H x), ← mul_assoc, ← Real.exp_add, ← hneg]
  have hexp : -H x + (H x - H y) = -H y := by ring
  rw [hexp]

/-- **Adjusted MAMS Detailed Balance under Symmetric Divergence Guard `|ΔH| ≤ B`:**
Applying `symGuardAccept B` to an `L`-step Adjusted MAMS `KDK` rollout preserves exact
Jacobian-weighted skew detailed balance. -/
theorem symGuardAccept_mams_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε B : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsKDKRollout F ε L s
    let dH := mamsKDKRolloutDeltaH U F ε L s
    let dHrev := mamsKDKRolloutDeltaH U F ε L (mamsFlip s')
    let logJ := mamsKDKRolloutLogJac F ε L s
    Real.exp (-U s.1) * symGuardAccept B dH =
      Real.exp (-U s'.1) * Real.exp logJ * symGuardAccept B dHrev := by
  intro s' dH dHrev logJ
  have hdH : dHrev = -dH := mamsKDKRolloutDeltaH_rev U F ε L s hu
  rw [hdH, symGuardAccept_balance_ratio B dH, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hexp : -U s.1 + -dH = -U s'.1 + logJ := by
    dsimp only [dH, mamsKDKRolloutDeltaH, s', logJ]; ring
  rw [hexp]

/-- **General Failure of the Asymmetric One-Sided Guard `ΔH ≤ B`:**
Whenever `dH < -B` and `dH ≤ B`, the forward move passes the one-sided guard (`dH ≤ B`) with
strictly positive probability while the reverse move `-dH > B` is unconditionally rejected (`0`),
violating the MH balance ratio. -/
theorem asymGuardAccept_breaks_balance_ratio (B dH : ℝ) (hlt : dH < -B) (hle : dH ≤ B) :
    asymGuardAccept B dH ≠ Real.exp (-dH) * asymGuardAccept B (-dH) := by
  have hrev : ¬ (-dH ≤ B) := by linarith
  unfold asymGuardAccept
  simp only [hle, hrev, ↓reduceIte, mul_zero]
  exact ne_of_gt (lt_min zero_lt_one (Real.exp_pos _))

/-- **Explicit Counterexample: One-Sided `ΔH ≤ B` Guard Breaks Detailed Balance:**
For `B = 1`, `H(0) = 0`, `H(1) = -2`, the forward move has `ΔH = -2 ≤ 1` (accepted with
probability `1`) while the reverse move has `ΔH = 2 > 1` (rejected with probability `0`),
giving `exp(-H 0) * asymGuardAccept 1 (H 1 - H 0) = 1 ≠ 0 = exp(-H 1) * asymGuardAccept 1 (H 0 - H 1)`. -/
theorem asymGuardAccept_breaks_detailed_balance :
    let H : Fin 2 → ℝ := ![0, -2]
    Real.exp (-H 0) * asymGuardAccept 1 (H 1 - H 0) ≠
      Real.exp (-H 1) * asymGuardAccept 1 (H 0 - H 1) := by
  intro H
  have hle : H 1 - H 0 ≤ (1 : ℝ) := by norm_num [H]
  have hgt : ¬ (H 0 - H 1 ≤ (1 : ℝ)) := by norm_num [H]
  unfold asymGuardAccept
  simp only [hle, hgt, ↓reduceIte, mul_zero]
  exact ne_of_gt (mul_pos (Real.exp_pos _) (lt_min zero_lt_one (Real.exp_pos _)))

end NumenomicsPPL
