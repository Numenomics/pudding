import Cascade.Specs.Milestone3Spec
import Cascade.Transforms.FunnelBasic
import Cascade.Kernels.Leapfrog
import Cascade.Transforms.Normalization
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# MAMS Spherical Geometry & Partial Geodesic Refresh (Milestone 3, Slice 1)

Proves Targets 1–7 of `Cascade/Milestone3Spec.lean`:
1. `mamsKickNormOne` — spherical kick preserves `S^{d-1}`.
2. `mamsKickBranchEquiv` — exact equivalence of small-`δ` and hyperbolic-rapidity branches.
3. `mamsKickReversible` — velocity-flip involution, inverse kick, and reciprocal denominators.
4. `mamsKickSphericalJacobian` — exact surface Jacobian `(cosh δ + ⟨e, u⟩ sinh δ)^{-(d-1)}`.
5. `mamsOrthogonalInvariant` — `O(d)`-invariance of `sphereUnif d`.
6. `mamsRefreshNormOne` — `mamsPartialRefresh` preserves `S^{d-1}`.
7. `mamsPartialRefreshInvariant` — exact `Unif(S^{d-1})`-invariance of `mamsPartialRefresh`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.MamsGeometry

open Cascade

/-! ## Section 1: Euclidean Vector Algebra & Basic Helpers -/

lemma sqn_nonneg {d : ℕ} (x : Vec d) : 0 ≤ sqn x :=
  Cascade.Normalization.sqn_nonneg x

lemma euclNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclNorm x :=
  Real.sqrt_nonneg _

lemma euclNorm_sq {d : ℕ} (x : Vec d) : euclNorm x ^ 2 = sqn x :=
  Real.sq_sqrt (sqn_nonneg x)

lemma sqn_eq_zero_iff {d : ℕ} (x : Vec d) : sqn x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h0 : x i ^ 2 = 0 := by
      have hle : x i ^ 2 ≤ ∑ j : Fin d, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hge : 0 ≤ x i ^ 2 := sq_nonneg (x i)
      unfold sqn at h
      linarith
    exact sq_eq_zero_iff.mp h0
  · rintro rfl
    simp [sqn]

lemma euclNorm_eq_zero_iff {d : ℕ} (x : Vec d) : euclNorm x = 0 ↔ x = 0 := by
  rw [euclNorm, Real.sqrt_eq_zero (sqn_nonneg x), sqn_eq_zero_iff]

lemma sqn_pos_iff {d : ℕ} (x : Vec d) : 0 < sqn x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx, (sqn_eq_zero_iff 0).mpr rfl] at h
    exact lt_irrefl _ h
  · intro hx
    exact lt_of_le_of_ne (sqn_nonneg x) (Ne.symm (mt (sqn_eq_zero_iff x).mp hx))

lemma euclNorm_pos_iff {d : ℕ} (x : Vec d) : 0 < euclNorm x ↔ x ≠ 0 := by
  rw [euclNorm, Real.sqrt_pos, sqn_pos_iff]

lemma vecDot_self {d : ℕ} (x : Vec d) : vecDot x x = sqn x := by
  simp [vecDot, sqn, sq]

lemma vecDot_comm {d : ℕ} (x y : Vec d) : vecDot x y = vecDot y x := by
  unfold vecDot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vecDot_zero_left {d : ℕ} (y : Vec d) : vecDot 0 y = 0 := by
  simp [vecDot]

lemma vecDot_zero_right {d : ℕ} (x : Vec d) : vecDot x 0 = 0 := by
  simp [vecDot]

lemma vecDot_neg_left {d : ℕ} (x y : Vec d) : vecDot (-x) y = -vecDot x y := by
  simp [vecDot, Finset.sum_neg_distrib]

lemma vecDot_neg_right {d : ℕ} (x y : Vec d) : vecDot x (-y) = -vecDot x y := by
  simp [vecDot, Finset.sum_neg_distrib]

lemma vecDot_add_left {d : ℕ} (x y z : Vec d) :
    vecDot (fun i => x i + y i) z = vecDot x z + vecDot y z := by
  simp only [vecDot, add_mul, Finset.sum_add_distrib]

lemma vecDot_add_right {d : ℕ} (x y z : Vec d) :
    vecDot x (fun i => y i + z i) = vecDot x y + vecDot x z := by
  simp only [vecDot, mul_add, Finset.sum_add_distrib]

lemma vecDot_sub_left {d : ℕ} (x y z : Vec d) :
    vecDot (fun i => x i - y i) z = vecDot x z - vecDot y z := by
  simp only [vecDot, sub_mul, Finset.sum_sub_distrib]

lemma vecDot_sub_right {d : ℕ} (x y z : Vec d) :
    vecDot x (fun i => y i - z i) = vecDot x y - vecDot x z := by
  simp only [vecDot, mul_sub, Finset.sum_sub_distrib]

lemma vecDot_smul_left {d : ℕ} (a : ℝ) (x y : Vec d) :
    vecDot (fun i => a * x i) y = a * vecDot x y := by
  simp only [vecDot, mul_assoc, Finset.mul_sum]

lemma vecDot_smul_right {d : ℕ} (a : ℝ) (x y : Vec d) :
    vecDot x (fun i => a * y i) = a * vecDot x y := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma sqn_smul {d : ℕ} (a : ℝ) (x : Vec d) : sqn (fun i => a * x i) = a ^ 2 * sqn x := by
  simp only [sqn, mul_pow, Finset.mul_sum]

lemma sqn_div {d : ℕ} (x : Vec d) (r : ℝ) : sqn (fun i => x i / r) = sqn x / r ^ 2 := by
  simp only [sqn, div_pow, Finset.sum_div]

lemma sqn_linear_comb {d : ℕ} (a b : ℝ) (x y : Vec d) :
    sqn (fun i => a * x i + b * y i) =
      a ^ 2 * sqn x + 2 * a * b * vecDot x y + b ^ 2 * sqn y := by
  unfold sqn vecDot
  have h : ∀ i : Fin d, (a * x i + b * y i) ^ 2 =
      a ^ 2 * x i ^ 2 + (2 * a * b) * (x i * y i) + b ^ 2 * y i ^ 2 := fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sqn_add_smul {d : ℕ} (x y : Vec d) (t : ℝ) :
    sqn (fun i => x i + t * y i) = sqn x + 2 * t * vecDot x y + t ^ 2 * sqn y := by
  simpa using sqn_linear_comb 1 t x y

lemma sqn_sub_smul {d : ℕ} (x y : Vec d) (t : ℝ) :
    sqn (fun i => x i - t * y i) = sqn x - 2 * t * vecDot x y + t ^ 2 * sqn y := by
  have h := sqn_linear_comb 1 (-t) x y
  simpa [sub_eq_add_neg, neg_mul] using h

lemma euclNorm_smul {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : Vec d) :
    euclNorm (fun i => a * x i) = a * euclNorm x := by
  rw [euclNorm, sqn_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, euclNorm]

lemma cauchy_schwarz_sq {d : ℕ} (x y : Vec d) : vecDot x y ^ 2 ≤ sqn x * sqn y := by
  by_cases hy : sqn y = 0
  · have hy0 : y = 0 := (sqn_eq_zero_iff y).mp hy
    simp [hy0, vecDot_zero_right, sqn]
  · have hypos : 0 < sqn y := lt_of_le_of_ne (sqn_nonneg y) (Ne.symm hy)
    have h0 : 0 ≤ sqn (fun i => x i - (vecDot x y / sqn y) * y i) := sqn_nonneg _
    rw [sqn_sub_smul] at h0
    have hmul : 0 ≤ sqn y * (sqn x - 2 * (vecDot x y / sqn y) * vecDot x y +
        (vecDot x y / sqn y) ^ 2 * sqn y) := mul_nonneg hypos.le h0
    have hsimp : sqn y * (sqn x - 2 * (vecDot x y / sqn y) * vecDot x y +
        (vecDot x y / sqn y) ^ 2 * sqn y) = sqn x * sqn y - vecDot x y ^ 2 := by
      field_simp [hy]
      ring
    linarith

lemma abs_vecDot_le_one {d : ℕ} {x y : Vec d} (hx : sqn x = 1) (hy : sqn y = 1) :
    |vecDot x y| ≤ 1 := by
  have h : vecDot x y ^ 2 ≤ 1 := by
    simpa [hx, hy] using cauchy_schwarz_sq x y
  nlinarith [sq_abs (vecDot x y), abs_nonneg (vecDot x y)]

lemma sqn_radProj {d : ℕ} {f : Vec d} (hf : sqn f ≠ 0) : sqn (radProj f) = 1 := by
  unfold radProj
  rw [sqn_smul, inv_pow, euclNorm_sq, inv_mul_cancel₀ hf]

lemma euclNorm_radProj {d : ℕ} {f : Vec d} (hf : sqn f ≠ 0) : euclNorm (radProj f) = 1 := by
  rw [euclNorm, sqn_radProj hf, Real.sqrt_one]

lemma radProj_smul_pos {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Vec d) :
    radProj (fun i => a * x i) = radProj x := by
  funext i
  simp only [radProj, euclNorm_smul ha.le, mul_inv]
  field_simp [ha.ne']

lemma radProj_of_sqn_one {d : ℕ} {u : Vec d} (hu : sqn u = 1) : radProj u = u := by
  funext i
  simp [radProj, euclNorm, hu]

lemma euclNorm_smul_radProj {d : ℕ} {v : Vec d} (hv : v ≠ 0) :
    (fun i => euclNorm v * radProj v i) = v := by
  funext i
  have hpos : euclNorm v ≠ 0 := ((euclNorm_pos_iff v).mpr hv).ne'
  simp [radProj, mul_inv_cancel_left₀ hpos]

lemma abs_sinh_lt_cosh (δ : ℝ) : |Real.sinh δ| < Real.cosh δ := by
  have hcs := Real.cosh_sq_sub_sinh_sq δ
  have hc : 0 < Real.cosh δ := Real.cosh_pos δ
  nlinarith [sq_abs (Real.sinh δ), abs_nonneg (Real.sinh δ)]

lemma mamsKickDenom_pos {d : ℕ} (f u : Vec d) (ε : ℝ) (hu : sqn u = 1) :
    0 < mamsKickDenom f ε u := by
  unfold mamsKickDenom
  by_cases hf : sqn f = 0
  · have hf0 : euclNorm f = 0 := by rw [euclNorm, hf, Real.sqrt_zero]
    simp [mamsKickDelta, hf0]
  · have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
    have hc : |vecDot (mamsUnitForce f) u| ≤ 1 := abs_vecDot_le_one he hu
    have hsh : |Real.sinh (mamsKickDelta f ε)| < Real.cosh (mamsKickDelta f ε) :=
      abs_sinh_lt_cosh _
    have hprod : |vecDot (mamsUnitForce f) u * Real.sinh (mamsKickDelta f ε)| ≤
        |Real.sinh (mamsKickDelta f ε)| := by
      rw [abs_mul]
      nlinarith [abs_nonneg (Real.sinh (mamsKickDelta f ε))]
    linarith [neg_abs_le (vecDot (mamsUnitForce f) u * Real.sinh (mamsKickDelta f ε))]

lemma mamsKick_of_sqn_zero {d : ℕ} {f : Vec d} (hf : sqn f = 0) (ε : ℝ) (u : Vec d) :
    mamsKick f ε u = u := by
  have hf0 : euclNorm f = 0 := by rw [euclNorm, hf, Real.sqrt_zero]
  funext i
  simp [mamsKick, mamsKickDelta, hf0]

lemma mamsKickDenom_of_sqn_zero {d : ℕ} {f : Vec d} (hf : sqn f = 0) (ε : ℝ) (u : Vec d) :
    mamsKickDenom f ε u = 1 := by
  have hf0 : euclNorm f = 0 := by rw [euclNorm, hf, Real.sqrt_zero]
  simp [mamsKickDenom, mamsKickDelta, hf0]

/-! ## Section 2: Targets 1, 2, 3 (Spherical Kick Geometry) -/

/-- Target 1: exact spherical kick preserves `S^{d-1}`. -/
theorem mamsKickNormOne : Cascade.mamsKickNormOne := by
  intro d _hd f u ε hu
  by_cases hf : sqn f = 0
  · rw [mamsKick_of_sqn_zero hf, hu]
  · have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
    have hden : 0 < mamsKickDenom f ε u := mamsKickDenom_pos f u ε hu
    set δ := mamsKickDelta f ε
    set e := mamsUnitForce f
    set c := vecDot e u
    set denom := Real.cosh δ + c * Real.sinh δ
    set coeff := Real.sinh δ + c * (Real.cosh δ - 1)
    have hden_ne : denom ≠ 0 := hden.ne'
    have hcs : Real.cosh δ ^ 2 - Real.sinh δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq δ
    change sqn (fun i => (u i + coeff * e i) / denom) = 1
    rw [sqn_div, sqn_add_smul, hu, he, vecDot_comm u e]
    change (1 + 2 * coeff * c + coeff ^ 2 * 1) / denom ^ 2 = 1
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hden_ne)]
    dsimp only [denom, coeff]
    linear_combination (c ^ 2 - 1) * hcs

/-- Target 2: exact equivalence of the small-`δ` and hyperbolic-rapidity branches. -/
theorem mamsKickBranchEquiv : Cascade.mamsKickBranchEquiv := by
  intro d _hd f u ε hf hu hlt
  have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
  have hden_pos : 0 < mamsKickDenom f ε u := mamsKickDenom_pos f u ε hu
  set δ := mamsKickDelta f ε
  set e := mamsUnitForce f
  set c := vecDot e u
  set denom := Real.cosh δ + c * Real.sinh δ
  set coeff := Real.sinh δ + c * (Real.cosh δ - 1)
  have hden_ne : denom ≠ 0 := hden_pos.ne'
  have hc_lt1 : c < 1 := (abs_lt.mp hlt).2
  have hc_gt1 : -1 < c := (abs_lt.mp hlt).1
  set aHalf := (1 / 4 : ℝ) * sqn (fun i => u i + e i)
  set bHalf := (1 / 4 : ℝ) * sqn (fun i => u i - e i)
  have ha_eq : aHalf = (1 + c) / 2 := by
    have h := sqn_linear_comb 1 1 u e
    simp only [one_pow, one_mul, mul_one, hu, he, vecDot_comm u e] at h
    dsimp only [aHalf]
    rw [h]
    ring
  have hb_eq : bHalf = (1 - c) / 2 := by
    have h := sqn_linear_comb 1 (-1) u e
    simp only [one_pow, neg_sq, one_mul, neg_mul, mul_neg, mul_one, hu, he, vecDot_comm u e] at h
    have hsub : (fun i => u i - e i) = (fun i => u i + -e i) := by
      funext i; ring
    dsimp only [bHalf]
    rw [hsub, h]
    ring
  have ha_pos : 0 < aHalf := by rw [ha_eq]; linarith
  have hb_pos : 0 < bHalf := by rw [hb_eq]; linarith
  set uPerp : Vec d := fun i => u i - c * e i
  have huPerp_sqn : sqn uPerp = 1 - c ^ 2 := by
    dsimp only [uPerp]
    rw [sqn_sub_smul, hu, he, vecDot_comm u e]
    ring
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  set s0 := euclNorm uPerp
  have hs0_eq : s0 = Real.sqrt (1 - c ^ 2) := by
    rw [show s0 = Real.sqrt (sqn uPerp) from rfl, huPerp_sqn]
  have hs0_pos : 0 < s0 := by rw [hs0_eq]; exact Real.sqrt_pos.mpr h1c2_pos
  have hs0_ne : s0 ≠ 0 := hs0_pos.ne'
  have hs0_ab : s0 = 2 * Real.sqrt aHalf * Real.sqrt bHalf := by
    have h4 : 1 - c ^ 2 = 4 * (aHalf * bHalf) := by rw [ha_eq, hb_eq]; ring
    rw [hs0_eq, h4, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
      Real.sqrt_mul ha_pos.le, show Real.sqrt 4 = 2 by norm_num, mul_assoc]
  set η0 := (1 / 2 : ℝ) * Real.log (aHalf / bHalf)
  have hexp_η0 : Real.exp η0 = Real.sqrt aHalf / Real.sqrt bHalf := by
    have hr : Real.exp η0 = Real.sqrt (aHalf / bHalf) := by
      dsimp only [η0]
      rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos ha_pos hb_pos), ← Real.sqrt_eq_rpow]
    rw [hr, Real.sqrt_div ha_pos.le]
  have hexp_neg_η0 : Real.exp (-η0) = Real.sqrt bHalf / Real.sqrt aHalf := by
    rw [Real.exp_neg, hexp_η0, inv_div]
  have hsqa_ne : Real.sqrt aHalf ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsqb_ne : Real.sqrt bHalf ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hcosh_η0 : Real.cosh η0 = 1 / s0 := by
    rw [Real.cosh_eq, hexp_η0, hexp_neg_η0, hs0_ab]
    have h1 : Real.sqrt aHalf ^ 2 = aHalf := Real.sq_sqrt ha_pos.le
    have h2 : Real.sqrt bHalf ^ 2 = bHalf := Real.sq_sqrt hb_pos.le
    have hsum : aHalf + bHalf = 1 := by rw [ha_eq, hb_eq]; ring
    field_simp [hsqa_ne, hsqb_ne]
    nlinarith
  have hsinh_η0 : Real.sinh η0 = c / s0 := by
    rw [Real.sinh_eq, hexp_η0, hexp_neg_η0, hs0_ab]
    have h1 : Real.sqrt aHalf ^ 2 = aHalf := Real.sq_sqrt ha_pos.le
    have h2 : Real.sqrt bHalf ^ 2 = bHalf := Real.sq_sqrt hb_pos.le
    have hdiff : aHalf - bHalf = c := by rw [ha_eq, hb_eq]; ring
    field_simp [hsqa_ne, hsqb_ne]
    nlinarith
  have hcosh_η' : Real.cosh (η0 + δ) = denom / s0 := by
    rw [Real.cosh_add, hcosh_η0, hsinh_η0]
    dsimp only [denom]
    field_simp [hs0_ne]
  have hsinh_η' : Real.sinh (η0 + δ) = (c * Real.cosh δ + Real.sinh δ) / s0 := by
    rw [Real.sinh_add, hcosh_η0, hsinh_η0]
    field_simp [hs0_ne]
  have hc'_eq : Real.tanh (η0 + δ) = (c * Real.cosh δ + Real.sinh δ) / denom := by
    rw [Real.tanh_eq_sinh_div_cosh, hsinh_η', hcosh_η']
    field_simp [hs0_ne, hden_ne]
  have hscale_eq : (Real.cosh (η0 + δ))⁻¹ / s0 = 1 / denom := by
    rw [hcosh_η']
    field_simp [hs0_ne, hden_ne]
  have hlogD_eq : logAddExp (Real.log aHalf + δ) (Real.log bHalf - δ) = Real.log denom := by
    rw [Cascade.FunnelBasic.logAddExp_eq_log]
    congr 1
    rw [Real.exp_add, sub_eq_add_neg, Real.exp_add,
      Real.exp_log ha_pos, Real.exp_log hb_pos, ha_eq, hb_eq]
    dsimp only [denom]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  unfold mamsKickRapidity mamsKick mamsKickLogJac mamsKickDenom
  refine Prod.ext ?_ ?_
  · funext i
    dsimp only
    change ((Real.cosh (η0 + δ))⁻¹ / s0) * uPerp i + Real.tanh (η0 + δ) * e i =
      (u i + coeff * e i) / denom
    rw [hscale_eq, hc'_eq]
    dsimp only [uPerp, coeff]
    field_simp [hden_ne]
    ring
  · dsimp only
    change -((d : ℝ) - 1) * logAddExp (Real.log aHalf + δ) (Real.log bHalf - δ) =
      -((d : ℝ) - 1) * Real.log denom
    rw [hlogD_eq]

lemma mamsKick_neg_eps {d : ℕ} (f u : Vec d) (ε : ℝ) :
    mamsKick f (-ε) u = -mamsKick f ε (-u) := by
  funext i
  have hδ : mamsKickDelta f (-ε) = -mamsKickDelta f ε := by
    unfold mamsKickDelta; ring
  have hc : vecDot (mamsUnitForce f) (-u) = -vecDot (mamsUnitForce f) u :=
    vecDot_neg_right _ _
  simp only [mamsKick, Pi.neg_apply, hδ, Real.cosh_neg, Real.sinh_neg, hc]
  ring

lemma mamsKickDenom_neg_eps {d : ℕ} (f u : Vec d) (ε : ℝ) :
    mamsKickDenom f (-ε) u = mamsKickDenom f ε (-u) := by
  have hδ : mamsKickDelta f (-ε) = -mamsKickDelta f ε := by
    unfold mamsKickDelta; ring
  have hc : vecDot (mamsUnitForce f) (-u) = -vecDot (mamsUnitForce f) u :=
    vecDot_neg_right _ _
  simp only [mamsKickDenom, hδ, Real.cosh_neg, Real.sinh_neg, hc]
  ring

/-- Target 3: velocity-flip involution, inverse kick, and reciprocal denominators. -/
theorem mamsKickReversible : Cascade.mamsKickReversible := by
  intro d _hd f u ε hu
  by_cases hf : sqn f = 0
  · refine ⟨?_, ?_, ?_⟩
    · rw [mamsKick_of_sqn_zero hf, mamsKick_of_sqn_zero hf]
    · rw [mamsKick_of_sqn_zero hf, mamsKick_of_sqn_zero hf]
    · rw [mamsKickDenom_of_sqn_zero hf, mamsKickDenom_of_sqn_zero hf, mul_one]
  · have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
    have hden_pos : 0 < mamsKickDenom f ε u := mamsKickDenom_pos f u ε hu
    set δ := mamsKickDelta f ε
    set e := mamsUnitForce f
    set c := vecDot e u
    set denom := Real.cosh δ + c * Real.sinh δ
    set coeff := Real.sinh δ + c * (Real.cosh δ - 1)
    have hden_ne : denom ≠ 0 := hden_pos.ne'
    have hcs : Real.cosh δ ^ 2 - Real.sinh δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq δ
    have hdot : vecDot e (mamsKick f ε u) = (c * Real.cosh δ + Real.sinh δ) / denom := by
      have h1 : mamsKick f ε u = fun i => denom⁻¹ * (u i + coeff * e i) := by
        funext i; simp [mamsKick, denom, coeff, e, c, δ, div_eq_inv_mul]
      rw [h1, vecDot_smul_right, vecDot_add_right, vecDot_smul_right, vecDot_self, he]
      change denom⁻¹ * (c + coeff * 1) = (c * Real.cosh δ + Real.sinh δ) / denom
      dsimp only [coeff]
      field_simp [hden_ne]
      ring
    have hdot_neg : vecDot e (-mamsKick f ε u) = -(c * Real.cosh δ + Real.sinh δ) / denom := by
      rw [vecDot_neg_right, hdot]; ring
    have hprod_den : mamsKickDenom f ε u * mamsKickDenom f ε (-mamsKick f ε u) = 1 := by
      change denom * (Real.cosh δ + vecDot e (-mamsKick f ε u) * Real.sinh δ) = 1
      rw [hdot_neg]
      have h1 : denom * (Real.cosh δ + -(c * Real.cosh δ + Real.sinh δ) / denom * Real.sinh δ) =
          denom * Real.cosh δ - (c * Real.cosh δ + Real.sinh δ) * Real.sinh δ := by
        field_simp [hden_ne]
        ring
      rw [h1]
      dsimp only [denom]
      linear_combination hcs
    have hden2 : mamsKickDenom f ε (-mamsKick f ε u) = denom⁻¹ := by
      have := hprod_den
      change denom * mamsKickDenom f ε (-mamsKick f ε u) = 1 at this
      exact eq_inv_of_mul_eq_one_right this
    have hinv1 : mamsKick f ε (-mamsKick f ε u) = -u := by
      funext i
      change ((-mamsKick f ε u) i +
          (Real.sinh δ + vecDot e (-mamsKick f ε u) * (Real.cosh δ - 1)) * e i) /
          mamsKickDenom f ε (-mamsKick f ε u) = -u i
      rw [hden2, div_inv_eq_mul, hdot_neg]
      have hmi : (-mamsKick f ε u) i = -(u i + coeff * e i) / denom := by
        simp only [Pi.neg_apply, mamsKick, denom, coeff, e, c, δ]
        ring
      rw [hmi]
      have hnum : (-(u i + coeff * e i) / denom +
          (Real.sinh δ + -(c * Real.cosh δ + Real.sinh δ) / denom * (Real.cosh δ - 1)) * e i) *
          denom = -(u i + coeff * e i) +
            (denom * Real.sinh δ - (c * Real.cosh δ + Real.sinh δ) * (Real.cosh δ - 1)) * e i := by
        field_simp [hden_ne]
        ring
      rw [hnum]
      dsimp only [denom, coeff]
      linear_combination -(c * e i) * hcs
    have hinv2 : mamsKick f (-ε) (mamsKick f ε u) = u := by
      rw [mamsKick_neg_eps, hinv1, neg_neg]
    exact ⟨hinv1, hinv2, hprod_den⟩

/-! ## Section 3: Targets 5 & 6 (`O(d)`-Invariance and Refresh Norm Preservation) -/

lemma vecDot_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (x y : Vec d) :
    vecDot (Q *ᵥ x) (Q *ᵥ y) = vecDot x y := by
  have h1 : vecDot (Q *ᵥ x) (Q *ᵥ y) = dotProduct (Q *ᵥ x) (Q *ᵥ y) := rfl
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]
  rfl

lemma sqn_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (x : Vec d) :
    sqn (Q *ᵥ x) = sqn x := by
  rw [← vecDot_self, vecDot_mulVec_orth hQ, vecDot_self]

lemma euclNorm_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (x : Vec d) :
    euclNorm (Q *ᵥ x) = euclNorm x := by
  simp only [euclNorm, sqn_mulVec_orth hQ]

lemma gaussStd_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (x : Vec d) :
    gaussStd d (Q *ᵥ x) = gaussStd d x := by
  simp only [gaussStd, sqn_mulVec_orth hQ]

lemma radProj_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (x : Vec d) :
    radProj (Q *ᵥ x) = Q *ᵥ radProj x := by
  funext i
  have hsmul : Q *ᵥ radProj x = (euclNorm x)⁻¹ • (Q *ᵥ x) := by
    have hr : radProj x = (euclNorm x)⁻¹ • x := by
      funext j; simp [radProj, smul_eq_mul]
    rw [hr, Matrix.mulVec_smul]
  rw [hsmul]
  simp [radProj, euclNorm_mulVec_orth hQ, smul_eq_mul]

lemma orth_abs_det {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  have h : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith [sq Q.det]
  nlinarith [sq_abs Q.det, abs_nonneg Q.det]

lemma measurable_euclNorm (d : ℕ) : Measurable (euclNorm : Vec d → ℝ) :=
  (Real.continuous_sqrt.comp (Cascade.Normalization.continuous_sqn d)).measurable

lemma measurable_radProj (d : ℕ) : Measurable (radProj : Vec d → Vec d) := by
  refine Measurable.of_eval fun i => ?_
  exact ((measurable_euclNorm d).inv).mul (measurable_pi_apply i)

lemma measurePreserving_mulVec_orth_volume {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun u : Vec d => Q *ᵥ u)
      (volume : Measure (Vec d)) (volume : Measure (Vec d)) := by
  have hdet_abs : |Q.det| = 1 := orth_abs_det hQ
  have hdet_ne : LinearMap.det Q.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  refine ⟨(LinearMap.continuous_of_finiteDimensional Q.mulVecLin).measurable, ?_⟩
  change Measure.map Q.mulVecLin volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, Matrix.det_mulVecLin,
    abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]

lemma measurePreserving_mulVec_orth_stdGauss {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun u : Vec d => Q *ᵥ u) (stdGaussMeasure d) (stdGaussMeasure d) := by
  have hmp := measurePreserving_mulVec_orth_volume hQ
  have hQm : Measurable (fun u : Vec d => Q *ᵥ u) := hmp.measurable
  have hρm : Measurable (fun x : Vec d => ENNReal.ofReal (gaussStd d x)) :=
    (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  refine ⟨hQm, ?_⟩
  ext A hA
  rw [Measure.map_apply hQm hA, stdGaussMeasure, withDensity_apply _ (hQm hA), withDensity_apply _ hA]
  rw [← lintegral_indicator (hQm hA), ← lintegral_indicator hA]
  have hind : (fun x : Vec d => ((fun u => Q *ᵥ u) ⁻¹' A).indicator
      (fun x => ENNReal.ofReal (gaussStd d x)) x) =
      (fun x : Vec d => (A.indicator (fun y => ENNReal.ofReal (gaussStd d y))) (Q *ᵥ x)) := by
    funext x
    by_cases hx : Q *ᵥ x ∈ A
    · simp [Set.indicator, hx, gaussStd_mulVec_orth hQ]
    · simp [Set.indicator, hx]
  rw [hind]
  exact hmp.lintegral_comp (hρm.indicator hA)

/-- Target 5: `sphereUnif d` is invariant under every orthogonal matrix `Q ∈ O(d)`. -/
theorem mamsOrthogonalInvariant : Cascade.mamsOrthogonalInvariant := by
  intro d Q hQ
  have hmpG := measurePreserving_mulVec_orth_stdGauss hQ
  have hQm : Measurable (fun u : Vec d => Q *ᵥ u) := hmpG.measurable
  have hrm : Measurable (radProj : Vec d → Vec d) := measurable_radProj d
  refine ⟨hQm, ?_⟩
  unfold sphereUnif
  rw [Measure.map_map hQm hrm]
  have hcomp : (fun u : Vec d => Q *ᵥ u) ∘ radProj = radProj ∘ (fun u : Vec d => Q *ᵥ u) := by
    funext x
    exact (radProj_mulVec_orth hQ x).symm
  rw [hcomp, ← Measure.map_map hrm hQm, hmpG.map_eq]

/-- Target 6: `partial_spherical_refresh_signed` maps unit vectors and non-collinear `ξ`
back onto `S^{d-1}`. -/
theorem mamsRefreshNormOne : Cascade.mamsRefreshNormOne := by
  intro d c s u ξ hcs hu hperp
  set ξPerp : Vec d := fun i => ξ i - vecDot ξ u * u i
  have hdot : vecDot u ξPerp = 0 := by
    dsimp only [ξPerp]
    rw [vecDot_sub_right, vecDot_smul_right, vecDot_self, hu, vecDot_comm u ξ]
    ring
  have hnrm_ne : euclNorm ξPerp ≠ 0 := hperp
  have hsqn_perp : sqn ξPerp = euclNorm ξPerp ^ 2 := (euclNorm_sq ξPerp).symm
  unfold mamsPartialRefresh
  dsimp only [ξPerp] at hdot hnrm_ne hsqn_perp
  simp only [hnrm_ne, ↓reduceIte]
  rw [sqn_linear_comb, hu, hdot, hsqn_perp]
  have hnrm_pos : 0 < euclNorm (fun i => ξ i - vecDot ξ u * u i) :=
    lt_of_le_of_ne (euclNorm_nonneg _) hnrm_ne.symm
  field_simp [hnrm_ne]
  nlinarith

/-! ## Section 4: Target 4 (Exact Spherical Surface Jacobian of `mamsKick`) -/

section PolarAndKickJac

/-- Equivalence `EuclideanSpace ℝ (Fin d) ≃ᵐ Vec d` preserving Lebesgue measure. -/
private abbrev eLp (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ᵐ Vec d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

private lemma norm_eq_euclNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ = euclNorm (eLp d x) := by
  rw [EuclideanSpace.norm_eq, euclNorm, sqn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [eLp, Real.norm_eq_abs, sq_abs]

private lemma eLp_smul {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eLp d (r • x) = fun i => r * eLp d x i := by
  funext i
  simp [eLp]

private lemma isProbabilityMeasure_stdGauss (d : ℕ) :
    IsProbabilityMeasure (stdGaussMeasure d) := by
  constructor
  simp [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ,
    Cascade.Normalization.lintegral_gaussStd d]

private lemma volume_singleton_zero_vec {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (Vec d)) ({0} : Set (Vec d)) = 0 := by
  have hne : (⊥ : Submodule ℝ (Vec d)) ≠ ⊤ := by
    intro h
    have hfr := congrArg (fun s : Submodule ℝ (Vec d) => Module.finrank ℝ s) h
    simp only [finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
    omega
  simpa using Measure.addHaar_submodule (volume : Measure (Vec d)) (⊥ : Submodule ℝ (Vec d)) hne

private lemma volume_singleton_zero_eucl {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hne : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro h
    have hfr := congrArg (fun s : Submodule ℝ (EuclideanSpace ℝ (Fin d)) => Module.finrank ℝ s) h
    simp only [finrank_bot, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfr
    omega
  simpa using Measure.addHaar_submodule
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) hne

private lemma toSphere_isFiniteMeasure {d : ℕ} :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  constructor
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top measure_ball_lt_top

/-- Polar-coordinate factorization of `∫⁻ v : Vec d, F v ∂volume` for `d ≥ 1`. -/
private lemma lintegral_vec_polar {d : ℕ} (hd : 1 ≤ d) {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v : Vec d, F v ∂volume =
      ∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫⁻ r : ↑(Set.Ioi (0 : ℝ)), F (fun i => r.1 * eLp d u.1 i)
          ∂(Measure.volumeIoiPow (d - 1))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  have hmpLp : MeasurePreserving (eLp d) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← hmpLp.lintegral_comp hF]
  have hcompl_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∈ ({0}ᶜ : Set _) := by
    rw [ae_iff]
    simpa using volume_singleton_zero_eucl hd
  have hrest : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict ({0}ᶜ : Set _) = volume :=
    Measure.restrict_eq_self_of_ae_mem hcompl_ae
  conv_lhs => rw [← hrest]
  rw [← lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl]
  have hmpPol := Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  rw [hfinrank] at hmpPol
  let ePol := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).toMeasurableEquiv
  have hmpPolSymm : MeasurePreserving ePol.symm
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow (d - 1)))
      (Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    hmpPol.symm ePol
  have hFsub : Measurable fun x : ↑({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) => F (eLp d x.1) :=
    hF.comp ((eLp d).measurable.comp measurable_subtypeVal)
  rw [← hmpPolSymm.lintegral_comp hFsub]
  have hsimp : (fun p : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × ↑(Set.Ioi (0 : ℝ)) =>
      F (eLp d (ePol.symm p).1)) =
      fun p => F (fun i => p.2.1 * eLp d p.1.1 i) := by
    funext ⟨u, r⟩
    change F (eLp d ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm (u, r)).1) = _
    rw [homeomorphUnitSphereProd_symm_apply_coe, eLp_smul]
  rw [hsimp]
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :=
    toSphere_isFiniteMeasure
  have hprod_m : Measurable fun p :
      ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × ↑(Set.Ioi (0 : ℝ)) =>
      F (fun i => p.2.1 * eLp d p.1.1 i) := by
    refine hF.comp (Measurable.of_eval fun i => ?_)
    exact (measurable_subtypeVal.comp measurable_snd).mul
      ((measurable_pi_apply i).comp ((eLp d).measurable.comp (measurable_subtypeVal.comp measurable_fst)))
  exact lintegral_prod _ hprod_m.aemeasurable

private lemma sqn_eLp_unitSphere {d : ℕ}
    (u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sqn (eLp d u.1) = 1 := by
  have h1 : ‖u.1‖ = 1 := by simp
  rw [norm_eq_euclNorm] at h1
  rw [← euclNorm_sq, h1, one_pow]

/-- Radial integral of `1_{r ≤ a}` under `volumeIoiPow (d - 1)` is `a ^ d / d`. -/
private lemma lintegral_volumeIoiPow_Iic {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r : ↑(Set.Ioi (0 : ℝ)), (if r.1 ≤ a then (1 : ℝ≥0∞) else 0)
        ∂(Measure.volumeIoiPow (d - 1)) =
      ENNReal.ofReal (a ^ d / (d : ℝ)) := by
  unfold Measure.volumeIoiPow
  have hdens_m : Measurable fun r : ↑(Set.Ioi (0 : ℝ)) => ENNReal.ofReal (r.1 ^ (d - 1)) :=
    ENNReal.measurable_ofReal.comp ((measurable_subtypeVal).pow_const _)
  have hind_m : Measurable fun r : ↑(Set.Ioi (0 : ℝ)) => if r.1 ≤ a then (1 : ℝ≥0∞) else 0 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_subtypeVal measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_m hind_m]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * if r ≤ a then 1 else 0)]
  have hset : (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * if r ≤ a then 1 else 0) =
      (Set.Iic a).indicator (fun r => ENNReal.ofReal (r ^ (d - 1))) := by
    funext r
    by_cases hr : r ≤ a <;> simp [Set.indicator, hr]
  rw [hset, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] fun r : ℝ => r ^ (d - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _
  have hint : IntegrableOn (fun r : ℝ => r ^ (d - 1)) (Set.Ioc (0 : ℝ) a) volume :=
    (continuous_pow (d - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le ha.le, integral_pow]
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd1
  rw [hd1, zero_pow (by omega : d ≠ 0), sub_zero, hd_cast]

/-- `sphereUnif d` equals a positive finite scalar multiple of `volume.toSphere` pushed to `Vec d`. -/
private lemma lintegral_sphereUnif_eq_mul_toSphere {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ g : Vec d → ℝ≥0∞, Measurable g →
        ∫⁻ u, g u ∂(sphereUnif d) =
          (∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
            g (eLp d u.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) * C := by
  let C : ℝ≥0∞ :=
    ∫⁻ r : ↑(Set.Ioi (0 : ℝ)),
      ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * r.1 ^ 2))
      ∂(Measure.volumeIoiPow (d - 1))
  have hform : ∀ g : Vec d → ℝ≥0∞, Measurable g →
      ∫⁻ u, g u ∂(sphereUnif d) =
        (∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          g (eLp d u.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) * C := by
    intro g hg
    unfold sphereUnif stdGaussMeasure
    rw [lintegral_map hg (measurable_radProj d)]
    have hρm : Measurable fun x : Vec d => ENNReal.ofReal (gaussStd d x) :=
      (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
    change (∫⁻ a, (g ∘ radProj) a ∂(volume.withDensity fun x => ENNReal.ofReal (gaussStd d x))) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume hρm (hg.comp (measurable_radProj d))]
    simp only [Pi.mul_apply, Function.comp_apply]
    have hFm : Measurable fun x : Vec d =>
        ENNReal.ofReal (gaussStd d x) * g (radProj x) :=
      hρm.mul (hg.comp (measurable_radProj d))
    rw [lintegral_vec_polar hd hFm]
    have hinner : ∀ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫⁻ r : ↑(Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (gaussStd d (fun i => r.1 * eLp d u.1 i)) *
            g (radProj (fun i => r.1 * eLp d u.1 i))
          ∂(Measure.volumeIoiPow (d - 1)) =
        g (eLp d u.1) * C := by
      intro u
      have hu1 : sqn (eLp d u.1) = 1 := sqn_eLp_unitSphere u
      have hfun : (fun r : ↑(Set.Ioi (0 : ℝ)) =>
          ENNReal.ofReal (gaussStd d (fun i => r.1 * eLp d u.1 i)) *
            g (radProj (fun i => r.1 * eLp d u.1 i))) =
          fun r => g (eLp d u.1) *
            ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * r.1 ^ 2)) := by
        funext r
        rw [radProj_smul_pos r.2, radProj_of_sqn_one hu1, mul_comm]
        congr 2
        unfold gaussStd
        rw [sqn_smul, hu1, mul_one]
      rw [hfun]
      have hgm : Measurable fun r : ↑(Set.Ioi (0 : ℝ)) =>
          ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * r.1 ^ 2)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        exact measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul ((measurable_subtypeVal).pow_const 2)))
      rw [lintegral_const_mul _ hgm]
    simp_rw [hinner]
    have hgm_s : Measurable fun u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
        g (eLp d u.1) :=
      hg.comp ((eLp d).measurable.comp measurable_subtypeVal)
    rw [lintegral_mul_const _ hgm_s]
  have h1 : (∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      (1 : ℝ≥0∞) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) * C = 1 := by
    have h := hform (fun _ => 1) measurable_const
    have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
    have hs1 : ∫⁻ _u, (1 : ℝ≥0∞) ∂(sphereUnif d) = 1 := by
      unfold sphereUnif
      rw [lintegral_map measurable_const (measurable_radProj d), lintegral_one, measure_univ]
    rw [← h, hs1]
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hCtop : C ≠ ⊤ := by
    intro htop
    have hvol0 : (∫⁻ _u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        (1 : ℝ≥0∞) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [htop, ENNReal.mul_top hvol0] at h1
    exact ENNReal.top_ne_one h1
  exact ⟨C, hC0, hCtop, hform⟩

/-- Rank-1 matrix determinant lemma: `det (1 + e wᵀ) = 1 + ⟨e, w⟩`. -/
private lemma det_one_add_outer {d : ℕ} (e w : Vec d) :
    (1 + Matrix.of (fun i j : Fin d => e i * w j)).det = 1 + vecDot e w := by
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of (fun i _ => e i)
  let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ j => w j)
  have hAB : A * B = Matrix.of (fun i j : Fin d => e i * w j) := by
    ext i j
    simp [A, B, Matrix.mul_apply]
  have hBA : B * A = Matrix.of (fun _ _ : Fin 1 => vecDot e w) := by
    ext i j
    simp [A, B, Matrix.mul_apply, vecDot, mul_comm]
  rw [← hAB, Matrix.det_one_add_mul_comm, hBA, Matrix.det_fin_one]
  simp

/-- Cone lift of the spherical kick `B_ε`:
`L(v) = v + (sinh δ * ‖v‖ + (cosh δ - 1) * ⟨e, v⟩) e`. -/
private def kickCone {d : ℕ} (f : Vec d) (ε : ℝ) (v : Vec d) : Vec d :=
  let δ := mamsKickDelta f ε
  let e := mamsUnitForce f
  fun i => v i + (Real.sinh δ * euclNorm v + (Real.cosh δ - 1) * vecDot e v) * e i

private lemma kickCone_eq_smul_mamsKick {d : ℕ} {f v : Vec d} (ε : ℝ) (hv : v ≠ 0) :
    kickCone f ε v =
      fun i => (euclNorm v * mamsKickDenom f ε (radProj v)) * mamsKick f ε (radProj v) i := by
  have hu : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv)
  have hden_ne : mamsKickDenom f ε (radProj v) ≠ 0 := (mamsKickDenom_pos f _ ε hu).ne'
  have hr_ne : euclNorm v ≠ 0 := ((euclNorm_pos_iff v).mpr hv).ne'
  have hv_eq : ∀ i, v i = euclNorm v * radProj v i := fun i =>
    (congrFun (euclNorm_smul_radProj hv) i).symm
  have hdot : vecDot (mamsUnitForce f) v = euclNorm v * vecDot (mamsUnitForce f) (radProj v) := by
    have : v = fun i => euclNorm v * radProj v i := (euclNorm_smul_radProj hv).symm
    conv_lhs => rw [this]
    exact vecDot_smul_right _ _ _
  funext i
  set δ := mamsKickDelta f ε
  set e := mamsUnitForce f
  set c := vecDot e (radProj v)
  set D := Real.cosh δ + c * Real.sinh δ
  have hDne : D ≠ 0 := hden_ne
  change v i + (Real.sinh δ * euclNorm v + (Real.cosh δ - 1) * vecDot e v) * e i =
    (euclNorm v * D) * ((radProj v i + (Real.sinh δ + c * (Real.cosh δ - 1)) * e i) / D)
  rw [hv_eq i, hdot]
  field_simp [hDne]

private lemma euclNorm_kickCone {d : ℕ} (hd : 2 ≤ d) {f v : Vec d} (ε : ℝ) (hv : v ≠ 0) :
    euclNorm (kickCone f ε v) = euclNorm v * mamsKickDenom f ε (radProj v) := by
  have hu : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv)
  have hden_pos : 0 < mamsKickDenom f ε (radProj v) := mamsKickDenom_pos f _ ε hu
  have hr_pos : 0 < euclNorm v := (euclNorm_pos_iff v).mpr hv
  rw [kickCone_eq_smul_mamsKick ε hv, euclNorm_smul (mul_pos hr_pos hden_pos).le]
  have hk : sqn (mamsKick f ε (radProj v)) = 1 := mamsKickNormOne hd f (radProj v) ε hu
  have hkn : euclNorm (mamsKick f ε (radProj v)) = 1 := by rw [euclNorm, hk, Real.sqrt_one]
  rw [hkn, mul_one]

private lemma kickCone_ne_zero {d : ℕ} (hd : 2 ≤ d) {f v : Vec d} (ε : ℝ) (hv : v ≠ 0) :
    kickCone f ε v ≠ 0 := by
  have hu : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv)
  rw [← euclNorm_pos_iff, euclNorm_kickCone hd ε hv]
  exact mul_pos ((euclNorm_pos_iff v).mpr hv) (mamsKickDenom_pos f _ ε hu)

private lemma radProj_kickCone {d : ℕ} (hd : 2 ≤ d) {f v : Vec d} (ε : ℝ) (hv : v ≠ 0) :
    radProj (kickCone f ε v) = mamsKick f ε (radProj v) := by
  have hu : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv)
  have hpos : 0 < euclNorm v * mamsKickDenom f ε (radProj v) :=
    mul_pos ((euclNorm_pos_iff v).mpr hv) (mamsKickDenom_pos f _ ε hu)
  rw [kickCone_eq_smul_mamsKick ε hv, radProj_smul_pos hpos,
    radProj_of_sqn_one (mamsKickNormOne hd f (radProj v) ε hu)]

private lemma kickCone_left_inv {d : ℕ} (hd : 2 ≤ d) (f : Vec d) (ε : ℝ) {v : Vec d}
    (hv : v ≠ 0) :
    kickCone f (-ε) (kickCone f ε v) = v := by
  have hLv : kickCone f ε v ≠ 0 := kickCone_ne_zero hd ε hv
  have hu : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv)
  have hrev := mamsKickReversible hd f (radProj v) ε hu
  rw [kickCone_eq_smul_mamsKick (-ε) hLv, euclNorm_kickCone hd ε hv, radProj_kickCone hd ε hv,
    mamsKickDenom_neg_eps, hrev.2.1, mul_assoc, hrev.2.2, mul_one]
  exact euclNorm_smul_radProj hv

private lemma kickCone_right_inv {d : ℕ} (hd : 2 ≤ d) (f : Vec d) (ε : ℝ) {v : Vec d}
    (hv : v ≠ 0) :
    kickCone f ε (kickCone f (-ε) v) = v := by
  simpa using kickCone_left_inv hd f (-ε) hv

/-- Continuous linear functional `h ↦ vecDot a h`. -/
private def vecDotCLM {d : ℕ} (a : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, a i • ContinuousLinearMap.proj (R := ℝ) i

private lemma vecDotCLM_apply {d : ℕ} (a h : Vec d) : vecDotCLM a h = vecDot a h := by
  simp [vecDotCLM, vecDot, smul_eq_mul]

private lemma hasFDerivAt_vecDot {d : ℕ} (a x : Vec d) :
    HasFDerivAt (fun v : Vec d => vecDot a v) (vecDotCLM a) x := by
  have heq : (fun v : Vec d => vecDot a v) = fun v => vecDotCLM a v := by
    funext v; exact (vecDotCLM_apply a v).symm
  rw [heq]
  exact (vecDotCLM a).hasFDerivAt

private lemma hasFDerivAt_sqn {d : ℕ} (x : Vec d) :
    HasFDerivAt (sqn : Vec d → ℝ) ((2 : ℝ) • vecDotCLM x) x := by
  have h : (sqn : Vec d → ℝ) = fun v => ∑ i : Fin d, (v i) ^ 2 := rfl
  rw [h]
  have hterm : ∀ i : Fin d,
      HasFDerivAt (fun v : Vec d => v i ^ 2)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) i) x := by
    intro i
    have hp : HasFDerivAt (fun v : Vec d => v i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
      hasFDerivAt_apply i x
    have hsq : HasFDerivAt (fun v : Vec d => v i ^ 2)
        (x i • ContinuousLinearMap.proj (R := ℝ) i + x i • ContinuousLinearMap.proj (R := ℝ) i) x := by
      have hmul := hp.fun_mul hp
      simpa [sq] using hmul
    have hlin : (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i =
        x i • ContinuousLinearMap.proj (R := ℝ) i + x i • ContinuousLinearMap.proj (R := ℝ) i := by
      ext h
      simp [smul_eq_mul]
      ring
    rwa [← hlin] at hsq
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  have hlin : (2 : ℝ) • vecDotCLM x = ∑ i : Fin d, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) i := by
    ext h
    simp [vecDotCLM, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rwa [← hlin] at hsum

private lemma hasFDerivAt_euclNorm {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    HasFDerivAt (euclNorm : Vec d → ℝ) (vecDotCLM (radProj x)) x := by
  have hsq_pos : 0 < sqn x := (sqn_pos_iff x).mpr hx
  have hsqrt := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt x (hasFDerivAt_sqn x)
  have hlin : vecDotCLM (radProj x) = (1 / (2 * Real.sqrt (sqn x))) • ((2 : ℝ) • vecDotCLM x) := by
    ext h
    have hr_ne : euclNorm x ≠ 0 := ((euclNorm_pos_iff x).mpr hx).ne'
    rw [vecDotCLM_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, vecDotCLM_apply, smul_eq_mul]
    have hrad : vecDot (radProj x) h = (euclNorm x)⁻¹ * vecDot x h := by
      unfold radProj
      exact vecDot_smul_left _ _ _
    rw [hrad]
    change (euclNorm x)⁻¹ * vecDot x h = 1 / (2 * euclNorm x) * (2 * vecDot x h)
    field_simp [hr_ne]
  rwa [← hlin] at hcomp

/-- Derivative linear map of `kickCone f ε` at `v ≠ 0`: `h ↦ h + ⟨w, h⟩ e`. -/
private def kickConeDeriv {d : ℕ} (f : Vec d) (ε : ℝ) (v : Vec d) : Vec d →L[ℝ] Vec d :=
  let δ := mamsKickDelta f ε
  let e := mamsUnitForce f
  let w : Vec d := fun j => Real.sinh δ * radProj v j + (Real.cosh δ - 1) * e j
  (Matrix.toLin' (1 + Matrix.of (fun i j : Fin d => e i * w j))).toContinuousLinearMap

private lemma hasFDerivAt_kickCone {d : ℕ} (f : Vec d) (ε : ℝ) {v : Vec d} (hv : v ≠ 0) :
    HasFDerivAt (kickCone f ε) (kickConeDeriv f ε v) v := by
  set δ := mamsKickDelta f ε
  set e := mamsUnitForce f
  have hscalar : HasFDerivAt
      (fun x : Vec d => Real.sinh δ * euclNorm x + (Real.cosh δ - 1) * vecDot e x)
      (Real.sinh δ • vecDotCLM (radProj v) + (Real.cosh δ - 1) • vecDotCLM e) v :=
    ((hasFDerivAt_euclNorm hv).const_mul (Real.sinh δ)).add
      ((hasFDerivAt_vecDot e v).const_mul (Real.cosh δ - 1))
  have hcoord : ∀ i : Fin d,
      HasFDerivAt (fun x : Vec d => kickCone f ε x i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (kickConeDeriv f ε v)) v := by
    intro i
    have h1 : HasFDerivAt (fun x : Vec d => x i) (ContinuousLinearMap.proj (R := ℝ) i) v :=
      hasFDerivAt_apply i v
    have h2 : HasFDerivAt
        (fun x : Vec d => (Real.sinh δ * euclNorm x + (Real.cosh δ - 1) * vecDot e x) * e i)
        (e i • (Real.sinh δ • vecDotCLM (radProj v) + (Real.cosh δ - 1) • vecDotCLM e)) v := by
      simpa [mul_comm] using hscalar.const_mul (e i)
    have h12 : HasFDerivAt (fun x : Vec d => kickCone f ε x i)
        (ContinuousLinearMap.proj (R := ℝ) i +
          e i • (Real.sinh δ • vecDotCLM (radProj v) + (Real.cosh δ - 1) • vecDotCLM e)) v :=
      h1.add h2
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp (kickConeDeriv f ε v) =
        ContinuousLinearMap.proj (R := ℝ) i +
          e i • (Real.sinh δ • vecDotCLM (radProj v) + (Real.cosh δ - 1) • vecDotCLM e) := by
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        add_apply, FunLike.coe_smul, Pi.smul_apply, vecDotCLM_apply, kickConeDeriv,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, smul_eq_mul, vecDot]
      have hsum : ∑ j : Fin d,
          mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * radProj v j +
            (Real.cosh (mamsKickDelta f ε) - 1) * mamsUnitForce f j) * h j =
          mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * ∑ j : Fin d, radProj v j * h j +
            (Real.cosh (mamsKickDelta f ε) - 1) * ∑ j : Fin d, mamsUnitForce f j * h j) := by
        have hterm : ∀ j : Fin d,
            mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * radProj v j +
              (Real.cosh (mamsKickDelta f ε) - 1) * mamsUnitForce f j) * h j =
            (mamsUnitForce f i * Real.sinh (mamsKickDelta f ε)) * (radProj v j * h j) +
            (mamsUnitForce f i * (Real.cosh (mamsKickDelta f ε) - 1)) * (mamsUnitForce f j * h j) :=
          fun j => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      change h i + ∑ j : Fin d,
          mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * radProj v j +
            (Real.cosh (mamsKickDelta f ε) - 1) * mamsUnitForce f j) * h j =
        h i + mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * ∑ j : Fin d, radProj v j * h j +
            (Real.cosh (mamsKickDelta f ε) - 1) * ∑ j : Fin d, mamsUnitForce f j * h j)
      rw [hsum]
    rwa [← hlin] at h12
  exact hasFDerivAt_pi.mpr hcoord

private lemma det_kickConeDeriv {d : ℕ} {f v : Vec d} (hf : sqn f ≠ 0) (ε : ℝ) :
    (kickConeDeriv f ε v).det = mamsKickDenom f ε (radProj v) := by
  have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
  have hdet : (kickConeDeriv f ε v).det =
      (1 + Matrix.of (fun i j : Fin d =>
        mamsUnitForce f i * (Real.sinh (mamsKickDelta f ε) * radProj v j +
          (Real.cosh (mamsKickDelta f ε) - 1) * mamsUnitForce f j))).det := by
    unfold kickConeDeriv
    dsimp only
    exact Matrix.det_mulVecLin _
  rw [hdet, det_one_add_outer, vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
    vecDot_self, he]
  unfold mamsKickDenom
  ring

/-- Target 4: exact spherical surface change-of-variables for `mamsKick`. -/
theorem mamsKickSphericalJacobian : Cascade.mamsKickSphericalJacobian := by
  intro d hd f ε g hg
  by_cases hf : sqn f = 0
  · have hfun : (fun u : Vec d =>
        g (mamsKick f ε u) * ENNReal.ofReal (Real.exp (mamsKickLogJac f ε u))) = g := by
      funext u
      rw [mamsKick_of_sqn_zero hf, mamsKickLogJac, mamsKickDenom_of_sqn_zero hf,
        Real.log_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    rw [hfun]
  · have hd1 : 1 ≤ d := by omega
    obtain ⟨C, hC0, hCtop, hsph⟩ := lintegral_sphereUnif_eq_mul_toSphere hd1
    have hdot_m : Measurable fun u : Vec d => vecDot (mamsUnitForce f) u := by
      unfold vecDot
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
    have hK_meas : Measurable (mamsKick f ε) := by
      refine Measurable.of_eval fun i => ?_
      have hden_m : Measurable fun u : Vec d =>
          Real.cosh (mamsKickDelta f ε) + vecDot (mamsUnitForce f) u * Real.sinh (mamsKickDelta f ε) :=
        measurable_const.add (hdot_m.mul measurable_const)
      have hcoeff_m : Measurable fun u : Vec d =>
          Real.sinh (mamsKickDelta f ε) + vecDot (mamsUnitForce f) u * (Real.cosh (mamsKickDelta f ε) - 1) :=
        measurable_const.add (hdot_m.mul measurable_const)
      exact ((measurable_pi_apply i).add (hcoeff_m.mul measurable_const)).div hden_m
    have hLJ_meas : Measurable (mamsKickLogJac f ε) := by
      unfold mamsKickLogJac mamsKickDenom
      exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add (hdot_m.mul measurable_const)))
    have hlhs_m : Measurable fun u : Vec d =>
        g (mamsKick f ε u) * ENNReal.ofReal (Real.exp (mamsKickLogJac f ε u)) :=
      (hg.comp hK_meas).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hLJ_meas))
    rw [hsph _ hlhs_m, hsph _ hg]
    congr 1
    -- Define the pull-back of the punctured unit ball under `kickCone f ε`.
    let S : Set (Vec d) := {v : Vec d | v ≠ 0 ∧ euclNorm (kickCone f ε v) ≤ 1}
    let B : Set (Vec d) := {w : Vec d | w ≠ 0 ∧ euclNorm w ≤ 1}
    have hL_meas : Measurable (kickCone f ε) := by
      refine Measurable.of_eval fun i => ?_
      exact (measurable_pi_apply i).add
        (((measurable_const.mul (measurable_euclNorm d)).add
          (measurable_const.mul hdot_m)).mul measurable_const)
    have hS_meas : MeasurableSet S :=
      (measurableSet_singleton (0 : Vec d)).compl.inter
        (measurableSet_le ((measurable_euclNorm d).comp hL_meas) measurable_const)
    have hB_meas : MeasurableSet B :=
      (measurableSet_singleton (0 : Vec d)).compl.inter
        (measurableSet_le (measurable_euclNorm d) measurable_const)
    have hIm : kickCone f ε '' S = B := by
      ext w
      constructor
      · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
        exact ⟨kickCone_ne_zero hd ε hv0, hv1⟩
      · rintro ⟨hw0, hw1⟩
        refine ⟨kickCone f (-ε) w, ⟨kickCone_ne_zero hd (-ε) hw0, ?_⟩,
          kickCone_right_inv hd f ε hw0⟩
        rw [kickCone_right_inv hd f ε hw0]
        exact hw1
    have hInj : Set.InjOn (kickCone f ε) S := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 := congrArg (kickCone f (-ε)) heq
      rwa [kickCone_left_inv hd f ε hv₁.1, kickCone_left_inv hd f ε hv₂.1] at h1
    have hDeriv : ∀ v ∈ S, HasFDerivWithinAt (kickCone f ε) (kickConeDeriv f ε v) S v :=
      fun v hv => (hasFDerivAt_kickCone f ε hv.1).hasFDerivWithinAt
    -- Apply change of variables to `w ↦ g (radProj w)` on `B = kickCone '' S`.
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure (Vec d)) hS_meas hDeriv hInj (fun w => g (radProj w))
    rw [hIm] at hcov
    -- Compute the `B` integral via polar coordinates.
    have hB_eq : ∫⁻ w in B, g (radProj w) ∂volume =
        (∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          g (eLp d u.1) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) *
        ENNReal.ofReal (1 / (d : ℝ)) := by
      rw [← lintegral_indicator hB_meas]
      have hBm : Measurable (B.indicator (fun w : Vec d => g (radProj w))) :=
        (hg.comp (measurable_radProj d)).indicator hB_meas
      rw [lintegral_vec_polar hd1 hBm]
      have hinner : ∀ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          ∫⁻ r : ↑(Set.Ioi (0 : ℝ)),
            B.indicator (fun w : Vec d => g (radProj w)) (fun i => r.1 * eLp d u.1 i)
            ∂(Measure.volumeIoiPow (d - 1)) =
          g (eLp d u.1) * ENNReal.ofReal (1 / (d : ℝ)) := by
        intro u
        have hu1 : sqn (eLp d u.1) = 1 := sqn_eLp_unitSphere u
        have hun0 : eLp d u.1 ≠ 0 := by
          intro h0; rw [h0, (sqn_eq_zero_iff 0).mpr rfl] at hu1; norm_num at hu1
        have hfun : (fun r : ↑(Set.Ioi (0 : ℝ)) =>
            B.indicator (fun w : Vec d => g (radProj w)) (fun i => r.1 * eLp d u.1 i)) =
            fun r => g (eLp d u.1) * (if r.1 ≤ 1 then 1 else 0) := by
          funext r
          have hrpos : 0 < r.1 := r.2
          have hne : (fun i => r.1 * eLp d u.1 i) ≠ 0 := by
            rw [← euclNorm_pos_iff, euclNorm_smul hrpos.le, euclNorm, hu1, Real.sqrt_one, mul_one]
            exact hrpos
          have hnrm : euclNorm (fun i => r.1 * eLp d u.1 i) = r.1 := by
            rw [euclNorm_smul hrpos.le, euclNorm, hu1, Real.sqrt_one, mul_one]
          by_cases hr1 : r.1 ≤ 1
          · have hmem : (fun i => r.1 * eLp d u.1 i) ∈ B := ⟨hne, by rwa [hnrm]⟩
            rw [Set.indicator_of_mem hmem, radProj_smul_pos hrpos, radProj_of_sqn_one hu1]
            simp only [hr1, ↓reduceIte, mul_one]
          · have hmem : (fun i => r.1 * eLp d u.1 i) ∉ B := by
              intro h; exact hr1 (hnrm ▸ h.2)
            rw [Set.indicator_of_notMem hmem]
            simp only [hr1, ↓reduceIte, mul_zero]
        rw [hfun]
        have hind_m : Measurable fun r : ↑(Set.Ioi (0 : ℝ)) => if r.1 ≤ 1 then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const)
            measurable_const measurable_const
        rw [lintegral_const_mul _ hind_m, lintegral_volumeIoiPow_Iic hd1 zero_lt_one, one_pow]
      simp_rw [hinner]
      have hgm_s : Measurable fun u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
          g (eLp d u.1) :=
        hg.comp ((eLp d).measurable.comp measurable_subtypeVal)
      rw [lintegral_mul_const _ hgm_s]
    -- Compute the `S` integral via polar coordinates.
    have hS_eq : ∫⁻ v in S,
        ENNReal.ofReal |(kickConeDeriv f ε v).det| * g (radProj (kickCone f ε v)) ∂volume =
        (∫⁻ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          g (mamsKick f ε (eLp d u.1)) *
            ENNReal.ofReal (Real.exp (mamsKickLogJac f ε (eLp d u.1)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) *
        ENNReal.ofReal (1 / (d : ℝ)) := by
      have hcongr : Set.EqOn
          (fun v : Vec d => ENNReal.ofReal |(kickConeDeriv f ε v).det| * g (radProj (kickCone f ε v)))
          (fun v : Vec d => ENNReal.ofReal (mamsKickDenom f ε (radProj v)) * g (mamsKick f ε (radProj v)))
          S := by
        intro v hv
        have hu1 : sqn (radProj v) = 1 := sqn_radProj (mt (sqn_eq_zero_iff v).mp hv.1)
        have hden_pos : 0 < mamsKickDenom f ε (radProj v) := mamsKickDenom_pos f _ ε hu1
        dsimp only
        rw [det_kickConeDeriv hf ε, abs_of_pos hden_pos, radProj_kickCone hd ε hv.1]
      rw [setLIntegral_congr_fun hS_meas hcongr, ← lintegral_indicator hS_meas]
      have hD_meas : Measurable fun v : Vec d => mamsKickDenom f ε (radProj v) := by
        unfold mamsKickDenom
        exact measurable_const.add ((hdot_m.comp (measurable_radProj d)).mul measurable_const)
      have hSm : Measurable (S.indicator fun v : Vec d =>
          ENNReal.ofReal (mamsKickDenom f ε (radProj v)) * g (mamsKick f ε (radProj v))) :=
        ((ENNReal.measurable_ofReal.comp hD_meas).mul
          (hg.comp (hK_meas.comp (measurable_radProj d)))).indicator hS_meas
      rw [lintegral_vec_polar hd1 hSm]
      have hinner : ∀ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          ∫⁻ r : ↑(Set.Ioi (0 : ℝ)),
            S.indicator (fun v : Vec d =>
              ENNReal.ofReal (mamsKickDenom f ε (radProj v)) * g (mamsKick f ε (radProj v)))
              (fun i => r.1 * eLp d u.1 i)
            ∂(Measure.volumeIoiPow (d - 1)) =
          (g (mamsKick f ε (eLp d u.1)) *
            ENNReal.ofReal (Real.exp (mamsKickLogJac f ε (eLp d u.1)))) *
          ENNReal.ofReal (1 / (d : ℝ)) := by
        intro u
        have hu1 : sqn (eLp d u.1) = 1 := sqn_eLp_unitSphere u
        set D := mamsKickDenom f ε (eLp d u.1)
        have hDpos : 0 < D := mamsKickDenom_pos f _ ε hu1
        have hDinv_pos : 0 < D⁻¹ := inv_pos.mpr hDpos
        have hfun : (fun r : ↑(Set.Ioi (0 : ℝ)) =>
            S.indicator (fun v : Vec d =>
              ENNReal.ofReal (mamsKickDenom f ε (radProj v)) * g (mamsKick f ε (radProj v)))
              (fun i => r.1 * eLp d u.1 i)) =
            fun r => (ENNReal.ofReal D * g (mamsKick f ε (eLp d u.1))) *
              (if r.1 ≤ D⁻¹ then 1 else 0) := by
          funext r
          have hrpos : 0 < r.1 := r.2
          have hne : (fun i => r.1 * eLp d u.1 i) ≠ 0 := by
            rw [← euclNorm_pos_iff, euclNorm_smul hrpos.le, euclNorm, hu1, Real.sqrt_one, mul_one]
            exact hrpos
          have hrad : radProj (fun i => r.1 * eLp d u.1 i) = eLp d u.1 := by
            rw [radProj_smul_pos hrpos, radProj_of_sqn_one hu1]
          have hnrmL : euclNorm (kickCone f ε (fun i => r.1 * eLp d u.1 i)) = r.1 * D := by
            rw [euclNorm_kickCone hd ε hne, euclNorm_smul hrpos.le, euclNorm, hu1, Real.sqrt_one,
              mul_one, hrad]
          have hle_iff : r.1 * D ≤ 1 ↔ r.1 ≤ D⁻¹ := by
            rw [← le_div_iff₀ hDpos, one_div]
          by_cases hrD : r.1 ≤ D⁻¹
          · have hmem : (fun i => r.1 * eLp d u.1 i) ∈ S :=
              ⟨hne, by rw [hnrmL]; exact hle_iff.mpr hrD⟩
            rw [Set.indicator_of_mem hmem, hrad]
            simp only [hrD, ↓reduceIte, mul_one]
            rfl
          · have hmem : (fun i => r.1 * eLp d u.1 i) ∉ S := by
              intro h; exact hrD (hle_iff.mp (hnrmL ▸ h.2))
            rw [Set.indicator_of_notMem hmem]
            simp only [hrD, ↓reduceIte, mul_zero]
        rw [hfun]
        have hind_m : Measurable fun r : ↑(Set.Ioi (0 : ℝ)) => if r.1 ≤ D⁻¹ then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const)
            measurable_const measurable_const
        rw [lintegral_const_mul _ hind_m, lintegral_volumeIoiPow_Iic hd1 hDinv_pos]
        -- Combine `ENNReal.ofReal D * ENNReal.ofReal (D⁻¹ ^ d / d)`.
        have hscalar : D * (D⁻¹ ^ d / (d : ℝ)) =
            Real.exp (mamsKickLogJac f ε (eLp d u.1)) * (1 / (d : ℝ)) := by
          have hexp : Real.exp (mamsKickLogJac f ε (eLp d u.1)) = D⁻¹ ^ (d - 1) := by
            unfold mamsKickLogJac
            change Real.exp (-((d : ℝ) - 1) * Real.log D) = D⁻¹ ^ (d - 1)
            have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hd1, Nat.cast_one]
            rw [hcast, neg_mul, ← mul_neg, ← Real.log_inv, mul_comm, Real.exp_mul,
              Real.exp_log hDinv_pos, Real.rpow_natCast]
          rw [hexp]
          have hpow : D⁻¹ ^ d = D⁻¹ ^ (d - 1) * D⁻¹ := by
            conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
          rw [hpow]
          field_simp [hDpos.ne']
        rw [mul_comm (ENNReal.ofReal D), mul_assoc, ← ENNReal.ofReal_mul hDpos.le, hscalar,
          ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
      simp_rw [hinner]
      have hgm_s : Measurable fun u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
          g (mamsKick f ε (eLp d u.1)) *
            ENNReal.ofReal (Real.exp (mamsKickLogJac f ε (eLp d u.1))) :=
        hlhs_m.comp ((eLp d).measurable.comp measurable_subtypeVal)
      rw [lintegral_mul_const _ hgm_s]
    -- Cancel the nonzero finite factor `ENNReal.ofReal (1 / d)`.
    have hfac_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    have hfac0 : ENNReal.ofReal (1 / (d : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hfac_pos).ne'
    have hfactop : ENNReal.ofReal (1 / (d : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hB_eq, hS_eq] at hcov
    exact (ENNReal.mul_left_inj hfac0 hfactop).mp hcov.symm

end PolarAndKickJac

/-! ## Section 5: Target 7 (`Unif(S^{d-1})`-Invariance of `mamsPartialRefresh`) -/

section PartialRefreshInv

/-- Orthogonal component `Y_⊥ = Y - ⟨Y, radProj X⟩ radProj X`. -/
private def perpComp {d : ℕ} (X Y : Vec d) : Vec d :=
  let u := radProj X
  fun i => Y i - vecDot Y u * u i

/-- Full-measure open set `U = {(X, Y) | sqn X ≠ 0 ∧ sqn (perpComp X Y) ≠ 0}`. -/
private def refreshOpenSet (d : ℕ) : Set (Vec d × Vec d) :=
  {p : Vec d × Vec d | 0 < sqn p.1 ∧ 0 < sqn (perpComp p.1 p.2)}

/-- Explicit measure-preserving involution on `(X, Y) ∈ ℝ^d × ℝ^d` implementing
`mamsPartialRefresh c s` on the spherical component of `X`:
`(X, Y) ↦ (‖X‖ u', ⟨Y, u⟩ u' + ‖Y_⊥‖ w')`
where `u = radProj X`, `w = radProj Y_⊥`, `u' = c u + s w`, `w' = s u - c w`. -/
private def refreshInvolution {d : ℕ} (c s : ℝ) (p : Vec d × Vec d) : Vec d × Vec d :=
  let X := p.1
  let Y := p.2
  let r := euclNorm X
  let u := radProj X
  let t := vecDot Y u
  let Yp := perpComp X Y
  let ρ := euclNorm Yp
  let w := radProj Yp
  let u' : Vec d := fun i => c * u i + s * w i
  let w' : Vec d := fun i => s * u i - c * w i
  (fun i => r * u' i, fun i => t * u' i + ρ * w' i)

private lemma continuousOn_radProj {d : ℕ} :
    ContinuousOn (radProj : Vec d → Vec d) {x : Vec d | 0 < sqn x} := by
  refine continuousOn_pi.mpr fun i => ?_
  have hnorm : Continuous (euclNorm : Vec d → ℝ) :=
    Real.continuous_sqrt.comp (Cascade.Normalization.continuous_sqn d)
  have hne : ∀ x ∈ {x : Vec d | 0 < sqn x}, euclNorm x ≠ 0 := by
    intro x hx
    exact (Real.sqrt_pos.mpr hx).ne'
  exact (hnorm.continuousOn.inv₀ hne).mul (continuous_apply i).continuousOn

private lemma isOpen_refreshOpenSet (d : ℕ) : IsOpen (refreshOpenSet d) := by
  have hU1 : IsOpen {p : Vec d × Vec d | 0 < sqn p.1} :=
    isOpen_lt continuous_const ((Cascade.Normalization.continuous_sqn d).comp continuous_fst)
  have hperp_cont : ContinuousOn (fun p : Vec d × Vec d => perpComp p.1 p.2)
      {p : Vec d × Vec d | 0 < sqn p.1} := by
    have hrad : ContinuousOn (fun p : Vec d × Vec d => radProj p.1)
        {p : Vec d × Vec d | 0 < sqn p.1} :=
      continuousOn_radProj.comp continuous_fst.continuousOn (fun p hp => hp)
    have hdot : ContinuousOn (fun p : Vec d × Vec d => vecDot p.2 (radProj p.1))
        {p : Vec d × Vec d | 0 < sqn p.1} := by
      unfold vecDot
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin d))
        (by simpa using continuousOn_const) fun j s hjs ih => ?_
      simp only [Finset.sum_insert hjs]
      refine ContinuousOn.add ?_ ih
      exact ((continuous_apply j).comp continuous_snd).continuousOn.mul
        ((continuous_apply j).continuousOn.comp hrad (fun _ _ => Set.mem_univ _))
    refine continuousOn_pi.mpr fun i => ?_
    exact ((continuous_apply i).comp continuous_snd).continuousOn.sub
      (hdot.mul ((continuous_apply i).continuousOn.comp hrad (fun _ _ => Set.mem_univ _)))
  have hsqn_cont : ContinuousOn (fun p : Vec d × Vec d => sqn (perpComp p.1 p.2))
      {p : Vec d × Vec d | 0 < sqn p.1} :=
    (Cascade.Normalization.continuous_sqn d).continuousOn.comp hperp_cont
      (fun _ _ => Set.mem_univ _)
  have hpre : refreshOpenSet d =
      {p : Vec d × Vec d | 0 < sqn p.1} ∩
        (fun p : Vec d × Vec d => sqn (perpComp p.1 p.2)) ⁻¹' Set.Ioi 0 := by
    ext p; simp [refreshOpenSet]
  rw [hpre]
  exact hsqn_cont.isOpen_inter_preimage hU1 isOpen_Ioi

private lemma ae_mem_refreshOpenSet {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ p : Vec d × Vec d ∂((volume : Measure (Vec d)).prod volume), p ∈ refreshOpenSet d := by
  have hd1 : 1 ≤ d := by omega
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : Vec d × Vec d => p ∈ refreshOpenSet d)
    (isOpen_refreshOpenSet d).measurableSet).mpr ?_
  have hX_ae : ∀ᵐ X : Vec d ∂volume, X ≠ 0 := by
    rw [ae_iff]
    simpa using volume_singleton_zero_vec hd1
  filter_upwards [hX_ae] with X hX
  have hXsq : 0 < sqn X := (sqn_pos_iff X).mpr hX
  set u := radProj X
  have hu1 : sqn u = 1 := sqn_radProj hXsq.ne'
  have hune : u ≠ 0 := by
    intro h0; rw [h0, (sqn_eq_zero_iff 0).mpr rfl] at hu1; norm_num at hu1
  let L : Submodule ℝ (Vec d) := Submodule.span ℝ {u}
  have hL_ne : L ≠ ⊤ := by
    intro htop
    have hfr1 : Module.finrank ℝ L = 1 := finrank_span_singleton hune
    have hfrd : Module.finrank ℝ L = d := by
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  have hY_ae : ∀ᵐ Y : Vec d ∂volume, Y ∉ (L : Set (Vec d)) := by
    rw [ae_iff]
    simpa using Measure.addHaar_submodule (volume : Measure (Vec d)) L hL_ne
  filter_upwards [hY_ae] with Y hY
  refine ⟨hXsq, ?_⟩
  by_contra hnot
  have hperp0 : sqn (perpComp X Y) = 0 := le_antisymm (not_lt.mp hnot) (sqn_nonneg _)
  have hp0 : perpComp X Y = 0 := (sqn_eq_zero_iff _).mp hperp0
  have hYeq : Y = vecDot Y u • u := by
    funext i
    have hi := congrFun hp0 i
    simp only [perpComp, Pi.zero_apply, sub_eq_zero] at hi
    simpa [Pi.smul_def, smul_eq_mul] using hi
  exact hY (hYeq ▸ Submodule.smul_mem L _ (Submodule.subset_span rfl))

private lemma perpComp_dot_radProj {d : ℕ} {X : Vec d} (hX : 0 < sqn X) (Y : Vec d) :
    vecDot (perpComp X Y) (radProj X) = 0 := by
  have hu1 : sqn (radProj X) = 1 := sqn_radProj hX.ne'
  unfold perpComp
  rw [vecDot_sub_left, vecDot_smul_left, vecDot_self, hu1, mul_one, sub_self]

private lemma refreshInvolution_mem_and_inv {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Vec d × Vec d} (hp : p ∈ refreshOpenSet d) :
    refreshInvolution c s p ∈ refreshOpenSet d ∧
      refreshInvolution c s (refreshInvolution c s p) = p ∧
      sqn (refreshInvolution c s p).1 = sqn p.1 ∧
      sqn (refreshInvolution c s p).2 = sqn p.2 := by
  rcases p with ⟨X, Y⟩
  rcases hp with ⟨hXsq, hPsq⟩
  dsimp only at hXsq hPsq
  have hXne : X ≠ 0 := (sqn_pos_iff X).mp hXsq
  have hPne : perpComp X Y ≠ 0 := (sqn_pos_iff _).mp hPsq
  set r := euclNorm X
  set u := radProj X
  set t := vecDot Y u
  set Yp := perpComp X Y
  set ρ := euclNorm Yp
  set w := radProj Yp
  have hr_pos : 0 < r := (euclNorm_pos_iff X).mpr hXne
  have hρ_pos : 0 < ρ := (euclNorm_pos_iff Yp).mpr hPne
  have hu1 : sqn u = 1 := sqn_radProj hXsq.ne'
  have hw1 : sqn w = 1 := sqn_radProj hPsq.ne'
  have huw : vecDot u w = 0 := by
    have h0 := perpComp_dot_radProj hXsq Y
    have h1 : vecDot w u = 0 := by
      change vecDot (fun i => (euclNorm Yp)⁻¹ * Yp i) u = 0
      rw [vecDot_smul_left, h0, mul_zero]
    rwa [vecDot_comm]
  set u' : Vec d := fun i => c * u i + s * w i
  set w' : Vec d := fun i => s * u i - c * w i
  have hu'1 : sqn u' = 1 := by
    dsimp only [u']
    rw [sqn_linear_comb, hu1, hw1, huw]
    linarith
  have hw'1 : sqn w' = 1 := by
    have hw'_eq : w' = fun i => s * u i + (-c) * w i := by funext i; dsimp [w']; ring
    rw [hw'_eq, sqn_linear_comb, hu1, hw1, huw]
    linarith
  have hu'w' : vecDot u' w' = 0 := by
    have hw'_eq : w' = fun i => s * u i + (-c) * w i := by funext i; dsimp [w']; ring
    rw [hw'_eq]
    dsimp only [u']
    rw [vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_self, vecDot_self, hu1, hw1, huw, vecDot_comm w u, huw]
    ring
  set X' : Vec d := fun i => r * u' i
  set Y' : Vec d := fun i => t * u' i + ρ * w' i
  have hX'sq : sqn X' = sqn X := by
    dsimp only [X']
    rw [sqn_smul, hu'1, mul_one, euclNorm_sq]
  have hX'norm : euclNorm X' = r := by
    dsimp only [X']
    rw [euclNorm_smul hr_pos.le, euclNorm, hu'1, Real.sqrt_one, mul_one]
  have hX'rad : radProj X' = u' := by
    dsimp only [X']
    rw [radProj_smul_pos hr_pos, radProj_of_sqn_one hu'1]
  have hY'dot : vecDot Y' u' = t := by
    dsimp only [Y']
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, vecDot_self, hu'1,
      vecDot_comm w' u', hu'w']
    ring
  have hY'perp : perpComp X' Y' = fun i => ρ * w' i := by
    funext i
    simp only [perpComp, hX'rad, hY'dot, Y']
    ring
  have hY'perp_sq : sqn (perpComp X' Y') = sqn Yp := by
    rw [hY'perp, sqn_smul, hw'1, mul_one, euclNorm_sq]
  have hY'perp_norm : euclNorm (perpComp X' Y') = ρ := by
    rw [hY'perp, euclNorm_smul hρ_pos.le, euclNorm, hw'1, Real.sqrt_one, mul_one]
  have hY'perp_rad : radProj (perpComp X' Y') = w' := by
    rw [hY'perp, radProj_smul_pos hρ_pos, radProj_of_sqn_one hw'1]
  have hYsq : sqn Y = t ^ 2 + ρ ^ 2 := by
    have hdecomp : Y = fun i => t * u i + ρ * w i := by
      funext i
      have hYp : ρ * w i = Yp i := congrFun (euclNorm_smul_radProj hPne) i
      rw [hYp]
      simp [Yp, perpComp, t, u]
    conv_lhs => rw [hdecomp]
    rw [sqn_linear_comb, hu1, hw1, huw]
    ring
  have hY'sq : sqn Y' = sqn Y := by
    dsimp only [Y']
    rw [sqn_linear_comb, hu'1, hw'1, hu'w', hYsq]
    ring
  have hmem : (X', Y') ∈ refreshOpenSet d := ⟨by rw [hX'sq]; exact hXsq, by rw [hY'perp_sq]; exact hPsq⟩
  have hinv : refreshInvolution c s (X', Y') = (X, Y) := by
    have hu'' : ∀ i, c * u' i + s * w' i = u i := by
      intro i
      dsimp only [u', w']
      linear_combination u i * hcs
    have hw'' : ∀ i, s * u' i - c * w' i = w i := by
      intro i
      dsimp only [u', w']
      linear_combination w i * hcs
    unfold refreshInvolution
    dsimp only
    rw [hX'norm, hX'rad, hY'dot, hY'perp_norm, hY'perp_rad]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only
      rw [hu'' i]
      exact congrFun (euclNorm_smul_radProj hXne) i
    · dsimp only
      rw [hu'' i, hw'' i]
      have hYp : ρ * w i = Yp i := congrFun (euclNorm_smul_radProj hPne) i
      rw [hYp]
      simp [Yp, perpComp, t, u]
  exact ⟨hmem, hinv, hX'sq, hY'sq⟩

private lemma refreshInvolution_eq_mamsPartialRefresh {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Vec d × Vec d} (hp : p ∈ refreshOpenSet d) :
    radProj (refreshInvolution c s p).1 = mamsPartialRefresh c s (radProj p.1) p.2 := by
  rcases p with ⟨X, Y⟩
  rcases hp with ⟨hXsq, hPsq⟩
  dsimp only at hXsq hPsq
  have hXne : X ≠ 0 := (sqn_pos_iff X).mp hXsq
  have hPne : perpComp X Y ≠ 0 := (sqn_pos_iff _).mp hPsq
  have hr_pos : 0 < euclNorm X := (euclNorm_pos_iff X).mpr hXne
  have hρ_ne : euclNorm (perpComp X Y) ≠ 0 := ((euclNorm_pos_iff _).mpr hPne).ne'
  set u := radProj X
  set Yp := perpComp X Y
  set w := radProj Yp
  have hu1 : sqn u = 1 := sqn_radProj hXsq.ne'
  have hw1 : sqn w = 1 := sqn_radProj hPsq.ne'
  have huw : vecDot u w = 0 := by
    have h0 := perpComp_dot_radProj hXsq Y
    have h1 : vecDot w u = 0 := by
      change vecDot (fun i => (euclNorm Yp)⁻¹ * Yp i) u = 0
      rw [vecDot_smul_left, h0, mul_zero]
    rwa [vecDot_comm]
  have hu'1 : sqn (fun i => c * u i + s * w i) = 1 := by
    rw [sqn_linear_comb, hu1, hw1, huw]
    linarith
  change radProj (fun i => euclNorm X * (c * u i + s * w i)) = mamsPartialRefresh c s u Y
  rw [radProj_smul_pos hr_pos, radProj_of_sqn_one hu'1]
  unfold mamsPartialRefresh
  have hcond : euclNorm (fun i => Y i - vecDot Y u * u i) ≠ 0 := hρ_ne
  simp only [hcond, ↓reduceIte]
  funext i
  change c * u i + s * ((euclNorm (fun j => Y j - vecDot Y u * u j))⁻¹ *
      (Y i - vecDot Y u * u i)) =
    c * u i + (s / euclNorm (fun j => Y j - vecDot Y u * u j)) *
      (Y i - vecDot Y u * u i)
  ring

/-- `O(d)`-equivariance of `refreshInvolution`. -/
private lemma refreshInvolution_orth_equiv {d : ℕ} (c s : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (p : Vec d × Vec d) :
    refreshInvolution c s (Q *ᵥ p.1, Q *ᵥ p.2) =
      (Q *ᵥ (refreshInvolution c s p).1, Q *ᵥ (refreshInvolution c s p).2) := by
  rcases p with ⟨X, Y⟩
  have hnormX : euclNorm (Q *ᵥ X) = euclNorm X := euclNorm_mulVec_orth hQ X
  have hradX : radProj (Q *ᵥ X) = Q *ᵥ radProj X := radProj_mulVec_orth hQ X
  have hdot : vecDot (Q *ᵥ Y) (Q *ᵥ radProj X) = vecDot Y (radProj X) :=
    vecDot_mulVec_orth hQ Y (radProj X)
  have hperp : perpComp (Q *ᵥ X) (Q *ᵥ Y) = Q *ᵥ perpComp X Y := by
    funext i
    simp only [perpComp, hradX, hdot]
    have hlin : Q *ᵥ (fun j => Y j - vecDot Y (radProj X) * radProj X j) =
        Q *ᵥ Y - vecDot Y (radProj X) • (Q *ᵥ radProj X) := by
      have hsub : (fun j => Y j - vecDot Y (radProj X) * radProj X j) =
          Y - vecDot Y (radProj X) • radProj X := by
        funext j; simp [Pi.smul_def, smul_eq_mul]
      rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hlin]
    simp [Pi.smul_def, smul_eq_mul]
  have hnormP : euclNorm (perpComp (Q *ᵥ X) (Q *ᵥ Y)) = euclNorm (perpComp X Y) := by
    rw [hperp, euclNorm_mulVec_orth hQ]
  have hradP : radProj (perpComp (Q *ᵥ X) (Q *ᵥ Y)) = Q *ᵥ radProj (perpComp X Y) := by
    rw [hperp, radProj_mulVec_orth hQ]
  have hu' : (fun i => c * (Q *ᵥ radProj X) i + s * (Q *ᵥ radProj (perpComp X Y)) i) =
      Q *ᵥ (fun i => c * radProj X i + s * radProj (perpComp X Y) i) := by
    have h1 : (fun i => c * radProj X i + s * radProj (perpComp X Y) i) =
        c • radProj X + s • radProj (perpComp X Y) := by
      funext i; simp [Pi.smul_def, smul_eq_mul]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    funext i; simp [Pi.smul_def, smul_eq_mul]
  have hw' : (fun i => s * (Q *ᵥ radProj X) i - c * (Q *ᵥ radProj (perpComp X Y)) i) =
      Q *ᵥ (fun i => s * radProj X i - c * radProj (perpComp X Y) i) := by
    have h1 : (fun i => s * radProj X i - c * radProj (perpComp X Y) i) =
        s • radProj X - c • radProj (perpComp X Y) := by
      funext i; simp [Pi.smul_def, smul_eq_mul]
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    funext i; simp [Pi.smul_def, smul_eq_mul]
  unfold refreshInvolution
  dsimp only
  rw [hnormX, hradX, hdot, hnormP, hradP]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    rw [congrFun hu' i]
    have h1 : (fun j => euclNorm X * (c * radProj X j + s * radProj (perpComp X Y) j)) =
        euclNorm X • (fun j => c * radProj X j + s * radProj (perpComp X Y) j) := by
      funext j; simp [smul_eq_mul]
    rw [h1, Matrix.mulVec_smul]
    simp [smul_eq_mul]
  · dsimp only
    rw [congrFun hu' i, congrFun hw' i]
    have h1 : (fun j => vecDot Y (radProj X) *
          (c * radProj X j + s * radProj (perpComp X Y) j) +
          euclNorm (perpComp X Y) *
          (s * radProj X j - c * radProj (perpComp X Y) j)) =
        vecDot Y (radProj X) • (fun j => c * radProj X j + s * radProj (perpComp X Y) j) +
        euclNorm (perpComp X Y) • (fun j => s * radProj X j - c * radProj (perpComp X Y) j) := by
      funext j; simp [smul_eq_mul]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [smul_eq_mul]

/-- Explicit symmetric orthogonal matrix `R ∈ O(d)` acting as `[[c, s], [s, -c]]` on `span{u, w}`
and as the identity on `span{u, w}⊥`. -/
private def planeReflMat {d : ℕ} (c s : ℝ) (u w : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.of fun i j =>
    (c - 1) * u i * u j + s * w i * u j + s * u i * w j + (-c - 1) * w i * w j

private lemma planeReflMat_mulVec {d : ℕ} (c s : ℝ) (u w v : Vec d) :
    planeReflMat c s u w *ᵥ v =
      fun i => v i + ((c - 1) * vecDot u v + s * vecDot w v) * u i +
        (s * vecDot u v + (-c - 1) * vecDot w v) * w i := by
  rw [planeReflMat, Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, vecDot]
  have hsum : ∑ j : Fin d,
      ((c - 1) * u i * u j + s * w i * u j + s * u i * w j + (-c - 1) * w i * w j) * v j =
      ((c - 1) * ∑ j : Fin d, u j * v j + s * ∑ j : Fin d, w j * v j) * u i +
      (s * ∑ j : Fin d, u j * v j + (-c - 1) * ∑ j : Fin d, w j * v j) * w i := by
    have hsplit : ∀ j : Fin d,
        ((c - 1) * u i * u j + s * w i * u j + s * u i * w j + (-c - 1) * w i * w j) * v j =
        ((c - 1) * u i) * (u j * v j) + (s * u i) * (w j * v j) +
        (s * w i) * (u j * v j) + ((-c - 1) * w i) * (w j * v j) := fun j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  ring

private lemma planeReflMat_orth {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {u w : Vec d} (hu : sqn u = 1) (hw : sqn w = 1) (huw : vecDot u w = 0) :
    (planeReflMat c s u w)ᵀ * planeReflMat c s u w = 1 := by
  have hsym : (planeReflMat c s u w)ᵀ = planeReflMat c s u w := by
    ext i j
    simp only [planeReflMat, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, eq_comm]
    ring
  rw [hsym]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set v := Pi.single (M := fun _ => ℝ) j (1 : ℝ)
  set a := vecDot u v
  set b := vecDot w v
  have hRv : planeReflMat c s u w *ᵥ v =
      fun i => v i + ((c - 1) * a + s * b) * u i + (s * a + (-c - 1) * b) * w i :=
    planeReflMat_mulVec c s u w v
  have hdot_u : vecDot u (planeReflMat c s u w *ᵥ v) = c * a + s * b := by
    rw [hRv, vecDot_add_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
      vecDot_self, hu, huw]
    change a + ((c - 1) * a + s * b) * 1 + (s * a + (-c - 1) * b) * 0 = c * a + s * b
    ring
  have hdot_w : vecDot w (planeReflMat c s u w *ᵥ v) = s * a - c * b := by
    rw [hRv, vecDot_add_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
      vecDot_self, hw, vecDot_comm w u, huw]
    change b + ((c - 1) * a + s * b) * 0 + (s * a + (-c - 1) * b) * 1 = s * a - c * b
    ring
  rw [planeReflMat_mulVec, hdot_u, hdot_w]
  funext i
  have hRvi := congrFun hRv i
  rw [hRvi]
  linear_combination (a * u i + b * w i) * hcs

private lemma exists_orth_eq_refreshInvolution {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Vec d × Vec d} (hp : p ∈ refreshOpenSet d) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ,
      Rᵀ * R = 1 ∧ (R *ᵥ p.1, R *ᵥ p.2) = refreshInvolution c s p := by
  rcases p with ⟨X, Y⟩
  rcases hp with ⟨hXsq, hPsq⟩
  dsimp only at hXsq hPsq
  have hXne : X ≠ 0 := (sqn_pos_iff X).mp hXsq
  have hPne : perpComp X Y ≠ 0 := (sqn_pos_iff _).mp hPsq
  set r := euclNorm X
  set u := radProj X
  set t := vecDot Y u
  set Yp := perpComp X Y
  set ρ := euclNorm Yp
  set w := radProj Yp
  have hu1 : sqn u = 1 := sqn_radProj hXsq.ne'
  have hw1 : sqn w = 1 := sqn_radProj hPsq.ne'
  have huw : vecDot u w = 0 := by
    have h0 := perpComp_dot_radProj hXsq Y
    have h1 : vecDot w u = 0 := by
      change vecDot (fun i => (euclNorm Yp)⁻¹ * Yp i) u = 0
      rw [vecDot_smul_left, h0, mul_zero]
    rwa [vecDot_comm]
  let R := planeReflMat c s u w
  refine ⟨R, planeReflMat_orth hcs hu1 hw1 huw, ?_⟩
  have hRu : R *ᵥ u = fun i => c * u i + s * w i := by
    rw [planeReflMat_mulVec, vecDot_self, hu1, vecDot_comm w u, huw]
    funext i; ring
  have hRw : R *ᵥ w = fun i => s * u i - c * w i := by
    rw [planeReflMat_mulVec, vecDot_self, hw1, huw]
    funext i; ring
  have hX_eq : X = r • u := by
    funext i; exact (congrFun (euclNorm_smul_radProj hXne) i).symm
  have hY_eq : Y = t • u + ρ • w := by
    funext i
    have hYp : ρ * w i = Yp i := congrFun (euclNorm_smul_radProj hPne) i
    simp only [Pi.add_apply, Pi.smul_def, smul_eq_mul, hYp, Yp, perpComp, t, u]
    ring
  refine Prod.ext ?_ ?_
  · conv_lhs => rw [hX_eq, Matrix.mulVec_smul, hRu]
    funext i; simp [refreshInvolution, r, u, w, Yp, smul_eq_mul]
  · conv_lhs => rw [hY_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hRu, hRw]
    funext i; simp [refreshInvolution, u, t, Yp, ρ, w, Pi.smul_def, smul_eq_mul]

/-- Differentiability of `radProj` at nonzero vectors. -/
private lemma differentiableAt_radProj {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    DifferentiableAt ℝ (radProj : Vec d → Vec d) x := by
  have hnorm : DifferentiableAt ℝ (euclNorm : Vec d → ℝ) x :=
    (hasFDerivAt_euclNorm hx).differentiableAt
  have hne : euclNorm x ≠ 0 := ((euclNorm_pos_iff x).mpr hx).ne'
  refine differentiableAt_pi.mpr fun i => ?_
  exact (hnorm.inv hne).mul (differentiableAt_pi.mp differentiableAt_id i)

/-- Differentiability of `refreshInvolution c s` at every point of `refreshOpenSet d`. -/
private lemma differentiableAt_refreshInvolution {d : ℕ} (c s : ℝ)
    {p : Vec d × Vec d} (hp : p ∈ refreshOpenSet d) :
    DifferentiableAt ℝ (refreshInvolution c s) p := by
  rcases p with ⟨X, Y⟩
  rcases hp with ⟨hXsq, hPsq⟩
  dsimp only at hXsq hPsq
  have hXne : X ≠ 0 := (sqn_pos_iff X).mp hXsq
  have hPne : perpComp X Y ≠ 0 := (sqn_pos_iff _).mp hPsq
  have hfst : DifferentiableAt ℝ (Prod.fst : Vec d × Vec d → Vec d) (X, Y) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (Prod.snd : Vec d × Vec d → Vec d) (X, Y) := differentiableAt_snd
  have hr : DifferentiableAt ℝ (fun q : Vec d × Vec d => euclNorm q.1) (X, Y) :=
    DifferentiableAt.comp (g := euclNorm) (f := Prod.fst) (X, Y)
      (hasFDerivAt_euclNorm hXne).differentiableAt hfst
  have hu : DifferentiableAt ℝ (fun q : Vec d × Vec d => radProj q.1) (X, Y) :=
    DifferentiableAt.comp (g := radProj) (f := Prod.fst) (X, Y)
      (differentiableAt_radProj hXne) hfst
  have ht : DifferentiableAt ℝ (fun q : Vec d × Vec d => vecDot q.2 (radProj q.1)) (X, Y) := by
    unfold vecDot
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (differentiableAt_pi.mp hsnd j).mul (differentiableAt_pi.mp hu j)
  have hYp : DifferentiableAt ℝ (fun q : Vec d × Vec d => perpComp q.1 q.2) (X, Y) := by
    refine differentiableAt_pi.mpr fun i => ?_
    exact (differentiableAt_pi.mp hsnd i).sub (ht.mul (differentiableAt_pi.mp hu i))
  have hρ : DifferentiableAt ℝ (fun q : Vec d × Vec d => euclNorm (perpComp q.1 q.2)) (X, Y) :=
    DifferentiableAt.comp (g := euclNorm) (f := fun q : Vec d × Vec d => perpComp q.1 q.2) (X, Y)
      (hasFDerivAt_euclNorm hPne).differentiableAt hYp
  have hw : DifferentiableAt ℝ (fun q : Vec d × Vec d => radProj (perpComp q.1 q.2)) (X, Y) :=
    DifferentiableAt.comp (g := radProj) (f := fun q : Vec d × Vec d => perpComp q.1 q.2) (X, Y)
      (differentiableAt_radProj hPne) hYp
  have hu' : DifferentiableAt ℝ
      (fun q : Vec d × Vec d => fun i => c * radProj q.1 i + s * radProj (perpComp q.1 q.2) i)
      (X, Y) := by
    refine differentiableAt_pi.mpr fun i => ?_
    exact ((differentiableAt_pi.mp hu i).const_mul c).add
      ((differentiableAt_pi.mp hw i).const_mul s)
  have hw' : DifferentiableAt ℝ
      (fun q : Vec d × Vec d => fun i => s * radProj q.1 i - c * radProj (perpComp q.1 q.2) i)
      (X, Y) := by
    refine differentiableAt_pi.mpr fun i => ?_
    exact ((differentiableAt_pi.mp hu i).const_mul s).sub
      ((differentiableAt_pi.mp hw i).const_mul c)
  refine DifferentiableAt.prodMk ?_ ?_
  · refine differentiableAt_pi.mpr fun i => ?_
    exact hr.mul (differentiableAt_pi.mp hu' i)
  · refine differentiableAt_pi.mpr fun i => ?_
    exact (ht.mul (differentiableAt_pi.mp hu' i)).add (hρ.mul (differentiableAt_pi.mp hw' i))

private lemma clm_det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_comp]

private lemma clm_det_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).det = 1 := by
  simp [ContinuousLinearMap.det]

/-- Exact Jacobian determinant `|det DΨ(p)| = 1` on `refreshOpenSet d`, proved purely from
involution + `O(d)`-equivariance + explicit `R ∈ O(d)` with `R₂ p = Ψ p`! -/
private lemma abs_det_fderiv_refreshInvolution {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Vec d × Vec d} (hp : p ∈ refreshOpenSet d) :
    |(fderiv ℝ (refreshInvolution c s) p).det| = 1 := by
  set Ψ := refreshInvolution c s
  have hU_open : IsOpen (refreshOpenSet d) := isOpen_refreshOpenSet d
  have hU_nhds : refreshOpenSet d ∈ nhds p := hU_open.mem_nhds hp
  have hΨp_mem : Ψ p ∈ refreshOpenSet d := (refreshInvolution_mem_and_inv hcs hp).1
  have hdiff_p : DifferentiableAt ℝ Ψ p := differentiableAt_refreshInvolution c s hp
  have hdiff_Ψp : DifferentiableAt ℝ Ψ (Ψ p) := differentiableAt_refreshInvolution c s hΨp_mem
  -- Step 1: `Ψ ∘ Ψ = id` on `U`, so `det DΨ(Ψ p) * det DΨ(p) = 1`.
  have hcomp_id : (Ψ ∘ Ψ) =ᶠ[nhds p] id := by
    filter_upwards [hU_nhds] with q hq
    exact (refreshInvolution_mem_and_inv hcs hq).2.1
  have hfderiv_comp :
      HasFDerivAt (Ψ ∘ Ψ) ((fderiv ℝ Ψ (Ψ p)).comp (fderiv ℝ Ψ p)) p :=
    hdiff_Ψp.hasFDerivAt.comp p hdiff_p.hasFDerivAt
  have hid_fderiv :
      HasFDerivAt (Ψ ∘ Ψ) (ContinuousLinearMap.id ℝ (Vec d × Vec d)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq hcomp_id
  have hlin_id :
      (fderiv ℝ Ψ (Ψ p)).comp (fderiv ℝ Ψ p) = ContinuousLinearMap.id ℝ (Vec d × Vec d) :=
    hfderiv_comp.unique hid_fderiv
  have hdet_prod : (fderiv ℝ Ψ (Ψ p)).det * (fderiv ℝ Ψ p).det = 1 := by
    have h := congrArg ContinuousLinearMap.det hlin_id
    rwa [clm_det_comp, clm_det_id] at h
  -- Step 2: Explicit `R ∈ O(d)` with `R₂ p = Ψ p` and `Ψ ∘ R₂ = R₂ ∘ Ψ`.
  obtain ⟨R, hR_orth, hRp⟩ := exists_orth_eq_refreshInvolution hcs hp
  let Rlin : Vec d →L[ℝ] Vec d := R.mulVecLin.toContinuousLinearMap
  let R₂ : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) := Rlin.prodMap Rlin
  have hR₂_p : R₂ p = Ψ p := hRp
  have hR₂_det_ne : R₂.det ≠ 0 := by
    let RTlin : Vec d →L[ℝ] Vec d := Rᵀ.mulVecLin.toContinuousLinearMap
    let RT₂ : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) := RTlin.prodMap RTlin
    have hcomp : RT₂.comp R₂ = ContinuousLinearMap.id ℝ (Vec d × Vec d) := by
      have hinv (x : Vec d) : Rᵀ *ᵥ (R *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, hR_orth, Matrix.one_mulVec]
      exact ContinuousLinearMap.ext fun q => Prod.ext (hinv q.1) (hinv q.2)
    have hdet := congrArg ContinuousLinearMap.det hcomp
    rw [clm_det_comp, clm_det_id] at hdet
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have hcomm : (Ψ ∘ R₂) = (R₂ ∘ Ψ) := by
    funext q
    exact refreshInvolution_orth_equiv c s hR_orth q
  have hL : HasFDerivAt (Ψ ∘ R₂) ((fderiv ℝ Ψ (R₂ p)).comp R₂) p := by
    have hdiff_Rp : DifferentiableAt ℝ Ψ (R₂ p) := by rw [hR₂_p]; exact hdiff_Ψp
    exact hdiff_Rp.hasFDerivAt.comp p R₂.hasFDerivAt
  have hR_deriv : HasFDerivAt (R₂ ∘ Ψ) (R₂.comp (fderiv ℝ Ψ p)) p :=
    R₂.hasFDerivAt.comp p hdiff_p.hasFDerivAt
  rw [hcomm] at hL
  have hlin_comm : (fderiv ℝ Ψ (R₂ p)).comp R₂ = R₂.comp (fderiv ℝ Ψ p) :=
    hL.unique hR_deriv
  have hdet_eq : (fderiv ℝ Ψ (Ψ p)).det = (fderiv ℝ Ψ p).det := by
    have h := congrArg ContinuousLinearMap.det hlin_comm
    rw [clm_det_comp, clm_det_comp, hR₂_p, mul_comm R₂.det] at h
    exact mul_right_cancel₀ hR₂_det_ne h
  -- Step 3: Combine `det DΨ(Ψ p) = det DΨ(p)` with `det DΨ(Ψ p) * det DΨ(p) = 1`.
  rw [hdet_eq] at hdet_prod
  have hsq : (fderiv ℝ Ψ p).det ^ 2 = 1 := by linarith [sq (fderiv ℝ Ψ p).det]
  nlinarith [sq_abs (fderiv ℝ Ψ p).det, abs_nonneg (fderiv ℝ Ψ p).det]

private lemma measurable_mamsPartialRefresh {d : ℕ} (c s : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsPartialRefresh c s p.1 p.2) := by
  have hdot : Measurable fun p : Vec d × Vec d => vecDot p.2 p.1 := by
    unfold vecDot
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst)
  have hperp : Measurable fun p : Vec d × Vec d => fun i => p.2 i - vecDot p.2 p.1 * p.1 i := by
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_snd).sub
      (hdot.mul ((measurable_pi_apply i).comp measurable_fst))
  have hnrm : Measurable fun p : Vec d × Vec d =>
      euclNorm (fun i => p.2 i - vecDot p.2 p.1 * p.1 i) :=
    (measurable_euclNorm d).comp hperp
  have hcond : MeasurableSet {p : Vec d × Vec d |
      euclNorm (fun i => p.2 i - vecDot p.2 p.1 * p.1 i) = 0} :=
    measurableSet_eq_fun hnrm measurable_const
  refine Measurable.ite hcond ?_ ?_
  · refine Measurable.of_eval fun i => ?_
    exact measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  · refine Measurable.of_eval fun i => ?_
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_const.div hnrm).mul ((measurable_pi_apply i).comp hperp))

private lemma measurable_mamsPartialRefresh_comp_radProj {d : ℕ} (c s : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsPartialRefresh c s (radProj p.1) p.2) := by
  have h1 : Measurable fun p : Vec d × Vec d => (radProj p.1, p.2) :=
    ((measurable_radProj d).comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable ((fun p : Vec d × Vec d => mamsPartialRefresh c s p.1 p.2) ∘
      (fun p : Vec d × Vec d => (radProj p.1, p.2))) :=
    (measurable_mamsPartialRefresh c s).comp h1
  exact h2

private lemma lintegral_refresh_eq_prod {d : ℕ} (c s : ℝ) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, (∫⁻ ξ, g (mamsPartialRefresh c s u ξ) ∂(stdGaussMeasure d)) ∂(sphereUnif d) =
      ∫⁻ p : Vec d × Vec d,
        ENNReal.ofReal (gaussStd d p.1) * ENNReal.ofReal (gaussStd d p.2) *
          g (mamsPartialRefresh c s (radProj p.1) p.2)
        ∂((volume : Measure (Vec d)).prod volume) := by
  have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
  have hρm : Measurable fun x : Vec d => ENNReal.ofReal (gaussStd d x) :=
    (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  have hrm : Measurable (radProj : Vec d → Vec d) := measurable_radProj d
  have hm_ref : Measurable (Function.uncurry (mamsPartialRefresh (d := d) c s)) :=
    measurable_mamsPartialRefresh c s
  have href_m : Measurable fun p : Vec d × Vec d => g (mamsPartialRefresh c s p.1 p.2) :=
    hg.comp hm_ref
  have hinner_m : Measurable fun u : Vec d =>
      ∫⁻ ξ, g (mamsPartialRefresh c s u ξ) ∂(stdGaussMeasure d) :=
    href_m.lintegral_prod_right'
  unfold sphereUnif
  rw [lintegral_map hinner_m hrm]
  have hcomp_m : Measurable fun X : Vec d =>
      ∫⁻ ξ, g (mamsPartialRefresh c s (radProj X) ξ) ∂(stdGaussMeasure d) :=
    hinner_m.comp hrm
  change (∫⁻ X, (fun X => ∫⁻ ξ, g (mamsPartialRefresh c s (radProj X) ξ) ∂(stdGaussMeasure d)) X
      ∂(volume.withDensity fun x => ENNReal.ofReal (gaussStd d x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hρm hcomp_m]
  simp only [Pi.mul_apply]
  have hstep : ∀ X : Vec d,
      ENNReal.ofReal (gaussStd d X) *
        (∫⁻ Y, g (mamsPartialRefresh c s (radProj X) Y) ∂(stdGaussMeasure d)) =
      ∫⁻ Y, ENNReal.ofReal (gaussStd d X) * ENNReal.ofReal (gaussStd d Y) *
        g (mamsPartialRefresh c s (radProj X) Y) ∂volume := by
    intro X
    have hY_m : Measurable fun Y : Vec d => g (mamsPartialRefresh c s (radProj X) Y) :=
      hg.comp (hm_ref.of_uncurry_left (x := radProj X))
    unfold stdGaussMeasure
    rw [lintegral_withDensity_eq_lintegral_mul volume hρm hY_m,
      ← lintegral_const_mul _ (hρm.mul hY_m)]
    simp only [Pi.mul_apply, mul_assoc]
  simp_rw [hstep]
  have hprod_m : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (gaussStd d p.1) * ENNReal.ofReal (gaussStd d p.2) *
        g (mamsPartialRefresh c s (radProj p.1) p.2) :=
    ((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).mul
      (hg.comp (measurable_mamsPartialRefresh_comp_radProj c s))
  exact (lintegral_prod _ hprod_m.aemeasurable).symm

private lemma lintegral_sphereUnif_eq_prod {d : ℕ} {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂(sphereUnif d) =
      ∫⁻ p : Vec d × Vec d,
        ENNReal.ofReal (gaussStd d p.1) * ENNReal.ofReal (gaussStd d p.2) *
          g (radProj p.1)
        ∂((volume : Measure (Vec d)).prod volume) := by
  have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
  have hρm : Measurable fun x : Vec d => ENNReal.ofReal (gaussStd d x) :=
    (Cascade.Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  have hrm : Measurable (radProj : Vec d → Vec d) := measurable_radProj d
  unfold sphereUnif
  rw [lintegral_map hg hrm]
  have hcomp_m : Measurable fun X : Vec d => g (radProj X) := hg.comp hrm
  change (∫⁻ X, g (radProj X)
      ∂(volume.withDensity fun x => ENNReal.ofReal (gaussStd d x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hρm hcomp_m]
  simp only [Pi.mul_apply]
  have hstep : ∀ X : Vec d,
      ENNReal.ofReal (gaussStd d X) * g (radProj X) =
      ∫⁻ Y, ENNReal.ofReal (gaussStd d X) * ENNReal.ofReal (gaussStd d Y) *
        g (radProj X) ∂volume := by
    intro X
    have h1 : g (radProj X) = ∫⁻ _Y, g (radProj X) ∂(stdGaussMeasure d) := by
      rw [lintegral_const, measure_univ, mul_one]
    conv_lhs => rw [h1]
    unfold stdGaussMeasure
    rw [lintegral_withDensity_eq_lintegral_mul volume hρm measurable_const,
      ← lintegral_const_mul _ (hρm.mul measurable_const)]
    simp only [Pi.mul_apply, mul_assoc]
  simp_rw [hstep]
  have hprod_m : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (gaussStd d p.1) * ENNReal.ofReal (gaussStd d p.2) *
        g (radProj p.1) :=
    ((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).mul (hg.comp (hrm.comp measurable_fst))
  exact (lintegral_prod _ hprod_m.aemeasurable).symm

/-- Target 7: `partial_spherical_refresh_signed` leaves `Unif(S^{d-1})` strictly invariant. -/
theorem mamsPartialRefreshInvariant : Cascade.mamsPartialRefreshInvariant := by
  intro d hd c s hcs g hg
  rw [lintegral_refresh_eq_prod c s hg, lintegral_sphereUnif_eq_prod hg]
  -- Restrict both integrals to the full-measure open set `U = refreshOpenSet d`.
  set U := refreshOpenSet d
  set Ψ := refreshInvolution c s
  have hU_meas : MeasurableSet U := (isOpen_refreshOpenSet d).measurableSet
  have hU_ae : ∀ᵐ p : Vec d × Vec d ∂((volume : Measure (Vec d)).prod volume), p ∈ U :=
    ae_mem_refreshOpenSet hd
  have hrest : ((volume : Measure (Vec d)).prod volume).restrict U =
      (volume : Measure (Vec d)).prod volume :=
    Measure.restrict_eq_self_of_ae_mem hU_ae
  rw [← hrest]
  -- Apply change of variables for `Ψ` on `U`.
  have hIm : Ψ '' U = U := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (refreshInvolution_mem_and_inv hcs hp).1
    · intro hq
      exact ⟨Ψ q, (refreshInvolution_mem_and_inv hcs hq).1,
        (refreshInvolution_mem_and_inv hcs hq).2.1⟩
  have hInj : Set.InjOn Ψ U := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h := congrArg Ψ heq
    dsimp only [Ψ] at h
    rwa [(refreshInvolution_mem_and_inv hcs hp₁).2.1,
      (refreshInvolution_mem_and_inv hcs hp₂).2.1] at h
  have hDeriv : ∀ p ∈ U, HasFDerivWithinAt Ψ (fderiv ℝ Ψ p) U p :=
    fun p hp => (differentiableAt_refreshInvolution c s hp).hasFDerivAt.hasFDerivWithinAt
  have : ((volume : Measure (Vec d)).prod volume).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure (Vec d)).prod volume) hU_meas hDeriv hInj
    (fun p : Vec d × Vec d =>
      ENNReal.ofReal (gaussStd d p.1) * ENNReal.ofReal (gaussStd d p.2) * g (radProj p.1))
  rw [hIm] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun hU_meas fun p hp => ?_
  have hinv := refreshInvolution_mem_and_inv hcs hp
  have hdet : |(fderiv ℝ Ψ p).det| = 1 := abs_det_fderiv_refreshInvolution hcs hp
  have hrad : radProj (Ψ p).1 = mamsPartialRefresh c s (radProj p.1) p.2 :=
    refreshInvolution_eq_mamsPartialRefresh hcs hp
  have hg1 : gaussStd d (Ψ p).1 = gaussStd d p.1 := by
    dsimp only [Ψ]; unfold gaussStd; rw [hinv.2.2.1]
  have hg2 : gaussStd d (Ψ p).2 = gaussStd d p.2 := by
    dsimp only [Ψ]; unfold gaussStd; rw [hinv.2.2.2]
  rw [hdet, ENNReal.ofReal_one, one_mul, hg1, hg2, hrad]

end PartialRefreshInv

end Cascade.MamsGeometry

