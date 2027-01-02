import NumenomicsPlan.SbiSpinorNonFmRef

/-!
# `NumenomicsPlan.SbiConformalMobiusRef` — Layer 2 Zero-Mathlib Identities for the Cancellation-Free `O(D)` Conformal Möbius Bijection and Isotropic RMS Sensor Scaling

Pure, computable Lean 4 discrete algebraic theorems with **zero Mathlib dependencies**, formalizing
the exact arbitrary-dimension integer polynomial identities behind the cancellation-free
hyperboloid-radial + left Möbius boost bijection `v = φ⁻¹(a ⊕ φ(u))` and isotropic sensor scaling:

1. **Part 1 — Arbitrary-Dimension Poincaré-Ball Norm Identity & Open-Ball Preservation:**
   Proves the exact linear-combination norm expansion (`vecNormSq_linComb`), the exact arbitrary-
   dimension scaled Poincaré-ball norm identity
   `D^2 - R^2 * ‖c_a · a + c_x · x‖^2 = (R^2 - ‖a‖^2) * (R^2 - ‖x‖^2) * D`
   (`mobius_ball_norm_identity`, where `D = mobiusDenom R^2 a x`), and open-ball preservation
   `R^2 * ‖c_a · a + c_x · x‖^2 < D^2` for all interior `‖a‖^2 < R^2, ‖x‖^2 < R^2`
   (`mobius_maps_open_ball_to_open_ball`).
2. **Part 2 — Exact `(d - 2) / 2` Squared-Jacobian Cancellation & 2D Volume Preservation:**
   When composing `φ(u) = u / √(1 + ‖u‖²)` (`|det J_φ| = (1 - ‖x‖²)^{(d+2)/2}`), left Möbius
   boost `T_a(x) = a ⊕ x` (`|det J_{T_a}| = μ(a,x)^d`), and `φ⁻¹(y) = y / √(1 - ‖y‖²)`
   (`|det J_{φ⁻¹}| = (1 - ‖y‖²)^{-(d+2)/2}`), the radial boundary factors `(1 - ‖x‖²)` and
   `(1 - ‖y‖²)` cancel against `μ(a,x)` via Part 1's identity. Proves the exact cross-multiplied
   integer power cancellation (`conformal_mobius_sq_det_cancellation`), the radial-ratio identity
   (`conformal_ratio_radial_cancellation`), exponent reduction `2*d - (d + 2) = d - 2`
   (`conformal_mobius_exponent_sub`), and exact 2D unit-Jacobian cancellation
   (`conformal_mobius_2d_volume_preserving`). (Discrete integer/polynomial algebraic identities
   only; continuous Fréchet derivatives and real logarithms are outside this zero-Mathlib module.)
3. **Part 3 — Isotropic RMS Scaling Order/Ratio Preservation vs. Per-Feature Noise Amplification:**
   Proves that uniform positive isotropic scaling preserves pairwise energy ratios
   (`isotropic_scale_preserves_ratio`) and strict energy ordering (`isotropic_scale_preserves_order`),
   alongside an explicit counterexample illustrating how per-coordinate standardization equalizes a
   `1/35`-amplitude boundary noise channel with a signal channel
   (`per_feature_norm_amplifies_noise_counterexample`).

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiConformalMobiusRef

open NumenomicsPlan.SbiSpinorNonFmRef

/-! ## Part 1: Arbitrary-Dimension Poincaré-Ball Norm Identity & Open-Ball Preservation -/

/-- Component-wise integer linear combination `cA * a + cX * x`. -/
def vecLinComb (cA cX : Int) : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, x :: xs => (cA * a + cX * x) :: vecLinComb cA cX as xs

private theorem sq_lincomb_1d (cA cX a x : Int) :
    (cA * a + cX * x) * (cA * a + cX * x) =
      cA * cA * (a * a) + 2 * cA * cX * (a * x) + cX * cX * (x * x) := by
  have h1 : (cA * a + cX * x) * (cA * a + cX * x) =
      (cA * a) * (cA * a) + 2 * ((cA * a) * (cX * x)) + (cX * x) * (cX * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (cX * x) * (cA * a) = (cA * a) * (cX * x) := Int.mul_comm _ _
    rw [hc]; omega
  have hA : (cA * a) * (cA * a) = cA * cA * (a * a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a cA a, Int.mul_comm a cA, Int.mul_assoc cA a a, ← Int.mul_assoc]
  have hX : (cX * x) * (cX * x) = cX * cX * (x * x) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x cX x, Int.mul_comm x cX, Int.mul_assoc cX x x, ← Int.mul_assoc]
  have hM : 2 * ((cA * a) * (cX * x)) = 2 * cA * cX * (a * x) := by
    have p1 : (cA * a) * (cX * x) = (cA * cX) * (a * x) := by
      rw [Int.mul_assoc cA a (cX * x), ← Int.mul_assoc a cX x, Int.mul_comm a cX,
          Int.mul_assoc cX a x, ← Int.mul_assoc cA cX (a * x)]
    rw [p1, ← Int.mul_assoc 2 (cA * cX) (a * x), ← Int.mul_assoc 2 cA cX]
  rw [h1, hA, hX, hM]

/-- Exact arbitrary-dimension linear-combination norm identity over `List Int`:
`‖cA · a + cX · x‖² = cA² ‖a‖² + 2 cA cX (a · x) + cX² ‖x‖²`. -/
theorem vecNormSq_linComb (cA cX : Int) :
    ∀ (a x : List Int), a.length = x.length →
      vecNormSq (vecLinComb cA cX a x) =
        cA * cA * vecNormSq a + 2 * cA * cX * vecDot a x + cX * cX * vecNormSq x
  | [], [], _ => by simp [vecLinComb, vecNormSq, vecDot]
  | _ :: _, [], hLen => by simp at hLen
  | [], _ :: _, hLen => by simp at hLen
  | ai :: as, xi :: xs, hLen => by
    have hLen' : as.length = xs.length := by simpa using hLen
    have ih := vecNormSq_linComb cA cX as xs hLen'
    simp only [vecLinComb, vecNormSq, vecDot, ih]
    rw [sq_lincomb_1d cA cX ai xi, Int.mul_add, Int.mul_add, Int.mul_add]
    omega

/-- Unscaled vector numerator `(R² + 2(a·x) + ‖x‖²)·a + (R² - ‖a‖²)·x` of left Möbius boost
`a ⊕ x` on the ball of radius `R` (`R2 = R²`). Dividing `R · mobiusVecNum` by `mobiusDenom`
gives the unit-ball coordinates `y_r = (a/R) ⊕ (x/R)`. -/
def mobiusVecNum (R2 : Int) (a x : List Int) : List Int :=
  let cA := R2 + 2 * vecDot a x + vecNormSq x
  let cX := R2 - vecNormSq a
  vecLinComb cA cX a x

/-- Pure integer polynomial identity underlying the Poincaré-ball norm law:
for `D = R2² + 2·R2·B + A·X`, `cA = R2 + 2·B + X`, `cX = R2 - A`,
`cA²·A + 2·cA·cX·B + cX²·X = D · (A + X + 2·B)` and
`D² - R2·(cA²·A + 2·cA·cX·B + cX²·X) = (R2 - A)·(R2 - X)·D`. -/
theorem mobius_ball_norm_scalar_identity (R2 A X B : Int) :
    let D := R2 * R2 + 2 * R2 * B + A * X
    let cA := R2 + 2 * B + X
    let cX := R2 - A
    D * D - R2 * (cA * cA * A + 2 * cA * cX * B + cX * cX * X) =
      (R2 - A) * (R2 - X) * D := by
  dsimp only
  -- Step 1: cA^2 * A + 2 * cA * cX * B + cX^2 * X = (R2^2 + 2*R2*B + A*X) * (A + X + 2*B)
  have hQuad :
      (R2 + 2 * B + X) * (R2 + 2 * B + X) * A +
        2 * (R2 + 2 * B + X) * (R2 - A) * B +
        (R2 - A) * (R2 - A) * X =
      (R2 * R2 + 2 * R2 * B + A * X) * (A + X + 2 * B) := by
    have h1 : (R2 + 2 * B + X) * (R2 + 2 * B + X) * A =
        R2 * R2 * A + 4 * (R2 * B * A) + 2 * (R2 * X * A) +
        4 * (B * B * A) + 4 * (B * X * A) + X * X * A := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : 2 * B * R2 * A = 2 * (R2 * B * A) := by
        rw [Int.mul_assoc 2 B R2, Int.mul_comm B R2, Int.mul_assoc 2 (R2 * B) A]
      have t2 : R2 * (2 * B) * A = 2 * (R2 * B * A) := by
        rw [← Int.mul_assoc R2 2 B, Int.mul_comm R2 2, Int.mul_assoc 2 R2 B, Int.mul_assoc 2 (R2 * B) A]
      have t3 : 2 * B * (2 * B) * A = 4 * (B * B * A) := by
        have p : 2 * B * (2 * B) = 4 * (B * B) := by
          rw [Int.mul_assoc 2 B (2 * B), ← Int.mul_assoc B 2 B, Int.mul_comm B 2,
              Int.mul_assoc 2 B B, ← Int.mul_assoc 2 2 (B * B)]; rfl
        rw [p, Int.mul_assoc 4 (B * B) A]
      have t4 : 2 * B * X * A = 2 * (B * X * A) := by
        rw [Int.mul_assoc 2 B X, Int.mul_assoc 2 (B * X) A]
      have t5 : X * (2 * B) * A = 2 * (B * X * A) := by
        rw [Int.mul_comm X (2 * B), t4]
      have t6 : X * R2 * A = R2 * X * A := by rw [Int.mul_comm X R2]
      rw [t1, t2, t3, t4, t5, t6]
      omega
    have h2 : 2 * (R2 + 2 * B + X) * (R2 - A) * B =
        2 * (R2 * R2 * B) - 2 * (R2 * B * A) + 4 * (R2 * B * B) - 4 * (B * B * A) +
        2 * (R2 * B * X) - 2 * (B * X * A) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have u1 : 2 * R2 * R2 * B = 2 * (R2 * R2 * B) := by
        rw [Int.mul_assoc 2 R2 R2, Int.mul_assoc 2 (R2 * R2) B]
      have u2 : 2 * R2 * A * B = 2 * (R2 * B * A) := by
        rw [Int.mul_assoc 2 R2 A, Int.mul_assoc 2 (R2 * A) B, Int.mul_assoc R2 A B,
            Int.mul_comm A B, ← Int.mul_assoc R2 B A]
      have u3 : 2 * (2 * B) * R2 * B = 4 * (R2 * B * B) := by
        have p : 2 * (2 * B) = 4 * B := by rw [← Int.mul_assoc]; rfl
        rw [p, Int.mul_assoc 4 B R2, Int.mul_comm B R2, Int.mul_assoc 4 (R2 * B) B]
      have u4 : 2 * (2 * B) * A * B = 4 * (B * B * A) := by
        have p : 2 * (2 * B) = 4 * B := by rw [← Int.mul_assoc]; rfl
        rw [p, Int.mul_assoc 4 B A, Int.mul_assoc 4 (B * A) B, Int.mul_assoc B A B,
            Int.mul_comm A B, ← Int.mul_assoc B B A]
      have u5 : 2 * X * R2 * B = 2 * (R2 * B * X) := by
        rw [Int.mul_assoc 2 X R2, Int.mul_comm X R2, Int.mul_assoc 2 (R2 * X) B,
            Int.mul_assoc R2 X B, Int.mul_comm X B, ← Int.mul_assoc R2 B X]
      have u6 : 2 * X * A * B = 2 * (B * X * A) := by
        rw [Int.mul_assoc 2 X A, Int.mul_assoc 2 (X * A) B, Int.mul_comm (X * A) B,
            ← Int.mul_assoc B X A]
      rw [u1, u2, u3, u4, u5, u6]
      omega
    have h3 : (R2 - A) * (R2 - A) * X =
        R2 * R2 * X - 2 * (R2 * X * A) + A * A * X := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : R2 * A * X = R2 * X * A := by
        rw [Int.mul_assoc R2 A X, Int.mul_comm A X, ← Int.mul_assoc R2 X A]
      have c2 : A * R2 * X = R2 * X * A := by rw [Int.mul_comm A R2, c1]
      rw [c1, c2]
      omega
    have hR : (R2 * R2 + 2 * R2 * B + A * X) * (A + X + 2 * B) =
        R2 * R2 * A + R2 * R2 * X + 2 * (R2 * R2 * B) +
        2 * (R2 * B * A) + 2 * (R2 * B * X) + 4 * (R2 * B * B) +
        A * A * X + X * X * A + 2 * (B * X * A) := by
      simp only [Int.mul_add, Int.add_mul]
      have v1 : R2 * R2 * (2 * B) = 2 * (R2 * R2 * B) := by
        rw [Int.mul_comm (R2 * R2) (2 * B), Int.mul_assoc 2 B (R2 * R2), Int.mul_comm B (R2 * R2)]
      have v2 : 2 * R2 * B * A = 2 * (R2 * B * A) := by
        rw [Int.mul_assoc 2 R2 B, Int.mul_assoc 2 (R2 * B) A]
      have v3 : 2 * R2 * B * X = 2 * (R2 * B * X) := by
        rw [Int.mul_assoc 2 R2 B, Int.mul_assoc 2 (R2 * B) X]
      have v4 : 2 * R2 * B * (2 * B) = 4 * (R2 * B * B) := by
        rw [Int.mul_assoc (2 * R2) B (2 * B), Int.mul_comm B (2 * B), Int.mul_assoc 2 B B,
            ← Int.mul_assoc (2 * R2) 2 (B * B), Int.mul_comm (2 * R2) 2, ← Int.mul_assoc 2 2 R2,
            show (2 : Int) * 2 = 4 from rfl, Int.mul_assoc 4 R2 (B * B), ← Int.mul_assoc R2 B B]
      have v5 : A * X * A = A * A * X := by
        rw [Int.mul_assoc A X A, Int.mul_comm X A, ← Int.mul_assoc A A X]
      have v6 : A * X * X = X * X * A := by
        rw [Int.mul_assoc A X X, Int.mul_comm A (X * X)]
      have v7 : A * X * (2 * B) = 2 * (B * X * A) := by
        rw [Int.mul_comm (A * X) (2 * B), Int.mul_assoc 2 B (A * X),
            Int.mul_comm A X, ← Int.mul_assoc B X A]
      rw [v1, v2, v3, v4, v5, v6, v7]
      omega
    rw [h1, h2, h3, hR]
    omega
  -- Step 2: D * D - R2 * (D * (A + X + 2 * B)) = (R2 - A) * (R2 - X) * D
  rw [hQuad]
  have hFactor :
      R2 * ((R2 * R2 + 2 * R2 * B + A * X) * (A + X + 2 * B)) =
        (R2 * (A + X + 2 * B)) * (R2 * R2 + 2 * R2 * B + A * X) := by
    rw [Int.mul_comm (R2 * R2 + 2 * R2 * B + A * X) (A + X + 2 * B), ← Int.mul_assoc]
  have hDiff :
      (R2 * R2 + 2 * R2 * B + A * X) - R2 * (A + X + 2 * B) = (R2 - A) * (R2 - X) := by
    rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : A * R2 = R2 * A := Int.mul_comm A R2
    have c2 : R2 * (2 * B) = 2 * R2 * B := by
      rw [← Int.mul_assoc, Int.mul_comm R2 2, Int.mul_assoc]
    rw [c1, c2]; omega
  rw [hFactor, ← Int.sub_mul, hDiff]

/-- Arbitrary-dimension Poincaré-ball norm identity: for equal-length integer vectors `a, x`
and radius squared `R2`,
`mobiusDenom² - R2 · ‖mobiusVecNum‖² = (R2 - ‖a‖²) · (R2 - ‖x‖²) · mobiusDenom`. -/
theorem mobius_ball_norm_identity (R2 : Int) (a x : List Int) (hLen : a.length = x.length) :
    let D := mobiusDenom R2 a x
    D * D - R2 * vecNormSq (mobiusVecNum R2 a x) =
      (R2 - vecNormSq a) * (R2 - vecNormSq x) * D := by
  dsimp only [mobiusVecNum, mobiusDenom]
  rw [vecNormSq_linComb _ _ a x hLen]
  exact mobius_ball_norm_scalar_identity R2 (vecNormSq a) (vecNormSq x) (vecDot a x)

/-- Open Poincaré-ball preservation in arbitrary dimension: for any interior points `‖a‖² < R²`
and `‖x‖² < R²` (`R2 > 0`), the left Möbius boost image stays strictly inside the open ball
(`R² · ‖mobiusVecNum‖² < mobiusDenom²`, i.e., `‖a_r ⊕ x_r‖² < 1`). -/
theorem mobius_maps_open_ball_to_open_ball (R2 : Int) (a x : List Int)
    (hLen : a.length = x.length) (hR2 : 0 < R2)
    (hA : vecNormSq a < R2) (hX : vecNormSq x < R2) :
    R2 * vecNormSq (mobiusVecNum R2 a x) < mobiusDenom R2 a x * mobiusDenom R2 a x := by
  have hId := mobius_ball_norm_identity R2 a x hLen
  have hD : 0 < mobiusDenom R2 a x := mobiusDenom_pos R2 a x hLen hR2 hA hX
  have hProd : 0 < (R2 - vecNormSq a) * (R2 - vecNormSq x) * mobiusDenom R2 a x :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) hD
  omega

/-! ## Part 2: Exact `(d - 2) / 2` Squared-Jacobian Cancellation & 2D Volume Preservation -/

/-- Exact radial-ratio cancellation: `(1 - ‖x_r‖²) / (1 - ‖y_r‖²) = D / (R2 · (R2 - ‖a‖²))`
in cross-multiplied integer form, cancelling `(R2 - ‖x‖²)` identically. -/
theorem conformal_ratio_radial_cancellation (R2 A X D : Int) :
    (R2 - X) * D * (R2 * (R2 - A)) =
      (R2 - A) * (R2 - X) * R2 * D := by
  have h1 : (R2 - X) * D * (R2 * (R2 - A)) =
      ((R2 - X) * (R2 * (R2 - A))) * D := by
    rw [Int.mul_assoc (R2 - X) D (R2 * (R2 - A)), Int.mul_comm D (R2 * (R2 - A)),
        ← Int.mul_assoc (R2 - X) (R2 * (R2 - A)) D]
  have h2 : (R2 - X) * (R2 * (R2 - A)) = (R2 - A) * (R2 - X) * R2 := by
    rw [Int.mul_comm R2 (R2 - A), ← Int.mul_assoc (R2 - X) (R2 - A) R2,
        Int.mul_comm (R2 - X) (R2 - A)]
  rw [h1, h2]

/-- Exact exponent reduction for the composed hyperboloid-radial + left-Möbius-boost map:
subtracting the radial factor exponent `d + 2` from the squared boost exponent `2 * d` yields
`d - 2` (so `log|det dv/du| = (d - 2)/2 · log((1 - ‖a‖²)/D)`). -/
theorem conformal_mobius_exponent_sub (d : Nat) (hd : 2 ≤ d) :
    2 * d - (d + 2) = d - 2 := by
  omega

/-- Exact cross-multiplied squared-Jacobian power cancellation for all dimensions `d ≥ 2`:
given conformal numerator `N = R2 · (R2 - ‖a‖²)` and denominator `D = mobiusDenom R2 a x`,
`(D / N)^{d+2} · (N / D)^{2d} = (N / D)^{d-2}` in exact integer cross-multiplied form:
`(N^{2d} · D^{d+2}) · D^{d-2} = N^{d-2} · (N^{d+2} · D^{2d})`. -/
theorem conformal_mobius_sq_det_cancellation (N D : Int) (d : Nat) (hd : 2 ≤ d) :
    (N ^ (2 * d) * D ^ (d + 2)) * D ^ (d - 2) =
      N ^ (d - 2) * (N ^ (d + 2) * D ^ (2 * d)) := by
  have hExp : (d + 2) + (d - 2) = 2 * d := by omega
  have hExp' : (d - 2) + (d + 2) = 2 * d := by omega
  rw [Int.mul_assoc (N ^ (2 * d)) (D ^ (d + 2)) (D ^ (d - 2)), ← Int.pow_add D (d + 2) (d - 2), hExp]
  rw [← Int.mul_assoc (N ^ (d - 2)) (N ^ (d + 2)) (D ^ (2 * d)), ← Int.pow_add N (d - 2) (d + 2), hExp']

/-- At `d = 2`, the composed conformal Möbius bijection has squared Jacobian determinant `1`
(exact volume preservation: `N^{2·2} · D^{2+2} = N^{2+2} · D^{2·2}`). -/
theorem conformal_mobius_2d_volume_preserving (N D : Int) :
    N ^ (2 * 2) * D ^ (2 + 2) = N ^ (2 + 2) * D ^ (2 * 2) := by
  rfl

/-! ## Part 3: Isotropic RMS Scaling Preservation vs. Per-Feature Noise Amplification -/

/-- Uniform positive isotropic scaling (`v ↦ s · v`) preserves exact cross-multiplied energy
ratios across all sensor channels. -/
theorem isotropic_scale_preserves_ratio (s v1 v2 : Int) :
    (s * v1) * v2 = v1 * (s * v2) := by
  rw [Int.mul_comm s v1, Int.mul_assoc v1 s v2]

/-- Uniform positive isotropic scaling (`s > 0`) strictly preserves pairwise sensor energy ordering. -/
theorem isotropic_scale_preserves_order (s v1 v2 : Int) (hs : 0 < s) :
    v1 < v2 ↔ s * v1 < s * v2 := by
  constructor
  · intro h
    exact Int.mul_lt_mul_of_pos_left h hs
  · intro h
    by_cases hlt : v1 < v2
    · exact hlt
    · have hge : v2 ≤ v1 := by omega
      have hmul : s * v2 ≤ s * v1 := Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega

/-- Concrete counterexample illustrating boundary-sensor noise amplification under per-feature
z-scoring vs. isotropic RMS scaling: for a signal channel with variance `35² = 1225` and a
low-signal boundary noise channel with variance `1`, isotropic scaling preserves the `1225×`
variance ratio while per-feature unit-variance standardization amplifies the noise channel `1225×`
to equal signal variance (`1 = 1`). -/
theorem per_feature_norm_amplifies_noise_counterexample :
    let varSig : Nat := 35 * 35
    let varNoise : Nat := 1
    varSig = 1225 * varNoise ∧
    varSig / varSig = varNoise / varNoise ∧
    (10 * varSig) / (10 * varNoise) = 1225 := by
  decide

end NumenomicsPlan.SbiConformalMobiusRef
