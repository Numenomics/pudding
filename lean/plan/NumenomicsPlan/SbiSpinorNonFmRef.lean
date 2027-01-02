/-!
# `NumenomicsPlan.SbiSpinorNonFmRef` — Layer 2 Zero-Mathlib Contracts for Scaled Möbius Identities, Looped-Conditioner Metadata, Gilbert-Damped RoPE Modality Guards, and Non-FM SBI Capabilities

Pure, computable Lean 4 discrete algebraic theorems and declared-metadata admission checkers with
**zero Mathlib dependencies** and zero module imports, formalizing four architectural and
capability guardrails:

1. **Part 1 — Scaled-Integer Poincaré-Ball Möbius Identities & 2D Non-Commutativity:**
   Proves arbitrary-dimension integer Cauchy–Schwarz (`intCauchySchwarz_list`), strict positivity
   of the `R^4`-scaled Möbius denominator `R^4 + 2 R^2 (b · x) + ‖b‖^2 ‖x‖^2 > 0` for all
   interior ball points `‖b‖^2 < R^2, ‖x‖^2 < R^2` (`mobiusDenom_pos`), positivity of the
   scaled numerator factor (`mobiusConfNum_pos`), exact 1D homogeneous left-boost involution
   `T_{-b}(T_b(x)) = x` in cross-multiplied integer form (`mobius1d_left_involution`), and an
   explicit 2D interior counterexample proving left and right Möbius gyroaddition do not commute
   (`mobius2d_noncommutative`). (Discrete integer/rational algebraic identities only; continuous
   Riemannian conformality, spin-group structure, and Jacobian determinants are outside this
   zero-Mathlib module.)
2. **Part 2 — Looped Flow-Conditioner Metadata & Parameter-Budget Contract:**
   Audits declared Boolean/Nat metadata for Prelude–Core–Coda weight-tied looped flow conditioners
   (`checkHuginnLoopContract_sound`), rejecting stochastic evaluation-time halting depth,
   parameter-dependent halting schedules, and post-hoc warm-unrolling onto a converged single-pass
   stack, plus an arithmetic parameter-budget rearrangement given the prelude+coda overhead bound
   (`huginn_params_lt_untied`). (Fixed-point convergence dynamics are not proved here.)
3. **Part 3 — Linear Gilbert-Damped Frequency Monotonicity & Set-Modality Positional Guard:**
   Proves over exact natural-number parameters `(gamma0, alphaG, omega)` that the linear decay
   formula `gamma0 + 2 * alphaG * omega` is monotone in frequency (`gilbertDecay_monotone_freq`,
   `gilbertDecay_strict_monotone_freq`) and reduces to `gamma0` at `omega = 0`
   (`gilbertDecay_nope_eq_base`), and proves that `checkEncoderModality` rejects positional, RoPE,
   and causal-Ewald encodings on unordered `exchangeableSet` and `nestedSet` modalities
   (`checkEncoderModality_rejects_positional_on_sets`).
4. **Part 4 — Declared Capability & Guardrail Checker for Non-Flow-Matching SBI Methods:**
   Audits declared capability labels and diagnostic gates for Self-Consistency, Hybrid
   Reference-Flow + Ratio Classifier, Autoregressive Riemann-Bar + Lomax (requiring
   `baseHeadNormalized = true` when claiming `normalizedPosterior`), Conditional Mean Flow,
   Compositional Score SMC, and raw non-unit-schedule Equilibrium Matching
   (`checkNonFmContract_sound`), rejecting `NormalizedPosterior` claims on Conditional Mean Flow
   and Hybrid Ratio estimators, rejecting Hybrid Ratio refinement when declared base KL exceeds the
   configured threshold, and rejecting raw non-unit-schedule Equilibrium Matching on multimodal
   Bayesian targets.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiSpinorNonFmRef

/-! ## Part 1: Scaled-Integer Poincaré-Ball Möbius Identities & 2D Non-Commutativity -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Exact integer inner product `∑_i a_i * b_i`. -/
def vecDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + vecDot as bs

/-- Exact integer squared Euclidean norm `∑_i a_i^2`. -/
def vecNormSq : List Int → Int
  | [] => 0
  | a :: as => a * a + vecNormSq as

private theorem vecNormSq_nonneg : ∀ xs : List Int, 0 ≤ vecNormSq xs
  | [] => by simp [vecNormSq]
  | x :: xs => by
    simp only [vecNormSq]
    have h1 := int_sq_nonneg x
    have h2 := vecNormSq_nonneg xs
    omega

private theorem cauchy_step_aux (b x B X D : Int)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hCS : D * D ≤ B * X) :
    (b * x + D) * (b * x + D) ≤ (b * b + B) * (x * x + X) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hDsq : D * D ≤ 0 := by simpa using hCS
    have hD0 : D = 0 := by
      by_cases h : D = 0
      · exact h
      · by_cases hp : 0 < D
        · have := Int.mul_pos hp hp; omega
        · have hn : 0 < -D := by omega
          have hpos := Int.mul_pos hn hn
          rw [Int.neg_mul_neg] at hpos
          omega
    subst hD0
    have hBx : 0 ≤ B * (x * x) := Int.mul_nonneg hB (int_sq_nonneg x)
    have hexp : (b * b + B) * (x * x + 0) - (b * x + 0) * (b * x + 0) = B * (x * x) := by
      have h1 : (b * b + B) * (x * x + 0) = (b * b) * (x * x) + B * (x * x) := by
        rw [Int.add_zero, Int.add_mul]
      have h2 : (b * x + 0) * (b * x + 0) = (b * b) * (x * x) := by
        rw [Int.add_zero]
        have h3 : (b * x) * (b * x) = b * (x * (b * x)) := Int.mul_assoc b x (b * x)
        have h4 : x * (b * x) = b * (x * x) := by
          rw [← Int.mul_assoc, Int.mul_comm x b, Int.mul_assoc]
        rw [h3, h4, ← Int.mul_assoc]
      rw [h1, h2]
      omega
    omega
  · have hXpos : 0 < X := by omega
    have hdiff :
        X * ((b * b + B) * (x * x + X) - (b * x + D) * (b * x + D)) =
        (b * X - x * D) * (b * X - x * D) + (x * x + X) * (B * X - D * D) := by
      have h1 : (b * b + B) * (x * x + X) =
          b * b * (x * x) + b * b * X + B * (x * x) + B * X := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      have h2 : (b * x + D) * (b * x + D) =
          b * b * (x * x) + 2 * (b * x * D) + D * D := by
        have hbx : (b * x) * (b * x) = b * b * (x * x) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x b x, Int.mul_comm x b, Int.mul_assoc b x x,
              ← Int.mul_assoc]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, hbx]
        have hcomm : D * (b * x) = b * x * D := Int.mul_comm D (b * x)
        rw [hcomm]
        omega
      have hL : (b * b + B) * (x * x + X) - (b * x + D) * (b * x + D) =
          b * b * X + B * (x * x) + B * X - 2 * (b * x * D) - D * D := by
        rw [h1, h2]; omega
      have hsq : (b * X - x * D) * (b * X - x * D) =
          (b * X) * (b * X) - 2 * ((b * X) * (x * D)) + (x * D) * (x * D) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hcomm : (x * D) * (b * X) = (b * X) * (x * D) := Int.mul_comm _ _
        rw [hcomm]; omega
      have hA1 : X * (b * b * X) = (b * X) * (b * X) := by
        rw [Int.mul_comm X (b * b * X), Int.mul_assoc (b * b) X X]
        rw [Int.mul_assoc b b (X * X), ← Int.mul_assoc b X X, Int.mul_comm b X,
            Int.mul_assoc X b X, ← Int.mul_assoc b X (b * X), Int.mul_comm X b]
      have hA2 : X * (2 * (b * x * D)) = 2 * ((b * X) * (x * D)) := by
        have t1 : X * (2 * (b * x * D)) = 2 * (X * (b * x * D)) := by
          rw [← Int.mul_assoc, Int.mul_comm X 2, Int.mul_assoc]
        have t2 : X * (b * x * D) = (b * X) * (x * D) := by
          rw [Int.mul_assoc b x D, ← Int.mul_assoc X b (x * D), Int.mul_comm X b]
        rw [t1, t2]
      have hA3 : X * (B * (x * x)) = (x * x) * (B * X) := by
        rw [Int.mul_comm X (B * (x * x)), Int.mul_assoc B (x * x) X,
            Int.mul_comm (x * x) X, ← Int.mul_assoc B X (x * x), Int.mul_comm (B * X) (x * x)]
      have hA4 : (x * x) * (D * D) = (x * D) * (x * D) := by
        rw [Int.mul_assoc x x (D * D), ← Int.mul_assoc x D D, Int.mul_comm x D,
            Int.mul_assoc D x D, ← Int.mul_assoc x D (x * D), Int.mul_comm D x]
      have hLHS : X * ((b * b + B) * (x * x + X) - (b * x + D) * (b * x + D)) =
          X * (b * b * X) + X * (B * (x * x)) + X * (B * X) - X * (2 * (b * x * D)) - X * (D * D) := by
        rw [hL, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have hRHS : (b * X - x * D) * (b * X - x * D) + (x * x + X) * (B * X - D * D) =
          (b * X) * (b * X) - 2 * ((b * X) * (x * D)) + (x * D) * (x * D) +
          ((x * x) * (B * X) - (x * x) * (D * D)) + (X * (B * X) - X * (D * D)) := by
        rw [hsq, Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [hLHS, hRHS, hA1, hA2, hA3, hA4]
      omega
    have hT1 : 0 ≤ (b * X - x * D) * (b * X - x * D) := int_sq_nonneg _
    have hT2 : 0 ≤ (x * x + X) * (B * X - D * D) := by
      have hxsq := int_sq_nonneg x
      exact Int.mul_nonneg (by omega) (by omega)
    have hProdNonneg : 0 ≤ X * ((b * b + B) * (x * x + X) - (b * x + D) * (b * x + D)) := by
      rw [hdiff]; omega
    by_cases hNonneg : 0 ≤ (b * b + B) * (x * x + X) - (b * x + D) * (b * x + D)
    · omega
    · have hNeg : 0 < -((b * b + B) * (x * x + X) - (b * x + D) * (b * x + D)) := by omega
      have hPos := Int.mul_pos hXpos hNeg
      rw [Int.mul_neg] at hPos
      omega

/-- Exact arbitrary-dimension integer Cauchy–Schwarz inequality:
`(b · x)^2 ≤ ‖b‖^2 * ‖x‖^2` for all equal-length integer vectors `b` and `x`. -/
theorem intCauchySchwarz_list :
    ∀ (bs xs : List Int), bs.length = xs.length →
      vecDot bs xs * vecDot bs xs ≤ vecNormSq bs * vecNormSq xs
  | [], [], _ => by simp [vecDot, vecNormSq]
  | _ :: _, [], hLen => by simp at hLen
  | [], _ :: _, hLen => by simp at hLen
  | b :: bs, x :: xs, hLen => by
    have hLen' : bs.length = xs.length := by simpa using hLen
    have ih := intCauchySchwarz_list bs xs hLen'
    simp only [vecDot, vecNormSq]
    exact cauchy_step_aux b x (vecNormSq bs) (vecNormSq xs) (vecDot bs xs)
      (vecNormSq_nonneg bs) (vecNormSq_nonneg xs) ih

/-- Scaled integer conformal denominator of left Möbius boost `T_b(x) = b ⊕ x` on a Poincaré ball
of integer radius `R` (`R2 = R^2`): `R^4 + 2 R^2 (b · x) + ‖b‖^2 ‖x‖^2`. -/
def mobiusDenom (R2 : Int) (b x : List Int) : Int :=
  R2 * R2 + 2 * R2 * vecDot b x + vecNormSq b * vecNormSq x

private theorem mobiusDenom_pos_aux (R2 nb nx bx : Int)
    (hR2 : 0 < R2) (hNb0 : 0 ≤ nb) (hNx0 : 0 ≤ nx)
    (hB : nb < R2) (hX : nx < R2) (hCS : bx * bx ≤ nb * nx) :
    0 < R2 * R2 + 2 * R2 * bx + nb * nx := by
  have hR2sq : 0 < R2 * R2 := Int.mul_pos hR2 hR2
  have hNbNx_lt : nb * nx < R2 * R2 := by
    have h1 : nb * nx ≤ nb * R2 := Int.mul_le_mul_of_nonneg_left (by omega) hNb0
    have h2 : nb * R2 < R2 * R2 := Int.mul_lt_mul_of_pos_right hB hR2
    omega
  by_cases hbx : 0 ≤ bx
  · have hmid : 0 ≤ 2 * R2 * bx := Int.mul_nonneg (by omega) hbx
    have hprod : 0 ≤ nb * nx := Int.mul_nonneg hNb0 hNx0
    omega
  · let S := R2 * R2 + nb * nx
    let T := -(2 * R2 * bx)
    have hSpos : 0 < S := by
      have hprod : 0 ≤ nb * nx := Int.mul_nonneg hNb0 hNx0
      change 0 < R2 * R2 + nb * nx
      omega
    have hTpos : 0 < T := by
      have hneg : 0 < -bx := by omega
      have h1 : 0 < (2 * R2) * (-bx) := Int.mul_pos (by omega) hneg
      have h2 : (2 * R2) * (-bx) = -(2 * R2 * bx) := Int.mul_neg (2 * R2) bx
      change 0 < -(2 * R2 * bx)
      omega
    have hId : S * S - T * T =
        (R2 * R2 - nb * nx) * (R2 * R2 - nb * nx) + 4 * (R2 * R2) * (nb * nx - bx * bx) := by
      have hTsq : T * T = 4 * (R2 * R2) * (bx * bx) := by
        show (-(2 * R2 * bx)) * (-(2 * R2 * bx)) = 4 * (R2 * R2) * (bx * bx)
        rw [Int.neg_mul_neg]
        have t1 : (2 * R2 * bx) * (2 * R2 * bx) = (2 * R2) * (2 * R2) * (bx * bx) := by
          rw [Int.mul_assoc, ← Int.mul_assoc bx (2 * R2) bx, Int.mul_comm bx (2 * R2),
              Int.mul_assoc (2 * R2) bx bx, ← Int.mul_assoc]
        have t2 : (2 * R2) * (2 * R2) = 4 * (R2 * R2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc R2 2 R2, Int.mul_comm R2 2,
              Int.mul_assoc 2 R2 R2, ← Int.mul_assoc]
          rfl
        rw [t1, t2]
      have hSsq : S * S =
          (R2 * R2) * (R2 * R2) + 2 * ((R2 * R2) * (nb * nx)) + (nb * nx) * (nb * nx) := by
        show (R2 * R2 + nb * nx) * (R2 * R2 + nb * nx) = _
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hc : (nb * nx) * (R2 * R2) = (R2 * R2) * (nb * nx) := Int.mul_comm _ _
        rw [hc]; omega
      have hDsq : (R2 * R2 - nb * nx) * (R2 * R2 - nb * nx) =
          (R2 * R2) * (R2 * R2) - 2 * ((R2 * R2) * (nb * nx)) + (nb * nx) * (nb * nx) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : (nb * nx) * (R2 * R2) = (R2 * R2) * (nb * nx) := Int.mul_comm _ _
        rw [hc]; omega
      have h4 : 4 * (R2 * R2) * (nb * nx - bx * bx) =
          4 * ((R2 * R2) * (nb * nx)) - 4 * (R2 * R2) * (bx * bx) := by
        rw [Int.mul_sub, Int.mul_assoc 4 (R2 * R2) (nb * nx)]
      rw [hTsq, hSsq, hDsq, h4]
      omega
    have hDiffPos : 0 < (R2 * R2 - nb * nx) * (R2 * R2 - nb * nx) :=
      Int.mul_pos (by omega) (by omega)
    have hExtraNonneg : 0 ≤ 4 * (R2 * R2) * (nb * nx - bx * bx) :=
      Int.mul_nonneg (by omega) (by omega)
    have hSqGt : T * T < S * S := by omega
    by_cases hST : T < S
    · have hEq : R2 * R2 + 2 * R2 * bx + nb * nx = S - T := by
        show R2 * R2 + 2 * R2 * bx + nb * nx = (R2 * R2 + nb * nx) - -(2 * R2 * bx)
        omega
      rw [hEq]; omega
    · have hLe : S ≤ T := by omega
      have hSqLe : S * S ≤ T * T := by
        have h1 : S * S ≤ S * T := Int.mul_le_mul_of_nonneg_left hLe (by omega)
        have h2 : S * T ≤ T * T := Int.mul_le_mul_of_nonneg_right hLe (by omega)
        omega
      omega

/-- Strict positivity of the Poincaré-ball Möbius conformal denominator for arbitrary-dimension
interior points `‖b‖^2 < R^2` and `‖x‖^2 < R^2`. -/
theorem mobiusDenom_pos (R2 : Int) (b x : List Int)
    (hLen : b.length = x.length)
    (hR2 : 0 < R2) (hB : vecNormSq b < R2) (hX : vecNormSq x < R2) :
    0 < mobiusDenom R2 b x :=
  mobiusDenom_pos_aux R2 (vecNormSq b) (vecNormSq x) (vecDot b x) hR2
    (vecNormSq_nonneg b) (vecNormSq_nonneg x) hB hX (intCauchySchwarz_list b x hLen)

/-- Strict positivity of the scaled conformal numerator `(R^2 - ‖b‖^2) * R^2` for any interior
boost `‖b‖^2 < R^2`. -/
theorem mobiusConfNum_pos (R2 : Int) (b : List Int) (hR2 : 0 < R2) (hB : vecNormSq b < R2) :
    0 < (R2 - vecNormSq b) * R2 :=
  Int.mul_pos (by omega) hR2

/-- Exact 1D homogeneous Möbius boost of rational `x / R` by boost `b / R`:
`T_{b/R}(x/R) = (R * (b + x)) / (R^2 + b * x)` returned as `(num, den)`. -/
def mobius1dBoost (R b x : Int) : Int × Int :=
  (R * (b + x), R * R + b * x)

/-- Exact 1D homogeneous left-boost involution in cross-multiplied integer form:
applying `T_{-b/R}` to `T_{b/R}(x/R) = (n1, d1)` gives `(n2, d2) = (R*n1 - b*d1, R*d1 - b*n1)`
satisfying `n2 * R = x * d2` (with `d2 = (R^2 - b^2) * R > 0` for interior `b^2 < R^2`, `0 < R`). -/
theorem mobius1d_left_involution (R b x : Int) (hR : 0 < R) (hB : b * b < R * R) :
    let p1 := mobius1dBoost R b x
    let n2 := R * p1.1 - b * p1.2
    let d2 := R * p1.2 - b * p1.1
    n2 * R = x * d2 ∧ 0 < d2 := by
  dsimp only [mobius1dBoost]
  have hn2 : R * (R * (b + x)) - b * (R * R + b * x) = (R * R - b * b) * x := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul]
    rw [← Int.mul_assoc R R b, ← Int.mul_assoc R R x, ← Int.mul_assoc b b x]
    have hc : b * (R * R) = R * R * b := Int.mul_comm b (R * R)
    rw [hc]; omega
  have hd2 : R * (R * R + b * x) - b * (R * (b + x)) = (R * R - b * b) * R := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul]
    have t1 : R * (b * x) = b * (R * x) := by
      rw [← Int.mul_assoc, Int.mul_comm R b, Int.mul_assoc]
    have t2 : b * (R * b) = b * b * R := by
      rw [← Int.mul_assoc, Int.mul_comm b R, Int.mul_assoc, Int.mul_comm R (b * b)]
    have t3 : R * (R * R) = R * R * R := (Int.mul_assoc R R R).symm
    rw [t1, t2, t3]; omega
  constructor
  · rw [hn2, hd2]
    rw [Int.mul_assoc, Int.mul_comm x R, ← Int.mul_assoc, Int.mul_comm ((R * R - b * b) * R) x]
  · rw [hd2]
    exact Int.mul_pos (by omega) hR

/-- `R^4`-scaled 2D left Möbius gyroaddition numerator `R * (b_r ⊕ x_r)` for ball radius `R`
(`R2 = R^2`, `b_r = b / R`, `x_r = x / R`): dividing `mobius2dNum R2 b1 b2 x1 x2` by
`mobiusDenom R2 [b1, b2] [x1, x2]` gives the exact `R`-scaled Poincaré-ball coordinates
`R * ((b/R) ⊕ (x/R))`. -/
def mobius2dNum (R2 b1 b2 x1 x2 : Int) : Int × Int :=
  let bx := b1 * x1 + b2 * x2
  let nb := b1 * b1 + b2 * b2
  let nx := x1 * x1 + x2 * x2
  let cB := R2 + 2 * bx + nx
  let cX := R2 - nb
  (R2 * (cB * b1 + cX * x1), R2 * (cB * b2 + cX * x2))

/-- Explicit 2D interior counterexample (`R^2 = 4`, `b = (1, 0)`, `x = (0, 1)`, both strictly
inside `‖·‖^2 = 1 < 4`) proving Möbius gyroaddition is non-commutative (`b ⊕ x ≠ x ⊕ b`):
right addition `x ⊕ b` does not equal the left conformal boost `b ⊕ x`. -/
theorem mobius2d_noncommutative :
    let R2 : Int := 4
    let b1 : Int := 1; let b2 : Int := 0
    let x1 : Int := 0; let x2 : Int := 1
    b1 * b1 + b2 * b2 < R2 ∧
    x1 * x1 + x2 * x2 < R2 ∧
    mobiusDenom R2 [b1, b2] [x1, x2] = mobiusDenom R2 [x1, x2] [b1, b2] ∧
    mobius2dNum R2 b1 b2 x1 x2 ≠ mobius2dNum R2 x1 x2 b1 b2 := by
  decide

/-! ## Part 2: Looped Flow-Conditioner Metadata & Parameter-Budget Contract -/

/-- Declared metadata descriptor for a weight-tied Prelude–Core–Coda looped flow conditioner. -/
structure HuginnLoopInput where
  rBpttFixed : Nat
  evalDepth : Nat
  anchorFromPrelude : Bool
  evalDeterministicHalting : Bool
  evalHaltingObsOnly : Bool
  trainedFromScratch : Bool
  rltOnlyInConditioner : Bool
  deriving DecidableEq, Repr, Inhabited

def HuginnLoopValid (input : HuginnLoopInput) : Prop :=
  1 ≤ input.rBpttFixed ∧
  1 ≤ input.evalDepth ∧
  input.anchorFromPrelude = true ∧
  input.evalDeterministicHalting = true ∧
  input.evalHaltingObsOnly = true ∧
  input.trainedFromScratch = true ∧
  input.rltOnlyInConditioner = true

def checkHuginnLoopContract (input : HuginnLoopInput) : Except String Unit :=
  if input.rBpttFixed == 0 then
    .error "HUGINN_ZERO_BPTT_DEPTH"
  else if input.evalDepth == 0 then
    .error "HUGINN_ZERO_EVAL_DEPTH"
  else if !input.anchorFromPrelude then
    .error "HUGINN_MISSING_PRELUDE_ANCHOR"
  else if !input.evalDeterministicHalting then
    .error "HUGINN_STOCHASTIC_EVAL_HALTING"
  else if !input.evalHaltingObsOnly then
    .error "HUGINN_PARAM_DEPENDENT_HALTING"
  else if !input.trainedFromScratch then
    .error "HUGINN_POSTHOC_WARM_UNROLL_FORBIDDEN"
  else if !input.rltOnlyInConditioner then
    .error "HUGINN_RLT_LEAKED_TO_FLOW_STATE"
  else
    .ok ()

theorem checkHuginnLoopContract_sound (input : HuginnLoopInput) :
    checkHuginnLoopContract input = .ok () ↔ HuginnLoopValid input := by
  unfold checkHuginnLoopContract HuginnLoopValid
  cases hb : input.rBpttFixed with
  | zero => simp
  | succ _ =>
    cases he : input.evalDepth with
    | zero => simp
    | succ _ =>
      cases ha : input.anchorFromPrelude <;>
        cases hd : input.evalDeterministicHalting <;>
        cases ho : input.evalHaltingObsOnly <;>
        cases hs : input.trainedFromScratch <;>
        cases hr : input.rltOnlyInConditioner <;>
        simp

theorem checkHuginnLoopContract_rejects_stochastic_eval (input : HuginnLoopInput)
    (hStoch : input.evalDeterministicHalting = false) :
    checkHuginnLoopContract input ≠ .ok () := by
  intro h
  have hv := (checkHuginnLoopContract_sound input).mp h
  unfold HuginnLoopValid at hv
  rw [hStoch] at hv
  cases hv.2.2.2.1

theorem checkHuginnLoopContract_rejects_param_halting (input : HuginnLoopInput)
    (hLeak : input.evalHaltingObsOnly = false) :
    checkHuginnLoopContract input ≠ .ok () := by
  intro h
  have hv := (checkHuginnLoopContract_sound input).mp h
  unfold HuginnLoopValid at hv
  rw [hLeak] at hv
  cases hv.2.2.2.2.1

theorem checkHuginnLoopContract_rejects_posthoc_unroll (input : HuginnLoopInput)
    (hPost : input.trainedFromScratch = false) :
    checkHuginnLoopContract input ≠ .ok () := by
  intro h
  have hv := (checkHuginnLoopContract_sound input).mp h
  unfold HuginnLoopValid at hv
  rw [hPost] at hv
  cases hv.2.2.2.2.2.1

/-- Arithmetic parameter-budget rearrangement: if prelude + coda overhead is strictly smaller
than `(depth - 1) * coreParams` (which forces `depth ≥ 2` and `coreParams ≥ 1`), then a single
weight-tied core plus prelude and coda uses fewer parameters than `depth` untied `coreParams`
blocks. -/
theorem huginn_params_lt_untied (preParams coreParams codaParams depth : Nat)
    (hOverhead : preParams + codaParams < (depth - 1) * coreParams) :
    preParams + coreParams + codaParams < depth * coreParams := by
  have hDepthPos : 1 ≤ depth := by
    cases depth with
    | zero => simp at hOverhead
    | succ _ => omega
  have hsplit : depth * coreParams = (depth - 1) * coreParams + coreParams := by
    cases depth with
    | zero => omega
    | succ d =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul]
  omega

/-! ## Part 3: Linear Gilbert-Damped Frequency Monotonicity & Set-Modality Positional Guard -/

/-- Exact natural-number linear frequency-damping formula `Γ_0 + 2 * α_G * Ω`. -/
def gilbertDecay (gamma0 alphaG omega : Nat) : Nat :=
  gamma0 + 2 * alphaG * omega

/-- The linear Gilbert-damped formula `Γ_0 + 2 * α_G * Ω` is non-decreasing in frequency `Ω`. -/
theorem gilbertDecay_monotone_freq (gamma0 alphaG omega1 omega2 : Nat) (h : omega1 ≤ omega2) :
    gilbertDecay gamma0 alphaG omega1 ≤ gilbertDecay gamma0 alphaG omega2 := by
  unfold gilbertDecay
  have hmul : 2 * alphaG * omega1 ≤ 2 * alphaG * omega2 := Nat.mul_le_mul_left (2 * alphaG) h
  omega

/-- For strictly positive Gilbert damping `α_G > 0`, higher rotary frequencies strictly decay
faster than lower frequencies. -/
theorem gilbertDecay_strict_monotone_freq (gamma0 alphaG omega1 omega2 : Nat)
    (hAlpha : 0 < alphaG) (h : omega1 < omega2) :
    gilbertDecay gamma0 alphaG omega1 < gilbertDecay gamma0 alphaG omega2 := by
  unfold gilbertDecay
  have h2 : 0 < 2 * alphaG := by omega
  have hmul : 2 * alphaG * omega1 < 2 * alphaG * omega2 := Nat.mul_lt_mul_of_pos_left h h2
  omega

/-- Zero-frequency NoPE heads (`Ω = 0`) preserve pure base decay `Γ_0`. -/
theorem gilbertDecay_nope_eq_base (gamma0 alphaG : Nat) :
    gilbertDecay gamma0 alphaG 0 = gamma0 := by
  simp [gilbertDecay]

inductive ObsModalityKind where
  | dense
  | sequence1d
  | exchangeableSet
  | nestedSet
  deriving DecidableEq, Repr, Inhabited

inductive PositionalEncodingKind where
  | none
  | standardRope
  | abelianGilbertRope
  | nonAbelianLoxoRel
  | causalEwald
  deriving DecidableEq, Repr, Inhabited

def EncoderModalityValid (modality : ObsModalityKind) (posEnc : PositionalEncodingKind) : Prop :=
  match modality with
  | .exchangeableSet | .nestedSet => posEnc = .none
  | .dense => posEnc = .none
  | .sequence1d => True

/-- Declared encoder modality guard: unordered sets (`exchangeableSet`, `nestedSet`) and fixed
dense vectors forbid positional/RoPE/causal encodings that break permutation invariance or lack
temporal ordering; `sequence1d` permits positional encodings. -/
def checkEncoderModality (modality : ObsModalityKind) (posEnc : PositionalEncodingKind) :
    Except String Unit :=
  match modality, posEnc with
  | .sequence1d, _ => .ok ()
  | .exchangeableSet, .none => .ok ()
  | .nestedSet, .none => .ok ()
  | .dense, .none => .ok ()
  | .exchangeableSet, _ => .error "MODALITY_POSITIONAL_ON_EXCHANGEABLE_SET"
  | .nestedSet, _ => .error "MODALITY_POSITIONAL_ON_NESTED_SET"
  | .dense, _ => .error "MODALITY_POSITIONAL_ON_DENSE"

theorem checkEncoderModality_sound (modality : ObsModalityKind) (posEnc : PositionalEncodingKind) :
    checkEncoderModality modality posEnc = .ok () ↔ EncoderModalityValid modality posEnc := by
  cases modality <;> cases posEnc <;> simp [checkEncoderModality, EncoderModalityValid]

theorem checkEncoderModality_rejects_positional_on_sets
    (modality : ObsModalityKind) (posEnc : PositionalEncodingKind)
    (hSet : modality = .exchangeableSet ∨ modality = .nestedSet) (hPos : posEnc ≠ .none) :
    checkEncoderModality modality posEnc ≠ .ok () := by
  intro h
  have hv := (checkEncoderModality_sound modality posEnc).mp h
  rcases hSet with rfl | rfl <;> exact hPos hv

/-! ## Part 4: Declared Capability & Guardrail Checker for Non-Flow-Matching SBI Methods -/

inductive NonFmMethodKind where
  | selfConsistencyFlow
  | hybridFlowRatioPsis
  | arRiemannBarLomax
  | conditionalMeanFlow
  | compositionalScoreSmc
  | rawEqmNonUnitSchedule
  deriving DecidableEq, Repr, Inhabited

inductive NonFmCapability where
  | normalizedPosterior
  | unnormalizedRatio
  | posteriorSampler
  deriving DecidableEq, Repr, Inhabited

structure NonFmContractInput where
  method : NonFmMethodKind
  claimedCapability : NonFmCapability
  baseHeadNormalized : Bool
  psisGateEnabled : Bool
  baseKlNatsX100 : Nat
  maxHybridKlNatsX100 : Nat
  targetIsMultimodalBayesian : Bool
  deriving DecidableEq, Repr, Inhabited

def NonFmContractValid (input : NonFmContractInput) : Prop :=
  match input.method with
  | .selfConsistencyFlow =>
      input.claimedCapability = .normalizedPosterior → input.baseHeadNormalized = true
  | .hybridFlowRatioPsis =>
      input.claimedCapability ≠ .normalizedPosterior ∧
      input.psisGateEnabled = true ∧
      input.baseKlNatsX100 ≤ input.maxHybridKlNatsX100
  | .arRiemannBarLomax =>
      input.claimedCapability = .normalizedPosterior → input.baseHeadNormalized = true
  | .conditionalMeanFlow =>
      input.claimedCapability = .posteriorSampler
  | .compositionalScoreSmc =>
      input.claimedCapability = .posteriorSampler
  | .rawEqmNonUnitSchedule =>
      input.claimedCapability = .posteriorSampler ∧
      input.targetIsMultimodalBayesian = false

def checkNonFmContract (input : NonFmContractInput) : Except String Unit :=
  match input.method with
  | .selfConsistencyFlow =>
      if input.claimedCapability == .normalizedPosterior && !input.baseHeadNormalized then
        .error "NONFM_SC_BASE_NOT_NORMALIZED"
      else
        .ok ()
  | .hybridFlowRatioPsis =>
      if input.claimedCapability == .normalizedPosterior then
        .error "NONFM_HYBRID_RATIO_CLAIMS_NORMALIZED"
      else if !input.psisGateEnabled then
        .error "NONFM_HYBRID_RATIO_MISSING_PSIS_GATE"
      else if input.baseKlNatsX100 > input.maxHybridKlNatsX100 then
        .error "NONFM_HYBRID_RATIO_HIGH_BASE_KL"
      else
        .ok ()
  | .arRiemannBarLomax =>
      if input.claimedCapability == .normalizedPosterior && !input.baseHeadNormalized then
        .error "NONFM_AR_BAR_HEAD_NOT_NORMALIZED"
      else
        .ok ()
  | .conditionalMeanFlow =>
      if input.claimedCapability != .posteriorSampler then
        .error "NONFM_CMF_MUST_BE_SAMPLER"
      else
        .ok ()
  | .compositionalScoreSmc =>
      if input.claimedCapability != .posteriorSampler then
        .error "NONFM_CSM_MUST_BE_SAMPLER"
      else
        .ok ()
  | .rawEqmNonUnitSchedule =>
      if input.claimedCapability != .posteriorSampler then
        .error "NONFM_EQM_MUST_BE_SAMPLER"
      else if input.targetIsMultimodalBayesian then
        .error "NONFM_RAW_EQM_FORBIDDEN_ON_MULTIMODAL_BAYESIAN"
      else
        .ok ()

theorem checkNonFmContract_sound (input : NonFmContractInput) :
    checkNonFmContract input = .ok () ↔ NonFmContractValid input := by
  unfold checkNonFmContract NonFmContractValid
  cases hm : input.method <;> cases hc : input.claimedCapability <;>
    cases hb : input.baseHeadNormalized <;> cases hp : input.psisGateEnabled <;>
    cases hmulti : input.targetIsMultimodalBayesian <;>
    by_cases hkl : input.baseKlNatsX100 ≤ input.maxHybridKlNatsX100 <;>
    simp [hkl, Nat.not_lt.mpr, Nat.lt_of_not_le] <;> omega

theorem checkNonFmContract_rejects_cmf_normalized (input : NonFmContractInput)
    (hm : input.method = .conditionalMeanFlow)
    (hc : input.claimedCapability = .normalizedPosterior) :
    checkNonFmContract input ≠ .ok () := by
  intro h
  have hv := (checkNonFmContract_sound input).mp h
  unfold NonFmContractValid at hv
  rw [hm, hc] at hv
  cases hv

theorem checkNonFmContract_rejects_hybrid_ratio_normalized (input : NonFmContractInput)
    (hm : input.method = .hybridFlowRatioPsis)
    (hc : input.claimedCapability = .normalizedPosterior) :
    checkNonFmContract input ≠ .ok () := by
  intro h
  have hv := (checkNonFmContract_sound input).mp h
  unfold NonFmContractValid at hv
  rw [hm, hc] at hv
  exact hv.1 rfl

theorem checkNonFmContract_rejects_hybrid_ratio_high_kl (input : NonFmContractInput)
    (hm : input.method = .hybridFlowRatioPsis)
    (hkl : input.maxHybridKlNatsX100 < input.baseKlNatsX100) :
    checkNonFmContract input ≠ .ok () := by
  intro h
  have hv := (checkNonFmContract_sound input).mp h
  unfold NonFmContractValid at hv
  rw [hm] at hv
  have hle := hv.2.2
  omega

theorem checkNonFmContract_rejects_raw_eqm_multimodal (input : NonFmContractInput)
    (hm : input.method = .rawEqmNonUnitSchedule)
    (hmulti : input.targetIsMultimodalBayesian = true) :
    checkNonFmContract input ≠ .ok () := by
  intro h
  have hv := (checkNonFmContract_sound input).mp h
  unfold NonFmContractValid at hv
  rw [hm, hmulti] at hv
  cases hv.2

end NumenomicsPlan.SbiSpinorNonFmRef
