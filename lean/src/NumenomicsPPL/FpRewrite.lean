import NumenomicsPPL.IR
import NumenomicsPPL.LogQuadMv

/-!
# Real semantics of stable floating-point rewrites

These identities justify replacing a factor before lowering it to the existing MapOps.
Bounds concern the selected exponential arguments. Rounding, underflow, and the behavior
of non-finite machine inputs are outside this real-valued semantics.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace NumenomicsPPL

section Factors

variable {X : Type*} [MeasurableSpace X] (base : Measure X)
  (before after : List (LogFactor X)) {f g : LogFactor X}

/-- Replace one factor at any position, leaving the base and both neighboring lists intact. -/
theorem denote_expr_congr (h : ∀ x, f.fn x = g.fn x) :
    (DensitySpec.mk base (before ++ f :: after)).denote =
      (DensitySpec.mk base (before ++ g :: after)).denote := by
  have heq : f = g := by
    cases f
    cases g
    congr 1
    exact funext h
  rw [heq]

/-- Pointwise equality gives exact reconstruction by the identity kernel. -/
def soundRewrite_expr_congr (h : ∀ x, f.fn x = g.fn x) :
    SoundRewrite X X (DensitySpec.mk base (before ++ f :: after)).denote where
  ν := (DensitySpec.mk base (before ++ g :: after)).denote
  K := Kernel.id
  markov := inferInstance
  sound := by
    rw [← denote_expr_congr base before after h]
    exact (SoundRewrite.refl _).sound

end Factors

/-! ## Scalar MapOp specifications -/

def log1p (x : ℝ) : ℝ := Real.log (1 + x)
def expm1 (x : ℝ) : ℝ := Real.exp x - 1
def log1pExp (x : ℝ) : ℝ := log1p (Real.exp x)
def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹
def logit (x : ℝ) : ℝ := Real.log x - log1p (-x)
def logDiffExp (a b : ℝ) : ℝ := Real.log (Real.exp a - Real.exp b)
def cloglogInv (x : ℝ) : ℝ := -expm1 (-Real.exp x)

theorem fp_log_one_add (x : ℝ) : Real.log (1 + x) = log1p x := rfl

theorem fp_log_add_one (x : ℝ) : Real.log (x + 1) = log1p x := by
  rw [add_comm, fp_log_one_add]

theorem fp_exp_sub_one (x : ℝ) : Real.exp x - 1 = expm1 x := rfl

theorem fp_log_one_add_exp (x : ℝ) : Real.log (1 + Real.exp x) = log1pExp x := rfl

theorem fp_log_exp_add_one (x : ℝ) : Real.log (Real.exp x + 1) = log1pExp x :=
  fp_log_add_one _

theorem fp_log1p_exp (x : ℝ) : log1p (Real.exp x) = log1pExp x := rfl

/-- Factor out the first exponential. The caller chooses the larger operand first. -/
theorem fp_log_add_exp_shift (a b : ℝ) :
    Real.log (Real.exp a + Real.exp b) = a + log1pExp (b - a) := by
  have he : Real.exp a + Real.exp b = Real.exp a * (1 + Real.exp (b - a)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [he, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rfl

theorem fp_log1pExp_branch (x : ℝ) :
    log1pExp x = if 0 < x then x + log1p (Real.exp (-x)) else log1p (Real.exp x) := by
  split
  · simpa [log1pExp, log1p, add_comm] using fp_log_add_exp_shift x 0
  · rfl

theorem fp_log1pExp_exponent_nonpos (x : ℝ) : (if 0 < x then -x else x) ≤ 0 := by
  split <;> linarith

theorem fp_log_sigmoid (x : ℝ) : Real.log (sigmoid x) = -log1pExp (-x) :=
  Real.log_inv _

theorem fp_log_one_sub_sigmoid (x : ℝ) : Real.log (1 - sigmoid x) = -log1pExp x := by
  have h : 1 - sigmoid x = sigmoid (-x) := by
    simp only [sigmoid, neg_neg, Real.exp_neg]
    field_simp
    ring
  rw [h, fp_log_sigmoid, neg_neg]

theorem fp_log_add_exp_select (a b : ℝ) :
    Real.log (Real.exp a + Real.exp b) =
      if b < a then a + log1pExp (b - a) else b + log1pExp (a - b) := by
  split
  · exact fp_log_add_exp_shift a b
  · rw [add_comm, fp_log_add_exp_shift]

theorem fp_log_add_exp_arg_nonpos (a b : ℝ) :
    (if b < a then b - a else a - b) ≤ 0 := by
  split <;> linarith

theorem fp_log_diff_exp_arg_neg {a b : ℝ} (h : b < a) : b - a < 0 :=
  sub_neg.mpr h

theorem fp_log_diff_exp_stable {a b : ℝ} (h : b < a) :
    Real.log (Real.exp a - Real.exp b) = a + Real.log (-expm1 (b - a)) := by
  have hpos : 0 < -expm1 (b - a) :=
    neg_pos.mpr (sub_neg.mpr (Real.exp_lt_one_iff.mpr (fp_log_diff_exp_arg_neg h)))
  have he : Real.exp a - Real.exp b = Real.exp a * (-expm1 (b - a)) := by
    rw [expm1, neg_sub, mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [he, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]

/-- The distant-argument branch preserves the small tail with log1p. -/
theorem fp_log_diff_exp_log1p {a b : ℝ} (h : b < a) :
    logDiffExp a b = a + log1p (-Real.exp (b - a)) := by
  rw [logDiffExp, fp_log_diff_exp_stable h, expm1, neg_sub, sub_eq_add_neg, log1p]

theorem fp_log_div_one_sub {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Real.log (x / (1 - x)) = logit x := by
  rw [Real.log_div hx.ne' (sub_pos.mpr hx').ne', logit, log1p, ← sub_eq_add_neg]

theorem fp_cloglog_inv (x : ℝ) : 1 - Real.exp (-Real.exp x) = -expm1 (-Real.exp x) := by
  rw [expm1, neg_sub]

/-- LogMix uses log weights before shifting, as in the two-element log-sum-exp kernel. -/
theorem fp_log_mix_stable {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a b : ℝ) :
    let u := Real.log p + a
    let v := log1p (-p) + b
    let m := max u v
    Real.log (p * Real.exp a + (1 - p) * Real.exp b) =
      m + Real.log (Real.exp (u - m) + Real.exp (v - m)) := by
  intro u v m
  have hu : Real.exp u = p * Real.exp a := by rw [Real.exp_add, Real.exp_log hp]
  have hv : Real.exp v = (1 - p) * Real.exp b := by
    change Real.exp (Real.log (1 - p) + b) = _
    rw [Real.exp_add, Real.exp_log (sub_pos.mpr hp')]
  have he : Real.exp u + Real.exp v =
      Real.exp m * (Real.exp (u - m) + Real.exp (v - m)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]
  rw [← hu, ← hv, he, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

theorem fp_log_mix_exponents_nonpos (p a b : ℝ) :
    let u := Real.log p + a
    let v := log1p (-p) + b
    let m := max u v
    u - m ≤ 0 ∧ v - m ≤ 0 :=
  ⟨sub_nonpos.mpr (le_max_left _ _), sub_nonpos.mpr (le_max_right _ _)⟩

/-! ## Centering a Gaussian regression block

The squared Euclidean norm here is a dot product (the default norm on a function
space is the supremum norm). Common log-density constants can be carried in c.
-/

section Regression

variable {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ) (P₀ : Matrix (Fin K) (Fin K) ℝ)
  (σ : ℝ) (y : Fin N → ℝ) (μ : Fin K → ℝ)

/-- The natural parameters of one group, before completing the square. -/
def LogQuadMv.regression (c : ℝ) : LogQuadMv K where
  P := P₀ + (σ ^ 2)⁻¹ • (Xᵀ * X)
  b := P₀ *ᵥ μ + (σ ^ 2)⁻¹ • (Xᵀ *ᵥ y)
  c := c - (1 / 2) * ((y ⬝ᵥ y) / σ ^ 2 + μ ⬝ᵥ P₀ *ᵥ μ)

/-- The same residual at every coefficient, without expanding raw second moments. -/
theorem logQuadMv_centered_identity (a : Fin K → ℝ) :
    let r := y - X *ᵥ μ
    let δ := a - μ;
    -(1 / 2 : ℝ) * (((y - X *ᵥ a) ⬝ᵥ (y - X *ᵥ a)) / σ ^ 2 +
      (a - μ) ⬝ᵥ P₀ *ᵥ (a - μ)) =
    -(1 / 2 : ℝ) * (((r - X *ᵥ δ) ⬝ᵥ (r - X *ᵥ δ)) / σ ^ 2 + δ ⬝ᵥ P₀ *ᵥ δ) := by
  dsimp only
  rw [mulVec_sub X, sub_sub_sub_cancel_right]

/-- Relate the natural parameters used by LogQuadMv to the residual form. -/
theorem logQuadMv_regression_eval (hP₀ : P₀ᵀ = P₀) (c : ℝ) (a : Fin K → ℝ) :
    (LogQuadMv.regression X P₀ σ y μ c).eval a =
      -(1 / 2 : ℝ) * (((y - X *ᵥ a) ⬝ᵥ (y - X *ᵥ a)) / σ ^ 2 +
        (a - μ) ⬝ᵥ P₀ *ᵥ (a - μ)) + c := by
  have hcross : μ ⬝ᵥ P₀ *ᵥ a = (P₀ *ᵥ μ) ⬝ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP₀]
  simp only [LogQuadMv.eval, LogQuadMv.regression, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hcross]
  rw [dotProduct_mulVec a Xᵀ, vecMul_transpose, mulVec_transpose, ← dotProduct_mulVec,
    dotProduct_comm (X *ᵥ a) y, dotProduct_comm a (P₀ *ᵥ μ)]
  ring

/-- Subtracting the projected prior mean also centers the normal equations. -/
theorem logQuadMv_centered_solve (c : ℝ) (m : Fin K → ℝ)
    (hm : (LogQuadMv.regression X P₀ σ y μ c).P *ᵥ m =
      (LogQuadMv.regression X P₀ σ y μ c).b) :
    (LogQuadMv.regression X P₀ σ y μ c).P *ᵥ (m - μ) =
      (σ ^ 2)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ μ)) := by
  rw [mulVec_sub, hm]
  simp only [LogQuadMv.regression, add_mulVec, smul_mulVec, mulVec_sub, mulVec_mulVec, smul_sub]
  abel

/-- For nonsingular precision the centered solve recovers the original mean exactly. -/
theorem logQuadMv_centered_mean (c : ℝ) (m : Fin K → ℝ)
    (hm : (LogQuadMv.regression X P₀ σ y μ c).P *ᵥ m =
      (LogQuadMv.regression X P₀ σ y μ c).b)
    (hinv : IsUnit (LogQuadMv.regression X P₀ σ y μ c).P.det) :
    m = μ + (LogQuadMv.regression X P₀ σ y μ c).P⁻¹ *ᵥ
      ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ μ))) := by
  rw [← logQuadMv_centered_solve X P₀ σ y μ c m hm, mulVec_mulVec,
    nonsing_inv_mul _ hinv, one_mulVec, add_sub_cancel]

/-- At the solution, only the determinant and dimension terms separate the
log-normalizer from the log-density. -/
theorem logQuadMv_marginal_at_mean (q : LogQuadMv K) (L : Matrix (Fin K) (Fin K) ℝ)
    (m : Fin K → ℝ) (hm : q.P *ᵥ m = q.b) :
    q.marginalLogZOf L m = q.eval m + (K : ℝ) / 2 * Real.log (2 * Real.pi) -
      Real.log |L.det| := by
  rw [LogQuadMv.marginalLogZOf, LogQuadMv.eval, hm, dotProduct_comm m q.b]
  ring

/-- Evaluate the marginal from the fitted residual and prior displacement directly.
This form avoids subtracting two large quadratic terms even when the centered
response is itself well predicted by the design. -/
theorem logQuadMv_residual_marginal (hP₀ : P₀ᵀ = P₀) (c : ℝ)
    (L : Matrix (Fin K) (Fin K) ℝ) (m : Fin K → ℝ)
    (hm : (LogQuadMv.regression X P₀ σ y μ c).P *ᵥ m =
      (LogQuadMv.regression X P₀ σ y μ c).b) :
    let r := y - X *ᵥ μ
    let δ := m - μ
    let e := r - X *ᵥ δ
    (LogQuadMv.regression X P₀ σ y μ c).marginalLogZOf L m =
      -(1 / 2 : ℝ) * ((e ⬝ᵥ e) / σ ^ 2 + δ ⬝ᵥ P₀ *ᵥ δ) + c +
        (K : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log |L.det| := by
  dsimp only
  rw [logQuadMv_marginal_at_mean _ L m hm, logQuadMv_regression_eval _ _ _ _ _ hP₀,
    logQuadMv_centered_identity X P₀ σ y μ m]

/-- Both coordinates use the same precision and factor L. At the two solutions
their marginal log-normalizers agree, including the determinant and constant terms. -/
theorem logQuadMv_centered_marginal (hP₀ : P₀ᵀ = P₀) (c : ℝ)
    (L : Matrix (Fin K) (Fin K) ℝ) (m : Fin K → ℝ)
    (hm : (LogQuadMv.regression X P₀ σ y μ c).P *ᵥ m =
      (LogQuadMv.regression X P₀ σ y μ c).b) :
    (LogQuadMv.regression X P₀ σ y μ c).marginalLogZOf L m =
      (LogQuadMv.regression X P₀ σ (y - X *ᵥ μ) 0 c).marginalLogZOf L (m - μ) := by
  have hc : (LogQuadMv.regression X P₀ σ (y - X *ᵥ μ) 0 c).P *ᵥ (m - μ) =
      (LogQuadMv.regression X P₀ σ (y - X *ᵥ μ) 0 c).b := by
    simpa only [LogQuadMv.regression, mulVec_zero, zero_add] using
      logQuadMv_centered_solve X P₀ σ y μ c m hm
  rw [logQuadMv_residual_marginal X P₀ σ y μ hP₀ c L m hm, logQuadMv_marginal_at_mean _ L _ hc,
    logQuadMv_regression_eval _ _ _ _ _ hP₀, sub_zero]

end Regression

section QrAugmentedResidual

variable {K N : ℕ}
variable (Q₁₁ : Matrix (Fin K) (Fin K) ℝ) (Q₁₂ : Matrix (Fin K) (Fin N) ℝ)
  (Q₂₁ : Matrix (Fin N) (Fin K) ℝ) (Q₂₂ : Matrix (Fin N) (Fin N) ℝ)
  (B : Matrix (Fin N) (Fin K) ℝ) (U : Matrix (Fin K) (Fin K) ℝ)
  (r : Fin N → ℝ) (c : Fin K → ℝ) (ρ : Fin N → ℝ)

private lemma fromBlocks_mul_transpose_eq_one_blocks
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = 1) :
    (Q₁₁ * Q₁₁ᵀ + Q₁₂ * Q₁₂ᵀ = 1) ∧
    (Q₁₁ * Q₂₁ᵀ + Q₁₂ * Q₂₂ᵀ = 0) ∧
    (Q₂₁ * Q₁₁ᵀ + Q₂₂ * Q₁₂ᵀ = 0) ∧
    (Q₂₁ * Q₂₁ᵀ + Q₂₂ * Q₂₂ᵀ = 1) := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hQ
  exact Matrix.fromBlocks_inj.mp hQ

private lemma fromBlocks_transpose_mul_eq_one_block22
    (hQt : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ = 1) :
    Q₁₂ᵀ * Q₁₂ + Q₂₂ᵀ * Q₂₂ = 1 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hQt
  exact (Matrix.fromBlocks_inj.mp hQt).2.2.2

/-- In the orthogonal QR factorization `Qᵀ [I; B] = [U; 0]` and `Qᵀ [0; r] = [c; ρ]`,
the unique solution `z` to `U z = c` equals `-Q₁₂ ρ` without back-substitution. -/
theorem qr_augmented_solution_eq
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = 1)
    (hU : Q₁₁ᵀ + Q₂₁ᵀ * B = U)
    (h0B : Q₁₂ᵀ + Q₂₂ᵀ * B = 0)
    (hc : Q₂₁ᵀ *ᵥ r = c)
    (hρ : Q₂₂ᵀ *ᵥ r = ρ)
    (z : Fin K → ℝ) (hz : U *ᵥ z = c) :
    z = -(Q₁₂ *ᵥ ρ) := by
  obtain ⟨h11, h12, _, _⟩ := fromBlocks_mul_transpose_eq_one_blocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ hQ
  have hQ11U : Q₁₁ * U = 1 := by
    calc Q₁₁ * U
        = Q₁₁ * (Q₁₁ᵀ + Q₂₁ᵀ * B) + Q₁₂ * (Q₁₂ᵀ + Q₂₂ᵀ * B) := by
            rw [hU, h0B, Matrix.mul_zero, add_zero]
      _ = (Q₁₁ * Q₁₁ᵀ + Q₁₂ * Q₁₂ᵀ) + (Q₁₁ * Q₂₁ᵀ + Q₁₂ * Q₂₂ᵀ) * B := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
      _ = 1 := by rw [h11, h12, Matrix.zero_mul, add_zero]
  have hsum : Q₁₁ *ᵥ c + Q₁₂ *ᵥ ρ = 0 := by
    calc Q₁₁ *ᵥ c + Q₁₂ *ᵥ ρ
        = (Q₁₁ * Q₂₁ᵀ + Q₁₂ * Q₂₂ᵀ) *ᵥ r := by
            rw [← hc, ← hρ, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h12, Matrix.zero_mulVec]
  have hzc : z = Q₁₁ *ᵥ c := by
    calc z = (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
      _ = (Q₁₁ * U) *ᵥ z := by rw [hQ11U]
      _ = Q₁₁ *ᵥ c := by rw [← Matrix.mulVec_mulVec, hz]
  rw [hzc]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Cancellation-free residual identity: for the augmented QR factorization
`Qᵀ [I; B] = [U; 0]` and `Qᵀ [0; r] = [c; ρ]`, the fitted residual `r - B z`
equals `Q₂₂ ρ` directly, avoiding catastrophic cancellation when `‖B‖ ≫ 1`. -/
theorem qr_augmented_residual_eq
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = 1)
    (hU : Q₁₁ᵀ + Q₂₁ᵀ * B = U)
    (h0B : Q₁₂ᵀ + Q₂₂ᵀ * B = 0)
    (hc : Q₂₁ᵀ *ᵥ r = c)
    (hρ : Q₂₂ᵀ *ᵥ r = ρ)
    (z : Fin K → ℝ) (hz : U *ᵥ z = c) :
    r - B *ᵥ z = Q₂₂ *ᵥ ρ := by
  obtain ⟨_, _, h21, h22⟩ := fromBlocks_mul_transpose_eq_one_blocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ hQ
  have hQ21U : Q₂₁ * U = B := by
    calc Q₂₁ * U
        = Q₂₁ * (Q₁₁ᵀ + Q₂₁ᵀ * B) + Q₂₂ * (Q₁₂ᵀ + Q₂₂ᵀ * B) := by
            rw [hU, h0B, Matrix.mul_zero, add_zero]
      _ = (Q₂₁ * Q₁₁ᵀ + Q₂₂ * Q₁₂ᵀ) + (Q₂₁ * Q₂₁ᵀ + Q₂₂ * Q₂₂ᵀ) * B := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
      _ = B := by rw [h21, h22, zero_add, Matrix.one_mul]
  have hr_decomp : Q₂₁ *ᵥ c + Q₂₂ *ᵥ ρ = r := by
    calc Q₂₁ *ᵥ c + Q₂₂ *ᵥ ρ
        = (Q₂₁ * Q₂₁ᵀ + Q₂₂ * Q₂₂ᵀ) *ᵥ r := by
            rw [← hc, ← hρ, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = r := by rw [h22, Matrix.one_mulVec]
  calc r - B *ᵥ z
      = (Q₂₁ *ᵥ c + Q₂₂ *ᵥ ρ) - (Q₂₁ * U) *ᵥ z := by rw [hr_decomp, hQ21U]
    _ = (Q₂₁ *ᵥ c + Q₂₂ *ᵥ ρ) - Q₂₁ *ᵥ c := by rw [← Matrix.mulVec_mulVec, hz]
    _ = Q₂₂ *ᵥ ρ := by abel

/-- Orthogonal energy identity: the combined squared norm of the fitted residual
`r - B z` and standardized displacement `z` equals `‖ρ‖²`. -/
theorem qr_augmented_residual_norm_sq
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = 1)
    (hQt : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ = 1)
    (hU : Q₁₁ᵀ + Q₂₁ᵀ * B = U)
    (h0B : Q₁₂ᵀ + Q₂₂ᵀ * B = 0)
    (hc : Q₂₁ᵀ *ᵥ r = c)
    (hρ : Q₂₂ᵀ *ᵥ r = ρ)
    (z : Fin K → ℝ) (hz : U *ᵥ z = c) :
    (r - B *ᵥ z) ⬝ᵥ (r - B *ᵥ z) + z ⬝ᵥ z = ρ ⬝ᵥ ρ := by
  have hz_eq := qr_augmented_solution_eq Q₁₁ Q₁₂ Q₂₁ Q₂₂ B U r c ρ hQ hU h0B hc hρ z hz
  have he_eq := qr_augmented_residual_eq Q₁₁ Q₁₂ Q₂₁ Q₂₂ B U r c ρ hQ hU h0B hc hρ z hz
  have h22t := fromBlocks_transpose_mul_eq_one_block22 Q₁₁ Q₁₂ Q₂₁ Q₂₂ hQt
  rw [he_eq, hz_eq, neg_dotProduct, dotProduct_neg, neg_neg]
  have hdot : ∀ {M : ℕ} (A : Matrix (Fin M) (Fin N) ℝ),
      (A *ᵥ ρ) ⬝ᵥ (A *ᵥ ρ) = ρ ⬝ᵥ (Aᵀ * A) *ᵥ ρ := fun A => by
    rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  calc (Q₂₂ *ᵥ ρ) ⬝ᵥ (Q₂₂ *ᵥ ρ) + (Q₁₂ *ᵥ ρ) ⬝ᵥ (Q₁₂ *ᵥ ρ)
      = ρ ⬝ᵥ ((Q₂₂ᵀ * Q₂₂) *ᵥ ρ) + ρ ⬝ᵥ ((Q₁₂ᵀ * Q₁₂) *ᵥ ρ) := by
          rw [hdot Q₂₂, hdot Q₁₂]
    _ = ρ ⬝ᵥ ((Q₁₂ᵀ * Q₁₂ + Q₂₂ᵀ * Q₂₂) *ᵥ ρ) := by
          rw [Matrix.add_mulVec, dotProduct_add, add_comm]
    _ = ρ ⬝ᵥ ρ := by rw [h22t, Matrix.one_mulVec]

/-- Normal-equation equivalence: `Uᵀ U = Bᵀ B + I` and `z` solves `(Bᵀ B + I) z = Bᵀ r`. -/
theorem qr_augmented_normal_eq
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = 1)
    (hU : Q₁₁ᵀ + Q₂₁ᵀ * B = U)
    (h0B : Q₁₂ᵀ + Q₂₂ᵀ * B = 0)
    (hc : Q₂₁ᵀ *ᵥ r = c)
    (hρ : Q₂₂ᵀ *ᵥ r = ρ)
    (z : Fin K → ℝ) (hz : U *ᵥ z = c) :
    Uᵀ * U = Bᵀ * B + 1 ∧ (Bᵀ * B + 1) *ᵥ z = Bᵀ *ᵥ r := by
  obtain ⟨h11, h12, h21, h22⟩ := fromBlocks_mul_transpose_eq_one_blocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ hQ
  have hUtU : Uᵀ * U = Bᵀ * B + 1 := by
    calc Uᵀ * U
        = (Q₁₁ᵀ + Q₂₁ᵀ * B)ᵀ * (Q₁₁ᵀ + Q₂₁ᵀ * B) +
            (Q₁₂ᵀ + Q₂₂ᵀ * B)ᵀ * (Q₁₂ᵀ + Q₂₂ᵀ * B) := by
            rw [hU, h0B, Matrix.mul_zero, add_zero]
      _ = (Q₁₁ + Bᵀ * Q₂₁) * (Q₁₁ᵀ + Q₂₁ᵀ * B) +
            (Q₁₂ + Bᵀ * Q₂₂) * (Q₁₂ᵀ + Q₂₂ᵀ * B) := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Q₁₁ * Q₁₁ᵀ + Q₁₂ * Q₁₂ᵀ) +
            (Q₁₁ * Q₂₁ᵀ + Q₁₂ * Q₂₂ᵀ) * B +
            Bᵀ * (Q₂₁ * Q₁₁ᵀ + Q₂₂ * Q₁₂ᵀ) +
            Bᵀ * ((Q₂₁ * Q₂₁ᵀ + Q₂₂ * Q₂₂ᵀ) * B) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
      _ = Bᵀ * B + 1 := by
            rw [h11, h12, h21, h22, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
              add_zero, add_zero, add_comm]
  have hUtc : Uᵀ *ᵥ c = Bᵀ *ᵥ r := by
    calc Uᵀ *ᵥ c
        = (Q₁₁ᵀ + Q₂₁ᵀ * B)ᵀ *ᵥ c + (Q₁₂ᵀ + Q₂₂ᵀ * B)ᵀ *ᵥ ρ := by
            rw [hU, h0B, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]
      _ = (Q₁₁ + Bᵀ * Q₂₁) *ᵥ (Q₂₁ᵀ *ᵥ r) + (Q₁₂ + Bᵀ * Q₂₂) *ᵥ (Q₂₂ᵀ *ᵥ r) := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
              ← hc, ← hρ]
      _ = (Q₁₁ * Q₂₁ᵀ + Q₁₂ * Q₂₂ᵀ) *ᵥ r +
            Bᵀ *ᵥ ((Q₂₁ * Q₂₁ᵀ + Q₂₂ * Q₂₂ᵀ) *ᵥ r) := by
            simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
              Matrix.add_mul, Matrix.mul_assoc]
            abel
      _ = Bᵀ *ᵥ r := by rw [h12, h22, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
  refine ⟨hUtU, ?_⟩
  rw [← hUtU, ← Matrix.mulVec_mulVec, hz, hUtc]

end QrAugmentedResidual

end NumenomicsPPL
