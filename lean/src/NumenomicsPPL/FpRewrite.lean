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

end NumenomicsPPL
