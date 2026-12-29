import Cascade.Transforms.CollapsedCoreEvidence
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.LogAddExp
import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.CorrectlyRounded.Proof
import FloatLib.Numerics.SpecialFunctions.LogAddExp
import FloatLib.Numerics.MixedError.Basic

/-!
# Scoped FloatLib Binary64 `log_add_exp`, `log_sum_exp`, and Rounded `log Z` Enclosures

Track 9 pilot (`Numenomics/pudding#157`) integrating pinned `FloatLib`
(`lean-dojo/FloatLib@fdbbf09`, v4.6.0, IEEE-754 binary64) with
`Cascade.Transforms.CollapsedCoreEvidence` while strictly remaining inside the three standard
Lean kernel rules (`propext`, `Classical.choice`, `Quot.sound`). `NativeFPU.Unchecked` is
strictly excluded (0 modules in import closure); 17 `Formats.Posit.*` modules are imported
transitively through `Algebraic/Rounding/Proof.lean` and `Runtime.lean`, but zero Posit
constants appear in the exported proof closure of the 24 theorems.

## Main Components

1. **Binary64 format constants and direct `FloatLib.Model.logAddExp` bounds:**
   * `unitRoundoffAt_binary64`, `underflowErrorAt_binary64`, `two_mul_underflowErrorAt_binary64`,
     and `posMaxFinite_binary64_ge` pin binary64 unit roundoff `u64 = 2⁻⁵³`, half-subnormal
     spacing `η64 = 2⁻¹⁰⁷⁵`, and finite range `≥ 2¹⁰²³`.
   * `logAddExp_b64_mixedError`, `logAddExp_b64_abs_error`, and `logAddExp_b64_finite_of_bound`
     bridge `FloatLib`'s IEEE binary64 `Model.logAddExp` to `Real.log (Real.exp a + Real.exp b)`.

2. **Decomposed binary64 `max(a, b) + log1p(exp(-|a - b|))` with explicit libm contracts:**
   * `ExpNonposContract` and `Log1pNonnegContract` state explicit relative/absolute accuracy
     hypotheses `(ε_exp, η_exp)` and `(ε_log1p, η_log1p)` for the transcendental primitives.
     **Trust boundary:** for external Rust/C `libm` (`f64::exp`, `f64::ln_1p`), these contracts
     are explicit *hypotheses* (host `libm` is NOT proved correctly rounded inside Lean).
     For `FloatLib`'s software kernels `CorrectlyRounded.exp` and `CorrectlyRounded.logp1`,
     `correctlyRounded_exp_contract` and `correctlyRounded_logp1_contract` *prove* the contracts
     at `u64 = 2⁻⁵³`, `η64 = 2⁻¹⁰⁷⁵`.
   * `logAddExpDecomposed_mixedError` and `logAddExpDecomposed_finite_and_error` prove symmetric
     (`a ≤ b` and `b < a`) overflow-free error bounds for `logAddExpDecomposed`, instantiated for
     `FloatLib`'s `CorrectlyRounded` kernels (`+ 3 * 2⁻⁵³`) and for 1-ULP host `libm`
     (`+ 5 * 2⁻⁵³`).

3. **Finite `Fin (n + 1)` binary64 `log_sum_exp` fold bounds:**
   * `logSumExpFold` folds a nonempty `Fin (n + 1)` array of binary64 log-terms from left to
     right (`Fin.sum_univ_castSucc` order).
   * `logSumExpFold_abs_error` and `logSumExpFold_mixedError_bound` prove cumulative error bounds
     using the `ℓ_∞` 1-Lipschitz property of `logAddExp`, with inductive finiteness + error
     discharges for both `Model.logAddExp` (`logSumExpFold_modelLogAddExp_bound`) and
     `logAddExpDecomposed` (`logSumExpFold_decomposed_bound`).

4. **Rounded `log Z` enclosure bridging `Cascade.Transforms.CollapsedCoreEvidence`:**
   * `rounded_logZ_enclosure_sound` and `collapsedCore_rounded_logZ_enclosure_sound` prove that
     for binary64-accumulated `logZ_lb_hat`, `logZ_ub_hat` (accumulated via the left-fold over
     `Model.logAddExp`), the exact real-valued widened endpoints
     `[toReal logZ_lb_hat - Δ_lb, toReal logZ_ub_hat + Δ_ub]` rigorously enclose the exact
     marginal log-evidence `Real.log (centeredFullEvidence ...)`
     (`= Real.log (nonCenteredFullEvidence ...)`), supporting `L_k = 0` on the terminal bin.
     Here `logZ_lb_hat` and `logZ_ub_hat` are binary64 (`B64`), while `Δ_lb`, `Δ_ub`, and the
     widened endpoints `toReal logZ_hat ∓ Δ` are exact reals (`ℝ`) — computing the final widened
     endpoints in `f64` still requires directed rounding — and `δ_lb`, `δ_ub`, `δ_C` are assumed
     evaluation error bounds on the input log-bin terms and log-constant.

5. **Concrete Non-Vacuity Witnesses:**
   * `witness_b64_logAddExp` instantiates `logAddExp_b64_finite_of_bound`,
     `logAddExpDecomposed_correctlyRounded_bound`, and `logAddExpDecomposed_oneUlp_libm_bound`
     on concrete binary64 operands `(1, -1)` and `(-1, 1)`.
   * `witness_two_school_rounded_logZ_enclosure` instantiates
     `collapsedCore_rounded_logZ_enclosure_sound` on the concrete heteroscedastic 2-school model
     from `CollapsedCoreEvidence.witness_two_school_enclosure` with binary64-rounded log-bin
     terms and binary64-accumulated `log_sum_exp` + `evidenceLogConst`.
-/

noncomputable section

namespace Cascade.Certificates.FloatLibLogAddExp

open Real Set MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Cascade.Transforms.CollapsedCore
open Cascade.Transforms.CollapsedCoreEvidence
open scoped BigOperators

/-! ## Part 1: IEEE Binary64 Format Constants & Direct `FloatLib.Model.logAddExp` -/

/-- IEEE-754 binary64 model carrier from `FloatLib`. -/
abbrev B64 : Type := Model FloatFormat.binary64

/-- Binary64 unit roundoff `u = 2⁻⁵³`. -/
def u64 : ℝ := (2 : ℝ) ^ (-53 : ℤ)

/-- Binary64 half-subnormal spacing `η = 2⁻¹⁰⁷⁵`. -/
def η64 : ℝ := (2 : ℝ) ^ (-1075 : ℤ)

/-- `FloatLib`'s unit roundoff at `FloatFormat.binary64` is exactly `2⁻⁵³`. -/
theorem unitRoundoffAt_binary64 :
    Model.unitRoundoffAt FloatFormat.binary64 = u64 := by
  rw [Model.unitRoundoffAt_eq]
  norm_num [FloatFormat.binary64, u64]

/-- `FloatLib`'s underflow error allowance at `FloatFormat.binary64` is exactly `2⁻¹⁰⁷⁵`. -/
theorem underflowErrorAt_binary64 :
    Model.underflowErrorAt FloatFormat.binary64 = η64 := by
  rw [Model.underflowErrorAt_eq]
  norm_num [FloatFormat.binary64, FloatFormat.minSubnormalExponent,
    FloatFormat.minNormalExponent, η64]

private lemma u64_pos : 0 < u64 :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) (-53)

private lemma η64_nonneg : 0 ≤ η64 :=
  zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1075)

private lemma two_mul_η64_eq : 2 * η64 = (2 : ℝ) ^ (-1074 : ℤ) := by
  unfold η64
  calc
    (2 : ℝ) * (2 : ℝ) ^ (-1075 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) := by rw [zpow_one]
    _ = (2 : ℝ) ^ ((1 : ℤ) + (-1075 : ℤ)) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) 1 (-1075)).symm
    _ = (2 : ℝ) ^ (-1074 : ℤ) := by norm_num

private lemma u64_le_milli : u64 ≤ 1 / 1000 := by
  unfold u64
  calc
    (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by decide)
    _ ≤ 1 / 1000 := by norm_num

private lemma η64_le_milli_mul_u64 : η64 ≤ (1 / 1000 : ℝ) * u64 := by
  have hsplit : η64 = (2 : ℝ) ^ (-1022 : ℤ) * u64 := by
    unfold η64 u64
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hle : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 1000 := by
    calc
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by decide)
      _ ≤ 1 / 1000 := by norm_num
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hle u64_pos.le

private lemma two_mul_η64_le_milli : 2 * η64 ≤ 1 / 1000 := by
  rw [two_mul_η64_eq]
  calc
    (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by decide)
    _ ≤ 1 / 1000 := by norm_num

/-- Twice the binary64 underflow allowance is the least positive subnormal `2⁻¹⁰⁷⁴`. -/
theorem two_mul_underflowErrorAt_binary64 :
    2 * Model.underflowErrorAt FloatFormat.binary64 = (2 : ℝ) ^ (-1074 : ℤ) := by
  rw [underflowErrorAt_binary64, two_mul_η64_eq]

/-- The largest finite binary64 value is at least `2¹⁰²³`. -/
theorem posMaxFinite_binary64_ge :
    (2 : ℝ) ^ (1023 : ℤ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  rw [Model.toReal_posMaxFinite_ieee FloatFormat.binary64 FloatFormat.isIEEE_binary64]
  change (2 : ℝ) ^ (1023 : ℤ) ≤
    ((Model.pow2 (FloatFormat.binary64.fracWidth + 1) - 1 : Nat) : ℝ) *
      FloatLib.Floats.Formats.Flocq.bpow FloatLib.Numerics.binaryRadix
        (Int.ofNat (FloatFormat.ieeeMaxNormalExponent FloatFormat.binary64) -
          Int.ofNat FloatFormat.binary64.fracWidth)
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  have h1 : Model.pow2 (FloatFormat.binary64.fracWidth + 1) - 1 = 2 ^ 53 - 1 := by decide
  have h2 :
      Int.ofNat (FloatFormat.ieeeMaxNormalExponent FloatFormat.binary64) -
        Int.ofNat FloatFormat.binary64.fracWidth = 971 := by decide
  rw [h1, h2]
  have hpow : (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]
    norm_num
  rw [hpow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_num

/-- `FloatLib`'s `Model.logAddExp` in binary64 satisfies the mixed relative/absolute error bound
with `u = 2⁻⁵³` and `2 η = 2⁻¹⁰⁷⁴` against `Real.log (Real.exp a + Real.exp b)`. -/
theorem logAddExp_b64_mixedError (a b : B64)
    (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hout : Model.isFinite (Model.logAddExp a b) = true) :
    MixedError (Model.toReal (Model.logAddExp a b))
      (Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)))
      u64 (2 * η64) := by
  have h := Model.logAddExp_rounding a b FloatFormat.isIEEE_binary64 ha hb hout
  rwa [unitRoundoffAt_binary64, underflowErrorAt_binary64] at h

/-- Concrete binary64 absolute error bound for `FloatLib.Model.logAddExp` at `u = 2⁻⁵³`:
`|toReal (logAddExp a b) - log (exp a + exp b)| ≤ 2⁻⁵³ |log (exp a + exp b)| + 2⁻¹⁰⁷⁴`. -/
theorem logAddExp_b64_abs_error (a b : B64)
    (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hout : Model.isFinite (Model.logAddExp a b) = true) :
    |Model.toReal (Model.logAddExp a b) -
        Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
      (2 : ℝ) ^ (-53 : ℤ) *
        |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| +
      (2 : ℝ) ^ (-1074 : ℤ) := by
  have h := (logAddExp_b64_mixedError a b ha hb hout).bound
  rwa [two_mul_η64_eq, u64] at h

/-- Overflow-free binary64 domain discharge for `FloatLib.Model.logAddExp`: when
`|log (exp a + exp b)| + 1 ≤ posMaxFinite binary64`, `Model.logAddExp a b` is guaranteed finite
and satisfies the `2⁻⁵³` mixed error bound. -/
theorem logAddExp_b64_finite_of_bound (a b : B64)
    (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hrange : |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 1 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    Model.isFinite (Model.logAddExp a b) = true ∧
    |Model.toReal (Model.logAddExp a b) -
        Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
      (2 : ℝ) ^ (-53 : ℤ) *
        |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| +
      (2 : ℝ) ^ (-1074 : ℤ) := by
  have hfin : Model.isFinite (Model.logAddExp a b) = true := by
    refine Model.isFinite_logAddExp_of_mixedError a b FloatFormat.isIEEE_binary64 ha hb
      (MixedError.refl (FloatLib.Numerics.logAddExp (Model.toReal a) (Model.toReal b))) ?_
    simpa [FloatLib.Numerics.logAddExp] using hrange
  exact ⟨hfin, logAddExp_b64_abs_error a b ha hb hfin⟩

/-! ## Part 2: Decomposed `max(a, b) + log1p(exp(-|a - b|))` with Explicit Libm Contracts -/

/-- Explicit accuracy contract for a binary64 exponential routine `expFn` on nonpositive finite
inputs `x ≤ 0`.

**Trust note:** For external Rust/C `libm` (`f64::exp`), this predicate is an explicit assumption
(not proved for host `libm`). For `FloatLib`'s `CorrectlyRounded.exp`, it is proved in
`correctlyRounded_exp_contract` with `ε_exp = 2⁻⁵³` and `η_exp = 2⁻¹⁰⁷⁵`. -/
def ExpNonposContract (expFn : B64 → B64) (ε_exp η_exp : ℝ) : Prop :=
  0 ≤ ε_exp ∧ 0 ≤ η_exp ∧
  ∀ x : B64, Model.isFinite x = true → Model.toReal x ≤ 0 →
    Model.isFinite (expFn x) = true ∧
    0 ≤ Model.toReal (expFn x) ∧
    |Model.toReal (expFn x) - Real.exp (Model.toReal x)| ≤
      ε_exp * Real.exp (Model.toReal x) + η_exp

/-- Explicit accuracy contract for a binary64 `log1p` routine `log1pFn` on finite inputs in
`[0, 2]`.

**Trust note:** For external Rust/C `libm` (`f64::ln_1p`), this predicate is an explicit
assumption (not proved for host `libm`). For `FloatLib`'s `CorrectlyRounded.logp1`, it is proved
in `correctlyRounded_logp1_contract` with `ε_log1p = 2⁻⁵³` and `η_log1p = 2⁻¹⁰⁷⁵`. -/
def Log1pNonnegContract (log1pFn : B64 → B64) (ε_log1p η_log1p : ℝ) : Prop :=
  0 ≤ ε_log1p ∧ 0 ≤ η_log1p ∧
  ∀ y : B64, Model.isFinite y = true → 0 ≤ Model.toReal y → Model.toReal y ≤ 2 →
    Model.isFinite (log1pFn y) = true ∧
    |Model.toReal (log1pFn y) - Real.log (1 + Model.toReal y)| ≤
      ε_log1p * |Real.log (1 + Model.toReal y)| + η_log1p

/-- Decomposed IEEE binary64 `log_add_exp`:
`max(a, b) + log1pFn(expFn(min(a, b) - max(a, b)))`, using exact binary64 comparison on finite
operands (`toReal a ≤ toReal b`), IEEE binary64 subtraction `Model.sub`, parameterized `expFn`
and `log1pFn`, and IEEE binary64 addition `Model.add`.

**Finiteness scope:** `Model.toReal` maps `±∞` (and NaN) to `0`, so calls or folds seeded with
`-∞` are out of scope and excluded by the explicit `Model.isFinite` hypotheses on every theorem
below. -/
def logAddExpDecomposed (expFn log1pFn : B64 → B64) (a b : B64) : B64 :=
  if Model.toReal a ≤ Model.toReal b then
    Model.add b (log1pFn (expFn (Model.sub a b)))
  else
    Model.add a (log1pFn (expFn (Model.sub b a)))

/-- Explicit correction-term error bound for `log1pFn(expFn(min(a, b) - max(a, b)))` relative to
`Real.log (1 + Real.exp (-|a - b|))`, independent of the operand magnitudes `a, b`. -/
def logAddExpCorrErr (ε_exp η_exp ε_log1p η_log1p : ℝ) : ℝ :=
  (1 + ε_log1p) * (u64 + ε_exp + η_exp) + ε_log1p * Real.log 2 + η_log1p

private lemma z_mul_exp_neg_le_half (z : ℝ) : z * Real.exp (-z) ≤ 1 / 2 := by
  have h1 : z ≤ Real.exp (z - 1) := by
    have := Real.add_one_le_exp (z - 1)
    linarith
  have h2 : z * Real.exp (-z) ≤ Real.exp (-1) := by
    calc
      z * Real.exp (-z) ≤ Real.exp (z - 1) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he
  exact h2.trans hinv

private lemma abs_exp_neg_mul_one_add_sub_le {d δ u : ℝ}
    (hd : 0 ≤ d) (hu : u ≤ 1 / 2) (hδ : |δ| ≤ u) :
    |Real.exp (-d * (1 + δ)) - Real.exp (-d)| ≤ u := by
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · have hle : Real.exp (-d * (1 + δ)) ≤ Real.exp (-d) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hfactor : Real.exp (-d) - Real.exp (-d * (1 + δ)) =
        Real.exp (-d) * (1 - Real.exp (-(d * δ))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 1
      ring_nf
    have h1 : 1 - Real.exp (-(d * δ)) ≤ d * δ := by
      linarith [Real.add_one_le_exp (-(d * δ))]
    have h2 : Real.exp (-d) * (1 - Real.exp (-(d * δ))) ≤ (d * Real.exp (-d)) * δ := by
      calc
        Real.exp (-d) * (1 - Real.exp (-(d * δ)))
            ≤ Real.exp (-d) * (d * δ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (d * Real.exp (-d)) * δ := by ring
    have h3 : d * Real.exp (-d) ≤ 1 / 2 := z_mul_exp_neg_le_half d
    have hδu : δ ≤ u := (le_abs_self δ).trans hδ
    rw [hfactor]
    nlinarith [Real.exp_pos (-d)]
  · set s := -δ
    have hs0 : 0 < s := neg_pos.mpr hδ0
    have hsu : s ≤ u := by
      have : |δ| = s := abs_of_neg hδ0
      linarith
    have h1ms : 1 / 2 ≤ 1 - s := by linarith
    have hge : Real.exp (-d) ≤ Real.exp (-d * (1 + δ)) := by
      apply Real.exp_le_exp.mpr
      have hδs : 1 + δ = 1 - s := by simp [s]
      rw [hδs]
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hfactor : Real.exp (-d * (1 + δ)) - Real.exp (-d) =
        Real.exp (-((1 - s) * d)) * (1 - Real.exp (-(d * s))) := by
      have hδs : -d * (1 + δ) = -((1 - s) * d) := by simp [s]; ring
      rw [hδs, mul_sub, mul_one, ← Real.exp_add]
      congr 1
      ring_nf
    have h1 : 1 - Real.exp (-(d * s)) ≤ d * s := by
      linarith [Real.add_one_le_exp (-(d * s))]
    have h2 : Real.exp (-((1 - s) * d)) * (1 - Real.exp (-(d * s))) ≤
        ((1 - s) * d * Real.exp (-((1 - s) * d))) * (s / (1 - s)) := by
      have hpos1ms : 0 < 1 - s := by linarith
      calc
        Real.exp (-((1 - s) * d)) * (1 - Real.exp (-(d * s)))
            ≤ Real.exp (-((1 - s) * d)) * (d * s) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = ((1 - s) * d * Real.exp (-((1 - s) * d))) * (s / (1 - s)) := by
          field_simp [hpos1ms.ne']
    have h3 : (1 - s) * d * Real.exp (-((1 - s) * d)) ≤ 1 / 2 :=
      z_mul_exp_neg_le_half ((1 - s) * d)
    have h4 : s / (1 - s) ≤ 2 * u := by
      have hpos1ms : 0 < 1 - s := by linarith
      rw [div_le_iff₀ hpos1ms]
      nlinarith
    rw [hfactor]
    nlinarith [div_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 1 - s)]

private lemma abs_log_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  have hstep : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → Real.log (1 + q) - Real.log (1 + p) ≤ q - p := by
    intro p q hp hpq
    have hp1 : 0 < 1 + p := by linarith
    have hq1 : 0 < 1 + q := by linarith
    rw [← Real.log_div hq1.ne' hp1.ne']
    calc
      Real.log ((1 + q) / (1 + p)) ≤ (1 + q) / (1 + p) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq1 hp1)
      _ = (q - p) / (1 + p) := by field_simp [hp1.ne']; ring
      _ ≤ q - p := div_le_self (sub_nonneg.mpr hpq) (by linarith)
  rcases le_total x y with hxy | hyx
  · have hle : Real.log (1 + x) ≤ Real.log (1 + y) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact hstep hx hxy
  · have hle : Real.log (1 + y) ≤ Real.log (1 + x) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep hy hyx

private lemma logAddExpDecomposed_ordered_step {expFn log1pFn : B64 → B64}
    {ε_exp η_exp ε_log1p η_log1p : ℝ}
    (hexp : ExpNonposContract expFn ε_exp η_exp)
    (hlog1p : Log1pNonnegContract log1pFn ε_log1p η_log1p)
    (hsmall : ε_exp + η_exp ≤ 1)
    {lo hi : B64} (hlo_le : Model.toReal lo ≤ Model.toReal hi)
    (hsub_fin : Model.isFinite (Model.sub lo hi) = true) :
    let d : ℝ := Model.toReal hi - Model.toReal lo
    let lhat : B64 := log1pFn (expFn (Model.sub lo hi))
    Model.isFinite lhat = true ∧
    |Model.toReal lhat - Real.log (1 + Real.exp (-d))| ≤
      logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
  intro d lhat
  rcases hexp with ⟨hεe, hηe, hexp_spec⟩
  rcases hlog1p with ⟨hεl, hηl, hlog1p_spec⟩
  have hu_le_half : u64 ≤ 1 / 2 := u64_le_milli.trans (by norm_num)
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hlo_le
  obtain ⟨δ_sub, hsub_eq, hδ_sub⟩ :=
    Model.toReal_sub_eq_mul_one_add lo hi FloatFormat.isIEEE_binary64 hsub_fin
  rw [unitRoundoffAt_binary64] at hδ_sub
  have hdiff_eq : Model.toReal (Model.sub lo hi) = -d * (1 + δ_sub) := by
    rw [hsub_eq]; dsimp only [d]; ring
  have hδ_lo : -u64 ≤ δ_sub := (abs_le.mp hδ_sub).1
  have h1pδ_nn : 0 ≤ 1 + δ_sub := by linarith
  have hdiff_nonpos : Model.toReal (Model.sub lo hi) ≤ 0 := by
    rw [hdiff_eq]
    nlinarith
  obtain ⟨he_fin, he_nn, he_err⟩ := hexp_spec (Model.sub lo hi) hsub_fin hdiff_nonpos
  have hexp_le_one : Real.exp (Model.toReal (Model.sub lo hi)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hdiff_nonpos
  have he_local : |Model.toReal (expFn (Model.sub lo hi)) -
      Real.exp (Model.toReal (Model.sub lo hi))| ≤ ε_exp + η_exp := by
    calc
      |Model.toReal (expFn (Model.sub lo hi)) - Real.exp (Model.toReal (Model.sub lo hi))|
          ≤ ε_exp * Real.exp (Model.toReal (Model.sub lo hi)) + η_exp := he_err
      _ ≤ ε_exp * 1 + η_exp := by gcongr
      _ = ε_exp + η_exp := by ring
  have he_le_two : Model.toReal (expFn (Model.sub lo hi)) ≤ 2 := by
    have hupper := (abs_le.mp he_local).2
    linarith
  have hexp_sub_err : |Real.exp (Model.toReal (Model.sub lo hi)) - Real.exp (-d)| ≤ u64 := by
    rw [hdiff_eq]
    exact abs_exp_neg_mul_one_add_sub_le hd_nn hu_le_half hδ_sub
  have he_tot : |Model.toReal (expFn (Model.sub lo hi)) - Real.exp (-d)| ≤
      u64 + ε_exp + η_exp := by
    have htri := abs_sub_le (Model.toReal (expFn (Model.sub lo hi)))
      (Real.exp (Model.toReal (Model.sub lo hi))) (Real.exp (-d))
    linarith
  obtain ⟨hl_fin, hl_err⟩ := hlog1p_spec (expFn (Model.sub lo hi)) he_fin he_nn he_le_two
  have hlog_lip :
      |Real.log (1 + Model.toReal (expFn (Model.sub lo hi))) - Real.log (1 + Real.exp (-d))| ≤
        u64 + ε_exp + η_exp :=
    (abs_log_one_add_sub_le he_nn (Real.exp_pos _).le).trans he_tot
  have hlog_exact_le : Real.log (1 + Real.exp (-d)) ≤ Real.log 2 := by
    apply Real.log_le_log (by positivity)
    have : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_nn)
    linarith
  have hlog_hat_nn : 0 ≤ Real.log (1 + Model.toReal (expFn (Model.sub lo hi))) :=
    Real.log_nonneg (by linarith)
  have hlog_hat_abs : |Real.log (1 + Model.toReal (expFn (Model.sub lo hi)))| ≤
      Real.log 2 + (u64 + ε_exp + η_exp) := by
    rw [abs_of_nonneg hlog_hat_nn]
    have hup := (abs_le.mp hlog_lip).2
    linarith
  refine ⟨hl_fin, ?_⟩
  have htri : |Model.toReal lhat - Real.log (1 + Real.exp (-d))| ≤
      |Model.toReal lhat - Real.log (1 + Model.toReal (expFn (Model.sub lo hi)))| +
      |Real.log (1 + Model.toReal (expFn (Model.sub lo hi))) - Real.log (1 + Real.exp (-d))| :=
    abs_sub_le _ _ _
  have hscale : ε_log1p * |Real.log (1 + Model.toReal (expFn (Model.sub lo hi)))| ≤
      ε_log1p * (Real.log 2 + (u64 + ε_exp + η_exp)) :=
    mul_le_mul_of_nonneg_left hlog_hat_abs hεl
  unfold logAddExpCorrErr
  linarith

/-- Symmetric binary64 error bound for decomposed `max(a, b) + log1p(exp(-|a - b|))` under
explicit libm accuracy contracts `(ε_exp, η_exp)` and `(ε_log1p, η_log1p)`. Handles both
`a ≤ b` and `b < a` branches cleanly. -/
theorem logAddExpDecomposed_mixedError {expFn log1pFn : B64 → B64}
    {ε_exp η_exp ε_log1p η_log1p : ℝ}
    (hexp : ExpNonposContract expFn ε_exp η_exp)
    (hlog1p : Log1pNonnegContract log1pFn ε_log1p η_log1p)
    (hsmall : ε_exp + η_exp ≤ 1)
    (a b : B64)
    (hsub_fin :
      if Model.toReal a ≤ Model.toReal b then Model.isFinite (Model.sub a b) = true
      else Model.isFinite (Model.sub b a) = true)
    (hout : Model.isFinite (logAddExpDecomposed expFn log1pFn a b) = true) :
    MixedError (Model.toReal (logAddExpDecomposed expFn log1pFn a b))
      (Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)))
      u64 ((1 + u64) * logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p) := by
  have hu_nn : 0 ≤ u64 := u64_pos.le
  have hcorr_nn : 0 ≤ logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
    rcases hexp with ⟨hεe, hηe, _⟩
    rcases hlog1p with ⟨hεl, hηl, _⟩
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold logAddExpCorrErr
    positivity
  have hexact_eq :
      Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)) =
        max (Model.toReal a) (Model.toReal b) +
          Real.log (1 + Real.exp (-|Model.toReal a - Model.toReal b|)) :=
    FloatLib.Numerics.logAddExp_eq_max_add (Model.toReal a) (Model.toReal b)
  refine ⟨hu_nn, by positivity, ?_⟩
  by_cases hab : Model.toReal a ≤ Model.toReal b
  · simp only [logAddExpDecomposed, ite_eq_left hab] at hout ⊢
    simp only [ite_eq_left hab] at hsub_fin
    obtain ⟨_, hl_err⟩ :=
      logAddExpDecomposed_ordered_step hexp hlog1p hsmall hab hsub_fin
    have hadd_err := Model.abs_toReal_add_sub_le_unitRoundoffAt
      b (log1pFn (expFn (Model.sub a b))) FloatFormat.isIEEE_binary64 hout
    rw [unitRoundoffAt_binary64] at hadd_err
    have hmax_eq : max (Model.toReal a) (Model.toReal b) = Model.toReal b := max_eq_right hab
    have habs_eq : |Model.toReal a - Model.toReal b| = Model.toReal b - Model.toReal a := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    set exact := Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))
    have hexact' :
        exact = Model.toReal b + Real.log (1 + Real.exp (-(Model.toReal b - Model.toReal a))) := by
      rw [hexact_eq, hmax_eq, habs_eq]
    have hmid_err :
        |(Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b)))) - exact| ≤
          logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
      rw [hexact']
      simpa [add_sub_add_left_eq_sub] using hl_err
    have hmid_abs :
        |Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b)))| ≤
          |exact| + logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
      have h1 := abs_sub_abs_le_abs_sub
        (Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b)))) exact
      linarith
    have htri := abs_sub_le
      (Model.toReal (Model.add b (log1pFn (expFn (Model.sub a b)))))
      (Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b)))) exact
    nlinarith
  · have hba : Model.toReal b ≤ Model.toReal a := (not_le.mp hab).le
    simp only [logAddExpDecomposed, ite_eq_right hab] at hout ⊢
    simp only [ite_eq_right hab] at hsub_fin
    obtain ⟨_, hl_err⟩ :=
      logAddExpDecomposed_ordered_step hexp hlog1p hsmall hba hsub_fin
    have hadd_err := Model.abs_toReal_add_sub_le_unitRoundoffAt
      a (log1pFn (expFn (Model.sub b a))) FloatFormat.isIEEE_binary64 hout
    rw [unitRoundoffAt_binary64] at hadd_err
    have hmax_eq : max (Model.toReal a) (Model.toReal b) = Model.toReal a := max_eq_left hba
    have habs_eq : |Model.toReal a - Model.toReal b| = Model.toReal a - Model.toReal b :=
      abs_of_nonneg (sub_nonneg.mpr hba)
    set exact := Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))
    have hexact' :
        exact = Model.toReal a + Real.log (1 + Real.exp (-(Model.toReal a - Model.toReal b))) := by
      rw [hexact_eq, hmax_eq, habs_eq]
    have hmid_err :
        |(Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a)))) - exact| ≤
          logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
      rw [hexact']
      simpa [add_sub_add_left_eq_sub] using hl_err
    have hmid_abs :
        |Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a)))| ≤
          |exact| + logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
      have h1 := abs_sub_abs_le_abs_sub
        (Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a)))) exact
      linarith
    have htri := abs_sub_le
      (Model.toReal (Model.add a (log1pFn (expFn (Model.sub b a)))))
      (Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a)))) exact
    nlinarith

/-- Overflow-free finiteness discharge + mixed error bound for `logAddExpDecomposed`:
assuming finite `a, b` with `|a - b| ≤ posMaxFinite` and
`|log (exp a + exp b)| + logAddExpCorrErr ≤ posMaxFinite`, both the intermediate subtraction
and the final binary64 addition are finite and satisfy the mixed error bound. -/
theorem logAddExpDecomposed_finite_and_error {expFn log1pFn : B64 → B64}
    {ε_exp η_exp ε_log1p η_log1p : ℝ}
    (hexp : ExpNonposContract expFn ε_exp η_exp)
    (hlog1p : Log1pNonnegContract log1pFn ε_log1p η_log1p)
    (hsmall : ε_exp + η_exp ≤ 1)
    (a b : B64) (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hdiff_range : |Model.toReal a - Model.toReal b| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hsum_range :
      |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| +
        logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    Model.isFinite (logAddExpDecomposed expFn log1pFn a b) = true ∧
    MixedError (Model.toReal (logAddExpDecomposed expFn log1pFn a b))
      (Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)))
      u64 ((1 + u64) * logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p) := by
  have hexact_eq :
      Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)) =
        max (Model.toReal a) (Model.toReal b) +
          Real.log (1 + Real.exp (-|Model.toReal a - Model.toReal b|)) :=
    FloatLib.Numerics.logAddExp_eq_max_add (Model.toReal a) (Model.toReal b)
  have hsub_fin :
      if Model.toReal a ≤ Model.toReal b then Model.isFinite (Model.sub a b) = true
      else Model.isFinite (Model.sub b a) = true := by
    split_ifs
    · exact Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite a b
        FloatFormat.isIEEE_binary64 ha hb hdiff_range
    · exact Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite b a
        FloatFormat.isIEEE_binary64 hb ha (by rwa [abs_sub_comm])
  have hout : Model.isFinite (logAddExpDecomposed expFn log1pFn a b) = true := by
    by_cases hab : Model.toReal a ≤ Model.toReal b
    · simp only [logAddExpDecomposed, ite_eq_left hab]
      simp only [ite_eq_left hab] at hsub_fin
      obtain ⟨hl_fin, hl_err⟩ := logAddExpDecomposed_ordered_step hexp hlog1p hsmall hab hsub_fin
      refine Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite
        b (log1pFn (expFn (Model.sub a b))) FloatFormat.isIEEE_binary64 hb hl_fin ?_
      have hmax_eq : max (Model.toReal a) (Model.toReal b) = Model.toReal b := max_eq_right hab
      have habs_eq : |Model.toReal a - Model.toReal b| = Model.toReal b - Model.toReal a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      have hmid_err :
          |(Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b)))) -
            Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
            logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
        rw [hexact_eq, hmax_eq, habs_eq]
        simpa [add_sub_add_left_eq_sub] using hl_err
      have h1 := abs_sub_abs_le_abs_sub
        (Model.toReal b + Model.toReal (log1pFn (expFn (Model.sub a b))))
        (Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)))
      linarith
    · have hba : Model.toReal b ≤ Model.toReal a := (not_le.mp hab).le
      simp only [logAddExpDecomposed, ite_eq_right hab]
      simp only [ite_eq_right hab] at hsub_fin
      obtain ⟨hl_fin, hl_err⟩ := logAddExpDecomposed_ordered_step hexp hlog1p hsmall hba hsub_fin
      refine Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite
        a (log1pFn (expFn (Model.sub b a))) FloatFormat.isIEEE_binary64 ha hl_fin ?_
      have hmax_eq : max (Model.toReal a) (Model.toReal b) = Model.toReal a := max_eq_left hba
      have habs_eq : |Model.toReal a - Model.toReal b| = Model.toReal a - Model.toReal b :=
        abs_of_nonneg (sub_nonneg.mpr hba)
      have hmid_err :
          |(Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a)))) -
            Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
            logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p := by
        rw [hexact_eq, hmax_eq, habs_eq]
        simpa [add_sub_add_left_eq_sub] using hl_err
      have h1 := abs_sub_abs_le_abs_sub
        (Model.toReal a + Model.toReal (log1pFn (expFn (Model.sub b a))))
        (Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b)))
      linarith
  exact ⟨hout, logAddExpDecomposed_mixedError hexp hlog1p hsmall a b hsub_fin hout⟩

/-! ### Discharging Contracts for `FloatLib.CorrectlyRounded` and 1-ULP Host `libm` -/

/-- `FloatLib`'s `CorrectlyRounded.exp` satisfies `ExpNonposContract` at `(u64, η64)`
(`2⁻⁵³`, `2⁻¹⁰⁷⁵`) on all nonpositive finite binary64 inputs. -/
theorem correctlyRounded_exp_contract
    (budget : FloatLib.Floats.Certified.Budget) :
    ExpNonposContract
      (fun x : B64 => Model.Transcendentals.CorrectlyRounded.exp x budget) u64 η64 := by
  refine ⟨u64_pos.le, η64_nonneg, fun x hx hx0 => ?_⟩
  have hexp_le_one : Real.exp (Model.toReal x) ≤ 1 := Real.exp_le_one_iff.mpr hx0
  have hthr : (1 : ℝ) < Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64 :=
    Model.Transcendentals.CorrectlyRounded.one_lt_overflowThreshold FloatFormat.isIEEE_binary64
  have hrange :
      Real.exp (Model.toReal x) <
        Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64 :=
    hexp_le_one.trans_lt hthr
  have hfin : Model.isFinite (Model.Transcendentals.CorrectlyRounded.exp x budget) = true :=
    (Model.Transcendentals.CorrectlyRounded.isFinite_exp_iff
      FloatFormat.isIEEE_binary64 hx).mpr hrange
  have hnn : 0 ≤ Model.toReal (Model.Transcendentals.CorrectlyRounded.exp x budget) :=
    Model.Transcendentals.CorrectlyRounded.toReal_exp_nonneg
      FloatFormat.isIEEE_binary64 x (budget := budget)
  have herr := Model.Transcendentals.CorrectlyRounded.abs_toReal_exp_sub_le
    FloatFormat.isIEEE_binary64 hx hrange (budget := budget)
  rw [unitRoundoffAt_binary64, underflowErrorAt_binary64,
    abs_of_pos (Real.exp_pos (Model.toReal x))] at herr
  exact ⟨hfin, hnn, herr⟩

private lemma two_lt_overflowThreshold {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) :
    (2 : ℝ) < Model.Transcendentals.Certified.overflowThreshold fmt := by
  have hpi := Model.pi_lt_overflowThreshold fmt hfmt
  rw [← Model.Transcendentals.CorrectlyRounded.cast_overflowThreshold] at hpi
  linarith [Real.pi_gt_three]

/-- `FloatLib`'s `CorrectlyRounded.logp1` satisfies `Log1pNonnegContract` at `(u64, η64)`
(`2⁻⁵³`, `2⁻¹⁰⁷⁵`) on all finite binary64 inputs in `[0, 2]`. -/
theorem correctlyRounded_logp1_contract
    (budget : FloatLib.Floats.Certified.Budget) :
    Log1pNonnegContract
      (fun y : B64 => Model.Transcendentals.CorrectlyRounded.logp1 y budget) u64 η64 := by
  refine ⟨u64_pos.le, η64_nonneg, fun y hy hy0 hy2 => ?_⟩
  have hdom : -1 < Model.toReal y := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + Model.toReal y) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + Model.toReal y) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Model.toReal y)
    linarith
  have hthr_ge :
      (2 : ℝ) < Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64 :=
    two_lt_overflowThreshold FloatFormat.isIEEE_binary64
  have hrange :
      |Real.log (1 + Model.toReal y)| <
        Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64 := by
    rw [abs_of_nonneg hlog_nn]
    exact hlog_le.trans_lt hthr_ge
  have hfin : Model.isFinite (Model.Transcendentals.CorrectlyRounded.logp1 y budget) = true :=
    (Model.Transcendentals.CorrectlyRounded.isFinite_logp1_iff
      FloatFormat.isIEEE_binary64 hy hdom).mpr hrange
  have herr := Model.Transcendentals.CorrectlyRounded.abs_toReal_logp1_sub_le
    FloatFormat.isIEEE_binary64 hy hdom hrange (budget := budget)
  rw [unitRoundoffAt_binary64, underflowErrorAt_binary64] at herr
  exact ⟨hfin, herr⟩

/-- Concrete binary64 bound for decomposed `max(a, b) + logp1(exp(-|a - b|))` instantiated with
`FloatLib`'s correctly rounded `exp` and `logp1` kernels:
`|res - log (exp a + exp b)| ≤ 2⁻⁵³ * |log (exp a + exp b)| + 3 * 2⁻⁵³`. -/
theorem logAddExpDecomposed_correctlyRounded_bound
    (bExp bLog1p : FloatLib.Floats.Certified.Budget) (a b : B64)
    (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hdiff_range : |Model.toReal a - Model.toReal b| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hsum_range :
      |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 3 * u64 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    let expFn : B64 → B64 := fun x => Model.Transcendentals.CorrectlyRounded.exp x bExp
    let log1pFn : B64 → B64 := fun y => Model.Transcendentals.CorrectlyRounded.logp1 y bLog1p
    Model.isFinite (logAddExpDecomposed expFn log1pFn a b) = true ∧
    |Model.toReal (logAddExpDecomposed expFn log1pFn a b) -
        Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
      u64 * |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 3 * u64 := by
  intro expFn log1pFn
  have hu_le : u64 ≤ 1 / 1000 := u64_le_milli
  have hη_le : η64 ≤ (1 / 1000 : ℝ) * u64 := η64_le_milli_mul_u64
  have hu_pos : 0 < u64 := u64_pos
  have hη_nn : 0 ≤ η64 := η64_nonneg
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hcorr_le : (1 + u64) * logAddExpCorrErr u64 η64 u64 η64 ≤ 3 * u64 := by
    have h1 : (1 + u64) * (u64 + u64 + η64) ≤ 2.1 * u64 := by nlinarith
    have h2 : logAddExpCorrErr u64 η64 u64 η64 ≤ 2.9 * u64 := by
      unfold logAddExpCorrErr
      nlinarith
    nlinarith
  have hcorr_le' : logAddExpCorrErr u64 η64 u64 η64 ≤ 3 * u64 := by
    have hc_nn : 0 ≤ logAddExpCorrErr u64 η64 u64 η64 := by
      unfold logAddExpCorrErr
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hu_nn : 0 ≤ u64 := u64_pos.le
      positivity
    nlinarith
  have hsmall : u64 + η64 ≤ 1 := by nlinarith
  obtain ⟨hfin, hm⟩ := logAddExpDecomposed_finite_and_error
    (correctlyRounded_exp_contract bExp) (correctlyRounded_logp1_contract bLog1p)
    hsmall a b ha hb hdiff_range (by linarith)
  exact ⟨hfin, hm.bound.trans (by linarith)⟩

/-- Explicit 1-ULP host `libm` corollary (`ε_exp = ε_log1p = 2 * 2⁻⁵³`,
`η_exp = η_log1p = 2 * 2⁻¹⁰⁷⁵`): under these explicit libm accuracy hypotheses (assumed, not
proved, for Rust/C `libm`), decomposed binary64 `log_add_exp` satisfies
`|res - log (exp a + exp b)| ≤ 2⁻⁵³ * |log (exp a + exp b)| + 5 * 2⁻⁵³`. -/
theorem logAddExpDecomposed_oneUlp_libm_bound {expFn log1pFn : B64 → B64}
    (hexp : ExpNonposContract expFn (2 * u64) (2 * η64))
    (hlog1p : Log1pNonnegContract log1pFn (2 * u64) (2 * η64))
    (a b : B64) (ha : Model.isFinite a = true) (hb : Model.isFinite b = true)
    (hdiff_range : |Model.toReal a - Model.toReal b| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hsum_range :
      |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 5 * u64 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    Model.isFinite (logAddExpDecomposed expFn log1pFn a b) = true ∧
    |Model.toReal (logAddExpDecomposed expFn log1pFn a b) -
        Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| ≤
      u64 * |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 5 * u64 := by
  have hu_le : u64 ≤ 1 / 1000 := u64_le_milli
  have hη_le : η64 ≤ (1 / 1000 : ℝ) * u64 := η64_le_milli_mul_u64
  have hu_pos : 0 < u64 := u64_pos
  have hη_nn : 0 ≤ η64 := η64_nonneg
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hcorr_le : (1 + u64) * logAddExpCorrErr (2 * u64) (2 * η64) (2 * u64) (2 * η64) ≤
      5 * u64 := by
    have h1 : (1 + 2 * u64) * (u64 + 2 * u64 + 2 * η64) ≤ 3.1 * u64 := by nlinarith
    have h2 : logAddExpCorrErr (2 * u64) (2 * η64) (2 * u64) (2 * η64) ≤ 4.6 * u64 := by
      unfold logAddExpCorrErr
      nlinarith
    nlinarith
  have hcorr_le' : logAddExpCorrErr (2 * u64) (2 * η64) (2 * u64) (2 * η64) ≤ 5 * u64 := by
    have hc_nn : 0 ≤ logAddExpCorrErr (2 * u64) (2 * η64) (2 * u64) (2 * η64) := by
      unfold logAddExpCorrErr
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hu_nn : 0 ≤ u64 := u64_pos.le
      positivity
    nlinarith
  have hsmall : 2 * u64 + 2 * η64 ≤ 1 := by nlinarith
  obtain ⟨hfin, hm⟩ := logAddExpDecomposed_finite_and_error
    hexp hlog1p hsmall a b ha hb hdiff_range (by linarith)
  exact ⟨hfin, hm.bound.trans (by linarith)⟩

/-! ## Part 3: Finite `Fin (n + 1)` Binary64 `log_sum_exp` Fold Bounds -/

/-- Exact real-valued `log_sum_exp` over a nonempty `Fin (n + 1)` family. -/
def logSumExpExact {n : ℕ} (xs : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (∑ i : Fin (n + 1), Real.exp (xs i))

/-- Left-associative binary64 `log_sum_exp` fold over a nonempty `Fin (n + 1)` array,
folding in index order `0, 1, ..., n` (`Fin.sum_univ_castSucc` order). -/
def logSumExpFold (op : B64 → B64 → B64) : ∀ {n : ℕ}, (Fin (n + 1) → B64) → B64
  | 0, xf => xf 0
  | n + 1, xf => op (logSumExpFold op (fun i : Fin (n + 1) => xf i.castSucc)) (xf (Fin.last (n + 1)))

/-- Recurrence relating `logSumExpExact` on `Fin (n + 2)` to `FloatLib.Numerics.logAddExp`. -/
theorem logSumExpExact_snoc {n : ℕ} (xs : Fin (n + 2) → ℝ) :
    logSumExpExact xs =
      FloatLib.Numerics.logAddExp
        (logSumExpExact (fun i : Fin (n + 1) => xs i.castSucc))
        (xs (Fin.last (n + 1))) := by
  unfold logSumExpExact FloatLib.Numerics.logAddExp
  have hpos : 0 < ∑ i : Fin (n + 1), Real.exp (xs i.castSucc) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Fin.sum_univ_castSucc, Real.exp_log hpos]

/-- Exact magnitude envelope for `logSumExpExact`: if `|xs i| ≤ B` for all `i : Fin (n + 1)`,
then `|log (∑ i, exp (xs i))| ≤ B + log (n + 1)`. -/
theorem abs_logSumExpExact_le {n : ℕ} (xs : Fin (n + 1) → ℝ) {B : ℝ}
    (hB : ∀ i : Fin (n + 1), |xs i| ≤ B) :
    |logSumExpExact xs| ≤ B + Real.log (n + 1 : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have hsum_pos : 0 < ∑ i : Fin (n + 1), Real.exp (xs i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hupper_sum : ∑ i : Fin (n + 1), Real.exp (xs i) ≤ ((n + 1 : ℕ) : ℝ) * Real.exp B := by
    calc
      ∑ i : Fin (n + 1), Real.exp (xs i)
          ≤ ∑ _i : Fin (n + 1), Real.exp B :=
        Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ((abs_le.mp (hB i)).2)
      _ = ((n + 1 : ℕ) : ℝ) * Real.exp B := by simp
  have hupper : logSumExpExact xs ≤ B + Real.log (n + 1 : ℝ) := by
    unfold logSumExpExact
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc
      Real.log (∑ i : Fin (n + 1), Real.exp (xs i))
          ≤ Real.log ((n + 1 : ℝ) * Real.exp B) := by
        apply Real.log_le_log hsum_pos
        simpa [Nat.cast_add, Nat.cast_one] using hupper_sum
      _ = Real.log (n + 1 : ℝ) + Real.log (Real.exp B) :=
        Real.log_mul hn_pos.ne' (Real.exp_pos B).ne'
      _ = B + Real.log (n + 1 : ℝ) := by rw [Real.log_exp]; ring
  have hlower : -(B + Real.log (n + 1 : ℝ)) ≤ logSumExpExact xs := by
    unfold logSumExpExact
    have h0 : Real.exp (-B) ≤ ∑ i : Fin (n + 1), Real.exp (xs i) := by
      have hterm : Real.exp (-B) ≤ Real.exp (xs 0) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB 0)).1])
      exact hterm.trans
        (Finset.single_le_sum (fun i _ => (Real.exp_pos (xs i)).le) (Finset.mem_univ 0))
    have hlog0 : -B ≤ Real.log (∑ i : Fin (n + 1), Real.exp (xs i)) := by
      calc
        -B = Real.log (Real.exp (-B)) := (Real.log_exp (-B)).symm
        _ ≤ Real.log (∑ i : Fin (n + 1), Real.exp (xs i)) := Real.log_le_log (Real.exp_pos _) h0
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Prefix accumulator at step `k ≤ n` of `logSumExpFold op xf`. -/
def logSumExpPrefix (op : B64 → B64 → B64) {n : ℕ} (xf : Fin (n + 1) → B64) (k : ℕ)
    (hk : k ≤ n) : B64 :=
  logSumExpFold op (fun i : Fin (k + 1) => xf ⟨i.1, by omega⟩)

/-- Uniform per-step `Fin (n + 1)` binary64 `log_sum_exp` fold bound:
if input terms satisfy `|toReal (xf i) - xs i| ≤ δ_in` and each binary fold step has local error
at most `Δ_step`, then the left-associative fold satisfies
`|toReal (logSumExpFold op xf) - Real.log (∑ i, Real.exp (xs i))| ≤ δ_in + n * Δ_step`. -/
theorem logSumExpFold_abs_error (op : B64 → B64 → B64) :
    ∀ {n : ℕ} (xs : Fin (n + 1) → ℝ) (xf : Fin (n + 1) → B64) {δ_in Δ_step : ℝ},
    0 ≤ δ_in → 0 ≤ Δ_step →
    (∀ i : Fin (n + 1), |Model.toReal (xf i) - xs i| ≤ δ_in) →
    (∀ (k : ℕ) (hk : k < n),
      let acc := logSumExpPrefix op xf k hk.le
      |Model.toReal (op acc (xf ⟨k + 1, by omega⟩)) -
          FloatLib.Numerics.logAddExp (Model.toReal acc)
            (Model.toReal (xf ⟨k + 1, by omega⟩))| ≤
        Δ_step) →
    |Model.toReal (logSumExpFold op xf) - Real.log (∑ i : Fin (n + 1), Real.exp (xs i))| ≤
      δ_in + (n : ℝ) * Δ_step
  | 0, xs, xf, δ_in, Δ_step, _, _, hin, _ => by
      have hsum : Real.log (∑ i : Fin 1, Real.exp (xs i)) = xs 0 := by
        simp [Real.log_exp]
      simpa [logSumExpFold, hsum] using hin 0
  | n + 1, xs, xf, δ_in, Δ_step, hδ, hΔ, hin, hstep => by
      let xs' : Fin (n + 1) → ℝ := fun i => xs i.castSucc
      let xf' : Fin (n + 1) → B64 := fun i => xf i.castSucc
      have hin' : ∀ i : Fin (n + 1), |Model.toReal (xf' i) - xs' i| ≤ δ_in :=
        fun i => hin i.castSucc
      have hstep' : ∀ (k : ℕ) (hk : k < n),
          let acc := logSumExpPrefix op xf' k hk.le
          |Model.toReal (op acc (xf' ⟨k + 1, by omega⟩)) -
              FloatLib.Numerics.logAddExp (Model.toReal acc)
                (Model.toReal (xf' ⟨k + 1, by omega⟩))| ≤
            Δ_step := fun k hk => hstep k (Nat.lt_succ_of_lt hk)
      have ih := logSumExpFold_abs_error op xs' xf' hδ hΔ hin' hstep'
      have hlocal := hstep n (Nat.lt_succ_self n)
      have hacc_eq : logSumExpPrefix op xf n (Nat.le_succ n) = logSumExpFold op xf' := rfl
      have hlast_eq : xf ⟨n + 1, by omega⟩ = xf (Fin.last (n + 1)) := rfl
      rw [hacc_eq, hlast_eq] at hlocal
      have hsnoc : Real.log (∑ i : Fin (n + 2), Real.exp (xs i)) =
          FloatLib.Numerics.logAddExp (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i)))
            (xs (Fin.last (n + 1))) :=
        logSumExpExact_snoc xs
      rw [logSumExpFold, hsnoc]
      have hprop := FloatLib.Numerics.logAddExp_error ih (hin (Fin.last (n + 1))) hlocal
      have hmax : max (δ_in + (n : ℝ) * Δ_step) δ_in = δ_in + (n : ℝ) * Δ_step :=
        max_eq_left (by nlinarith)
      rw [hmax] at hprop
      push_cast
      linarith

/-- Cumulative mixed-error envelope `(1 + r)^n * (δ_in + n * (r * M + a))` for an `n`-step
left-associative `log_sum_exp` fold. -/
def lseFoldBound (n : ℕ) (r a δ_in M : ℝ) : ℝ :=
  (1 + r) ^ n * (δ_in + (n : ℝ) * (r * M + a))

private lemma lseFoldBound_mono_M {n : ℕ} {r a δ_in M₁ M₂ : ℝ}
    (hr : 0 ≤ r) (hM : M₁ ≤ M₂) :
    lseFoldBound n r a δ_in M₁ ≤ lseFoldBound n r a δ_in M₂ := by
  unfold lseFoldBound
  have h1 : 0 ≤ (1 + r) ^ n := by positivity
  have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  refine mul_le_mul_of_nonneg_left ?_ h1
  refine add_le_add le_rfl ?_
  refine mul_le_mul_of_nonneg_left ?_ h2
  linarith [mul_le_mul_of_nonneg_left hM hr]

private lemma lseFoldBound_step {k : ℕ} {r a δ_in M : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hM : 0 ≤ M) :
    (1 + r) * lseFoldBound k r a δ_in M + (r * M + a) ≤
      lseFoldBound (k + 1) r a δ_in M := by
  unfold lseFoldBound
  have hc : 0 ≤ r * M + a := by positivity
  have hpow : (1 : ℝ) ≤ (1 + r) ^ (k + 1) := one_le_pow₀ (by linarith)
  have hmul : (1 + r) * (1 + r) ^ k = (1 + r) ^ (k + 1) := by rw [pow_succ']
  push_cast
  calc
    (1 + r) * ((1 + r) ^ k * (δ_in + (k : ℝ) * (r * M + a))) + (r * M + a)
        = (1 + r) ^ (k + 1) * (δ_in + (k : ℝ) * (r * M + a)) + (r * M + a) := by
      rw [← mul_assoc, hmul]
    _ ≤ (1 + r) ^ (k + 1) * (δ_in + (k : ℝ) * (r * M + a)) +
          (1 + r) ^ (k + 1) * (r * M + a) := by nlinarith
    _ = (1 + r) ^ (k + 1) * (δ_in + ((k : ℝ) + 1) * (r * M + a)) := by ring

private lemma delta_le_lseFoldBound {k : ℕ} {r a δ_in M : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hδ : 0 ≤ δ_in) (hM : 0 ≤ M) :
    δ_in ≤ lseFoldBound k r a δ_in M := by
  unfold lseFoldBound
  have hpow : (1 : ℝ) ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
  have hterm : 0 ≤ (k : ℝ) * (r * M + a) := by positivity
  nlinarith

/-- Inductive mixed-error `Fin (n + 1)` binary64 `log_sum_exp` fold bound:
if each fold step satisfies `MixedError _ (logAddExp _ _) r a`, input terms satisfy
`|toReal (xf i) - xs i| ≤ δ_in`, and `|xs i| ≤ B`, then the left-associative fold satisfies
`|toReal (logSumExpFold op xf) - log (∑ i, exp (xs i))| ≤
 (1 + r)^n * (δ_in + n * (r * (B + log (n + 1)) + a))`. -/
theorem logSumExpFold_mixedError_bound (op : B64 → B64 → B64) :
    ∀ {n : ℕ} (xs : Fin (n + 1) → ℝ) (xf : Fin (n + 1) → B64) {r a δ_in B : ℝ},
    0 ≤ r → 0 ≤ a → 0 ≤ δ_in → 0 ≤ B →
    (∀ i : Fin (n + 1), |xs i| ≤ B) →
    (∀ i : Fin (n + 1), |Model.toReal (xf i) - xs i| ≤ δ_in) →
    (∀ (k : ℕ) (hk : k < n),
      let acc := logSumExpPrefix op xf k hk.le
      MixedError (Model.toReal (op acc (xf ⟨k + 1, by omega⟩)))
        (FloatLib.Numerics.logAddExp (Model.toReal acc)
          (Model.toReal (xf ⟨k + 1, by omega⟩))) r a) →
    |Model.toReal (logSumExpFold op xf) - Real.log (∑ i : Fin (n + 1), Real.exp (xs i))| ≤
      lseFoldBound n r a δ_in (B + Real.log (n + 1 : ℝ))
  | 0, xs, xf, r, a, δ_in, B, _, _, _, _, _, hin, _ => by
      have hsum : Real.log (∑ i : Fin 1, Real.exp (xs i)) = xs 0 := by
        simp [Real.log_exp]
      simpa [logSumExpFold, lseFoldBound, hsum] using hin 0
  | n + 1, xs, xf, r, a, δ_in, B, hr, ha, hδ, hB_nn, hB, hin, hstep => by
      let xs' : Fin (n + 1) → ℝ := fun i => xs i.castSucc
      let xf' : Fin (n + 1) → B64 := fun i => xf i.castSucc
      have ih_raw := logSumExpFold_mixedError_bound op xs' xf' hr ha hδ hB_nn
        (fun i => hB i.castSucc) (fun i => hin i.castSucc)
        (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hM_le : B + Real.log (n + 1 : ℝ) ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have h2 : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        linarith [Real.log_le_log h1 h2]
      have hM_nn : 0 ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have : 0 ≤ Real.log ((n + 1 : ℕ) + 1 : ℝ) :=
          Real.log_nonneg (by push_cast; linarith)
        linarith
      have ih : |Model.toReal (logSumExpFold op xf') -
            Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))| ≤
          lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
        ih_raw.trans (lseFoldBound_mono_M hr hM_le)
      have hlocal_m := hstep n (Nat.lt_succ_self n)
      have hacc_eq : logSumExpPrefix op xf n (Nat.le_succ n) = logSumExpFold op xf' := rfl
      have hlast_eq : xf ⟨n + 1, by omega⟩ = xf (Fin.last (n + 1)) := rfl
      rw [hacc_eq, hlast_eq] at hlocal_m
      have hsnoc : Real.log (∑ i : Fin (n + 2), Real.exp (xs i)) =
          FloatLib.Numerics.logAddExp (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i)))
            (xs (Fin.last (n + 1))) :=
        logSumExpExact_snoc xs
      set exact_full := Real.log (∑ i : Fin (n + 2), Real.exp (xs i))
      set exact_arg := FloatLib.Numerics.logAddExp (Model.toReal (logSumExpFold op xf'))
        (Model.toReal (xf (Fin.last (n + 1))))
      have hlip : |exact_arg - exact_full| ≤
          lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        rw [hsnoc]
        have h1 := FloatLib.Numerics.abs_logAddExp_sub_logAddExp_le
          (Model.toReal (logSumExpFold op xf')) (Model.toReal (xf (Fin.last (n + 1))))
          (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))) (xs (Fin.last (n + 1)))
        have h2 := max_le_max ih (hin (Fin.last (n + 1)))
        have h3 : max (lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) δ_in =
            lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
          max_eq_left (delta_le_lseFoldBound hr ha hδ hM_nn)
        exact h1.trans (h2.trans_eq h3)
      have hexact_abs : |exact_full| ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h := abs_logSumExpExact_le xs hB
        simpa [logSumExpExact, Nat.cast_add, Nat.cast_one] using h
      have harg_abs : |exact_arg| ≤
          (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        have h1 := abs_sub_abs_le_abs_sub exact_arg exact_full
        linarith
      have htri := abs_sub_le (Model.toReal (logSumExpFold op xf)) exact_arg exact_full
      have hlocal_bound : |Model.toReal (logSumExpFold op xf) - exact_arg| ≤ r * |exact_arg| + a :=
        hlocal_m.bound
      have hstep_ineq := lseFoldBound_step (k := n) (r := r) (a := a) (δ_in := δ_in)
        (M := B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) hr ha hM_nn
      have htot : |Model.toReal (logSumExpFold op xf) - exact_full| ≤
          (1 + r) * lseFoldBound n r a δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            (r * (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) + a) := by
        nlinarith
      simpa [Nat.cast_add, Nat.cast_one] using htot.trans hstep_ineq

private lemma lseFoldBound_mono_n {k n : ℕ} {r a δ_in M : ℝ}
    (hkn : k ≤ n) (hr : 0 ≤ r) (ha : 0 ≤ a) (hδ : 0 ≤ δ_in) (hM : 0 ≤ M) :
    lseFoldBound k r a δ_in M ≤ lseFoldBound n r a δ_in M := by
  unfold lseFoldBound
  have h1 : (1 + r) ^ k ≤ (1 + r) ^ n := pow_le_pow_right₀ (by linarith) hkn
  have h2 : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have h3 : 0 ≤ r * M + a := by positivity
  have h4 : 0 ≤ (1 + r) ^ k := by positivity
  have h5 : 0 ≤ δ_in + (k : ℝ) * (r * M + a) := by positivity
  have h6 : δ_in + (k : ℝ) * (r * M + a) ≤ δ_in + (n : ℝ) * (r * M + a) := by
    linarith [mul_le_mul_of_nonneg_right h2 h3]
  exact mul_le_mul h1 h6 h5 (by positivity)

/-- Self-contained inductive finiteness + error bound for `logSumExpFold` using `FloatLib`'s
`Model.logAddExp` in binary64: intermediate accumulator finiteness is discharged automatically
from a single overflow-free domain inequality. -/
theorem logSumExpFold_modelLogAddExp_bound :
    ∀ {n : ℕ} (xs : Fin (n + 1) → ℝ) (xf : Fin (n + 1) → B64) {δ_in B : ℝ},
    0 ≤ δ_in → 0 ≤ B →
    (∀ i : Fin (n + 1), Model.isFinite (xf i) = true) →
    (∀ i : Fin (n + 1), |xs i| ≤ B) →
    (∀ i : Fin (n + 1), |Model.toReal (xf i) - xs i| ≤ δ_in) →
    (B + Real.log (n + 1 : ℝ)) +
        lseFoldBound n u64 (2 * η64) δ_in (B + Real.log (n + 1 : ℝ)) + 1 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) →
    Model.isFinite (logSumExpFold (fun x y => Model.logAddExp x y) xf) = true ∧
    |Model.toReal (logSumExpFold (fun x y => Model.logAddExp x y) xf) -
        Real.log (∑ i : Fin (n + 1), Real.exp (xs i))| ≤
      lseFoldBound n u64 (2 * η64) δ_in (B + Real.log (n + 1 : ℝ))
  | 0, xs, xf, δ_in, B, _, _, hfin, _, hin, _ => by
      have hsum : Real.log (∑ i : Fin 1, Real.exp (xs i)) = xs 0 := by
        simp [Real.log_exp]
      exact ⟨hfin 0, by simpa [logSumExpFold, lseFoldBound, hsum] using hin 0⟩
  | n + 1, xs, xf, δ_in, B, hδ, hB_nn, hfin, hB, hin, hrange => by
      let op : B64 → B64 → B64 := fun x y => Model.logAddExp x y
      let xs' : Fin (n + 1) → ℝ := fun i => xs i.castSucc
      let xf' : Fin (n + 1) → B64 := fun i => xf i.castSucc
      have hu_nn : 0 ≤ u64 := u64_pos.le
      have h2η_nn : 0 ≤ 2 * η64 := by linarith [η64_nonneg]
      have hM_le : B + Real.log (n + 1 : ℝ) ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have h2 : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        linarith [Real.log_le_log h1 h2]
      have hM_nn : 0 ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have : 0 ≤ Real.log ((n + 1 : ℕ) + 1 : ℝ) := Real.log_nonneg (by push_cast; linarith)
        linarith
      have hrange' :
          (B + Real.log (n + 1 : ℝ)) +
              lseFoldBound n u64 (2 * η64) δ_in (B + Real.log (n + 1 : ℝ)) + 1 ≤
            Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have h1 := lseFoldBound_mono_M (n := n) (a := 2 * η64) (δ_in := δ_in) hu_nn hM_le
        have h2 := lseFoldBound_mono_n (k := n) (n := n + 1) (Nat.le_succ n)
          hu_nn h2η_nn hδ hM_nn
        have hrange_cast :
            (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
                lseFoldBound (n + 1) u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) + 1 ≤
              Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
          simpa [Nat.cast_add, Nat.cast_one] using hrange
        linarith
      obtain ⟨hfin_prev, ih_raw⟩ := logSumExpFold_modelLogAddExp_bound xs' xf' hδ hB_nn
        (fun i => hfin i.castSucc) (fun i => hB i.castSucc) (fun i => hin i.castSucc) hrange'
      have ih : |Model.toReal (logSumExpFold op xf') -
            Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))| ≤
          lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
        ih_raw.trans (lseFoldBound_mono_M hu_nn hM_le)
      have hsnoc : Real.log (∑ i : Fin (n + 2), Real.exp (xs i)) =
          FloatLib.Numerics.logAddExp (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i)))
            (xs (Fin.last (n + 1))) :=
        logSumExpExact_snoc xs
      set exact_full := Real.log (∑ i : Fin (n + 2), Real.exp (xs i))
      set exact_arg := FloatLib.Numerics.logAddExp (Model.toReal (logSumExpFold op xf'))
        (Model.toReal (xf (Fin.last (n + 1))))
      have hlip : |exact_arg - exact_full| ≤
          lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        rw [hsnoc]
        have h1 := FloatLib.Numerics.abs_logAddExp_sub_logAddExp_le
          (Model.toReal (logSumExpFold op xf')) (Model.toReal (xf (Fin.last (n + 1))))
          (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))) (xs (Fin.last (n + 1)))
        have h2 := max_le_max ih (hin (Fin.last (n + 1)))
        have h3 : max (lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) δ_in =
            lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
          max_eq_left (delta_le_lseFoldBound hu_nn h2η_nn hδ hM_nn)
        exact h1.trans (h2.trans_eq h3)
      have hexact_abs : |exact_full| ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h := abs_logSumExpExact_le xs hB
        simpa [logSumExpExact, Nat.cast_add, Nat.cast_one] using h
      have harg_abs : |exact_arg| ≤
          (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        have h1 := abs_sub_abs_le_abs_sub exact_arg exact_full
        linarith
      have hstep_range :
          |Real.log (Real.exp (Model.toReal (logSumExpFold op xf')) +
              Real.exp (Model.toReal (xf (Fin.last (n + 1)))))| + 1 ≤
            Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have h2 := lseFoldBound_mono_n (k := n) (n := n + 1) (Nat.le_succ n)
          hu_nn h2η_nn hδ hM_nn
        have hrange_cast :
            (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
                lseFoldBound (n + 1) u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) + 1 ≤
              Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
          simpa [Nat.cast_add, Nat.cast_one] using hrange
        have hex_arg_eq :
            Real.log (Real.exp (Model.toReal (logSumExpFold op xf')) +
              Real.exp (Model.toReal (xf (Fin.last (n + 1))))) = exact_arg := rfl
        rw [hex_arg_eq]
        linarith
      obtain ⟨hfin_step, _⟩ := logAddExp_b64_finite_of_bound
        (logSumExpFold op xf') (xf (Fin.last (n + 1))) hfin_prev (hfin (Fin.last (n + 1)))
        hstep_range
      have hlocal_m := logAddExp_b64_mixedError
        (logSumExpFold op xf') (xf (Fin.last (n + 1))) hfin_prev (hfin (Fin.last (n + 1)))
        hfin_step
      have htri := abs_sub_le (Model.toReal (logSumExpFold op xf)) exact_arg exact_full
      have hlocal_bound : |Model.toReal (logSumExpFold op xf) - exact_arg| ≤
          u64 * |exact_arg| + 2 * η64 := hlocal_m.bound
      have hstep_ineq := lseFoldBound_step (k := n) (r := u64) (a := 2 * η64)
        (δ_in := δ_in) (M := B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) hu_nn h2η_nn hM_nn
      have hmul_arg :
          u64 * |exact_arg| ≤
            u64 * ((B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
              lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left harg_abs hu_nn
      have htot : |Model.toReal (logSumExpFold op xf) - exact_full| ≤
          (1 + u64) * lseFoldBound n u64 (2 * η64) δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            (u64 * (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) + 2 * η64) := by
        linarith
      exact ⟨hfin_step, by simpa [Nat.cast_add, Nat.cast_one] using htot.trans hstep_ineq⟩

/-- Self-contained inductive finiteness + error bound for `logSumExpFold` using
`logAddExpDecomposed expFn log1pFn` under explicit libm contracts `(ε_exp, η_exp)` and
`(ε_log1p, η_log1p)`. -/
theorem logSumExpFold_decomposed_bound {expFn log1pFn : B64 → B64}
    {ε_exp η_exp ε_log1p η_log1p : ℝ}
    (hexp : ExpNonposContract expFn ε_exp η_exp)
    (hlog1p : Log1pNonnegContract log1pFn ε_log1p η_log1p)
    (hsmall : ε_exp + η_exp ≤ 1) :
    ∀ {n : ℕ} (xs : Fin (n + 1) → ℝ) (xf : Fin (n + 1) → B64) {δ_in B : ℝ},
    0 ≤ δ_in → 0 ≤ B →
    (∀ i : Fin (n + 1), Model.isFinite (xf i) = true) →
    (∀ i : Fin (n + 1), |xs i| ≤ B) →
    (∀ i : Fin (n + 1), |Model.toReal (xf i) - xs i| ≤ δ_in) →
    2 * ((B + Real.log (n + 1 : ℝ)) +
          lseFoldBound n u64 ((1 + u64) * logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p)
            δ_in (B + Real.log (n + 1 : ℝ))) +
        (1 + u64) * logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) →
    Model.isFinite (logSumExpFold (logAddExpDecomposed expFn log1pFn) xf) = true ∧
    |Model.toReal (logSumExpFold (logAddExpDecomposed expFn log1pFn) xf) -
        Real.log (∑ i : Fin (n + 1), Real.exp (xs i))| ≤
      lseFoldBound n u64 ((1 + u64) * logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p)
        δ_in (B + Real.log (n + 1 : ℝ))
  | 0, xs, xf, δ_in, B, _, _, hfin, _, hin, _ => by
      have hsum : Real.log (∑ i : Fin 1, Real.exp (xs i)) = xs 0 := by
        simp [Real.log_exp]
      exact ⟨hfin 0, by simpa [logSumExpFold, lseFoldBound, hsum] using hin 0⟩
  | n + 1, xs, xf, δ_in, B, hδ, hB_nn, hfin, hB, hin, hrange => by
      let op : B64 → B64 → B64 := logAddExpDecomposed expFn log1pFn
      let corr := logAddExpCorrErr ε_exp η_exp ε_log1p η_log1p
      let a_step := (1 + u64) * corr
      let xs' : Fin (n + 1) → ℝ := fun i => xs i.castSucc
      let xf' : Fin (n + 1) → B64 := fun i => xf i.castSucc
      have hu_nn : 0 ≤ u64 := u64_pos.le
      have hcorr_nn : 0 ≤ corr := by
        rcases hexp with ⟨hεe, hηe, _⟩
        rcases hlog1p with ⟨hεl, hηl, _⟩
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [corr, logAddExpCorrErr]
        positivity
      have ha_nn : 0 ≤ a_step := mul_nonneg (by linarith) hcorr_nn
      have hM_le : B + Real.log (n + 1 : ℝ) ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have h2 : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        linarith [Real.log_le_log h1 h2]
      have hM_nn : 0 ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have : 0 ≤ Real.log ((n + 1 : ℕ) + 1 : ℝ) := Real.log_nonneg (by push_cast; linarith)
        linarith
      have hrange_cast :
          2 * ((B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
              lseFoldBound (n + 1) u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) +
            a_step ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        simpa [Nat.cast_add, Nat.cast_one] using hrange
      have hrange' :
          2 * ((B + Real.log (n + 1 : ℝ)) +
              lseFoldBound n u64 a_step δ_in (B + Real.log (n + 1 : ℝ))) + a_step ≤
            Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have h1 := lseFoldBound_mono_M (n := n) (a := a_step) (δ_in := δ_in) hu_nn hM_le
        have h2 := lseFoldBound_mono_n (k := n) (n := n + 1) (Nat.le_succ n)
          hu_nn ha_nn hδ hM_nn
        linarith
      obtain ⟨hfin_prev, ih_raw⟩ := logSumExpFold_decomposed_bound hexp hlog1p hsmall xs' xf'
        hδ hB_nn (fun i => hfin i.castSucc) (fun i => hB i.castSucc) (fun i => hin i.castSucc)
        hrange'
      have ih : |Model.toReal (logSumExpFold op xf') -
            Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))| ≤
          lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
        ih_raw.trans (lseFoldBound_mono_M hu_nn hM_le)
      have hsnoc : Real.log (∑ i : Fin (n + 2), Real.exp (xs i)) =
          FloatLib.Numerics.logAddExp (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i)))
            (xs (Fin.last (n + 1))) :=
        logSumExpExact_snoc xs
      set exact_full := Real.log (∑ i : Fin (n + 2), Real.exp (xs i))
      set exact_arg := FloatLib.Numerics.logAddExp (Model.toReal (logSumExpFold op xf'))
        (Model.toReal (xf (Fin.last (n + 1))))
      have hlip : |exact_arg - exact_full| ≤
          lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        rw [hsnoc]
        have h1 := FloatLib.Numerics.abs_logAddExp_sub_logAddExp_le
          (Model.toReal (logSumExpFold op xf')) (Model.toReal (xf (Fin.last (n + 1))))
          (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))) (xs (Fin.last (n + 1)))
        have h2 := max_le_max ih (hin (Fin.last (n + 1)))
        have h3 : max (lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) δ_in =
            lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
          max_eq_left (delta_le_lseFoldBound hu_nn ha_nn hδ hM_nn)
        exact h1.trans (h2.trans_eq h3)
      have hexact_abs : |exact_full| ≤ B + Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
        have h := abs_logSumExpExact_le xs hB
        simpa [logSumExpExact, Nat.cast_add, Nat.cast_one] using h
      have harg_abs : |exact_arg| ≤
          (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        have h1 := abs_sub_abs_le_abs_sub exact_arg exact_full
        linarith
      have hprev_abs : |Model.toReal (logSumExpFold op xf')| ≤
          (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        have hprev_ex : |Real.log (∑ i : Fin (n + 1), Real.exp (xs' i))| ≤
            B + Real.log ((n + 1 : ℕ) + 1 : ℝ) :=
          (abs_logSumExpExact_le xs' (fun i => hB i.castSucc)).trans hM_le
        have h1 := abs_sub_abs_le_abs_sub (Model.toReal (logSumExpFold op xf'))
          (Real.log (∑ i : Fin (n + 1), Real.exp (xs' i)))
        linarith
      have hlast_abs : |Model.toReal (xf (Fin.last (n + 1)))| ≤
          (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
        have h1 := abs_sub_abs_le_abs_sub (Model.toReal (xf (Fin.last (n + 1))))
          (xs (Fin.last (n + 1)))
        have h2 := hin (Fin.last (n + 1))
        have h3 := hB (Fin.last (n + 1))
        have h4 := delta_le_lseFoldBound (k := n) (M := B + Real.log ((n + 1 : ℕ) + 1 : ℝ))
          hu_nn ha_nn hδ hM_nn
        have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) + 1 : ℝ) :=
          Real.log_nonneg (by push_cast; linarith)
        linarith
      have hlse_mono := lseFoldBound_mono_n (k := n) (n := n + 1) (Nat.le_succ n)
        hu_nn ha_nn hδ hM_nn
      have hdiff_range :
          |Model.toReal (logSumExpFold op xf') - Model.toReal (xf (Fin.last (n + 1)))| ≤
            Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have htri := abs_sub (Model.toReal (logSumExpFold op xf'))
          (Model.toReal (xf (Fin.last (n + 1))))
        linarith
      have hsum_range :
          |Real.log (Real.exp (Model.toReal (logSumExpFold op xf')) +
              Real.exp (Model.toReal (xf (Fin.last (n + 1)))))| + corr ≤
            Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have hcorr_le_a : corr ≤ a_step := by dsimp only [a_step]; nlinarith
        have h0_nn : 0 ≤ (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) := by
          have : 0 ≤ lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) :=
            hδ.trans (delta_le_lseFoldBound hu_nn ha_nn hδ hM_nn)
          linarith
        have hex_arg_eq :
            Real.log (Real.exp (Model.toReal (logSumExpFold op xf')) +
              Real.exp (Model.toReal (xf (Fin.last (n + 1))))) = exact_arg := rfl
        rw [hex_arg_eq]
        linarith
      obtain ⟨hfin_step, hlocal_m⟩ := logAddExpDecomposed_finite_and_error
        hexp hlog1p hsmall (logSumExpFold op xf') (xf (Fin.last (n + 1)))
        hfin_prev (hfin (Fin.last (n + 1))) hdiff_range hsum_range
      have htri := abs_sub_le (Model.toReal (logSumExpFold op xf)) exact_arg exact_full
      have hlocal_bound : |Model.toReal (logSumExpFold op xf) - exact_arg| ≤
          u64 * |exact_arg| + a_step := hlocal_m.bound
      have hstep_ineq := lseFoldBound_step (k := n) (r := u64) (a := a_step)
        (δ_in := δ_in) (M := B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) hu_nn ha_nn hM_nn
      have hmul_arg :
          u64 * |exact_arg| ≤
            u64 * ((B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
              lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left harg_abs hu_nn
      have htot : |Model.toReal (logSumExpFold op xf) - exact_full| ≤
          (1 + u64) * lseFoldBound n u64 a_step δ_in (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) +
            (u64 * (B + Real.log ((n + 1 : ℕ) + 1 : ℝ)) + a_step) := by
        linarith
      exact ⟨hfin_step, by simpa [Nat.cast_add, Nat.cast_one] using htot.trans hstep_ineq⟩

/-! ## Part 4: Rounded `log Z` Enclosure Bridging `CollapsedCoreEvidence` -/

/-- Binary64 addition perturbation lemma for `logZ_hat = Model.add lse_hat C_hat`:
given `|toReal lse_hat - logZ_quad| ≤ Δ_lse` and `|toReal C_hat - C| ≤ δ_C`, the finite binary64
sum `Model.add lse_hat C_hat` satisfies the computable outward-widening bound
`|toReal (Model.add lse_hat C_hat) - (logZ_quad + C)| ≤ Δ_lse + δ_C + u64 * |toReal lse_hat + toReal C_hat|`. -/
theorem abs_toReal_add_logZ_const_sub_le (lse_hat C_hat : B64) (logZ_quad C Δ_lse δ_C : ℝ)
    (hadd_fin : Model.isFinite (Model.add lse_hat C_hat) = true)
    (hlse : |Model.toReal lse_hat - logZ_quad| ≤ Δ_lse)
    (hC : |Model.toReal C_hat - C| ≤ δ_C) :
    |Model.toReal (Model.add lse_hat C_hat) - (logZ_quad + C)| ≤
      Δ_lse + δ_C + u64 * |Model.toReal lse_hat + Model.toReal C_hat| := by
  have hadd := Model.abs_toReal_add_sub_le_unitRoundoffAt
    lse_hat C_hat FloatFormat.isIEEE_binary64 hadd_fin
  rw [unitRoundoffAt_binary64] at hadd
  have hmid : |(Model.toReal lse_hat + Model.toReal C_hat) - (logZ_quad + C)| ≤ Δ_lse + δ_C := by
    have heq : (Model.toReal lse_hat + Model.toReal C_hat) - (logZ_quad + C) =
        (Model.toReal lse_hat - logZ_quad) + (Model.toReal C_hat - C) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hlse hC)
  have htri := abs_sub_le (Model.toReal (Model.add lse_hat C_hat))
    (Model.toReal lse_hat + Model.toReal C_hat) (logZ_quad + C)
  linarith

/-- General rounded `log Z` enclosure soundness bridging `CollapsedCoreEvidence.enclosure_sound`:
given any measurable partition covering `(0, π / 2)` (up to null sets) whose exact bin lower and
upper sums are represented in log-space as `∑ exp(xs_lb i)` (over active positive lower bins
`Fin (m + 1)`) and `∑ exp(xs_ub j)` (over upper bins `Fin (n + 1)`), and binary64-accumulated
`logZ_lb_hat = Model.add lse_lb C_hat` and `logZ_ub_hat = Model.add lse_ub C_hat` with assumed
accumulation errors `Δ_lb`, `Δ_ub` and constant error `δ_C`, the exact real-valued widened
interval `[toReal logZ_lb_hat - Δ_lb_tot, toReal logZ_ub_hat + Δ_ub_tot]` rigorously encloses
`Real.log (Z * Real.exp C)`. Here `logZ_lb_hat` and `logZ_ub_hat` are binary64 (`B64`), while
`Δ_lb_tot`, `Δ_ub_tot`, and `toReal logZ_hat ∓ Δ` are exact reals (`ℝ`); computing the final
widened endpoints in `f64` still requires directed rounding. -/
theorem rounded_logZ_enclosure_sound {κ : Type*} [Fintype κ] {m n : ℕ}
    (I : κ → Set ℝ) (L U : κ → ℝ) (f : ℝ → ℝ) (C : ℝ)
    (hm : ∀ k, MeasurableSet (I k))
    (hd : Pairwise (Function.onFun Disjoint I))
    (hc : (⋃ k, I k) =ᵐ[volume] Ioo 0 (Real.pi / 2))
    (hf_meas : Measurable f)
    (hL_nonneg : ∀ k, 0 ≤ L k)
    (hbounds : ∀ k, ∀ u ∈ I k, L k ≤ f u ∧ f u ≤ U k)
    (xs_lb : Fin (m + 1) → ℝ) (xs_ub : Fin (n + 1) → ℝ)
    (hsum_lb : ∑ i : Fin (m + 1), Real.exp (xs_lb i) = ∑ k, (volume (I k)).toReal * L k)
    (hsum_ub : ∑ j : Fin (n + 1), Real.exp (xs_ub j) = ∑ k, (volume (I k)).toReal * U k)
    (lse_lb lse_ub C_hat : B64) (Δ_lb Δ_ub δ_C : ℝ)
    (hlse_lb : |Model.toReal lse_lb - Real.log (∑ i : Fin (m + 1), Real.exp (xs_lb i))| ≤ Δ_lb)
    (hlse_ub : |Model.toReal lse_ub - Real.log (∑ j : Fin (n + 1), Real.exp (xs_ub j))| ≤ Δ_ub)
    (hC : |Model.toReal C_hat - C| ≤ δ_C)
    (hadd_lb_fin : Model.isFinite (Model.add lse_lb C_hat) = true)
    (hadd_ub_fin : Model.isFinite (Model.add lse_ub C_hat) = true) :
    let Z : ℝ := ∫ u in Ioo 0 (Real.pi / 2), f u
    let logZ_lb_hat : B64 := Model.add lse_lb C_hat
    let logZ_ub_hat : B64 := Model.add lse_ub C_hat
    let Δ_lb_tot : ℝ := Δ_lb + δ_C + u64 * |Model.toReal lse_lb + Model.toReal C_hat|
    let Δ_ub_tot : ℝ := Δ_ub + δ_C + u64 * |Model.toReal lse_ub + Model.toReal C_hat|
    Model.toReal logZ_lb_hat - Δ_lb_tot ≤ Real.log (Z * Real.exp C) ∧
    Real.log (Z * Real.exp C) ≤ Model.toReal logZ_ub_hat + Δ_ub_tot := by
  intro Z logZ_lb_hat logZ_ub_hat Δ_lb_tot Δ_ub_tot
  have hpos : 0 < ∑ k, (volume (I k)).toReal * L k := by
    rw [← hsum_lb]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨_, _, _, hlog_lb, hlog_ub⟩ :=
    enclosure_sound I L U f C hm hd hc hf_meas hL_nonneg hbounds hpos
  rw [hsum_lb] at hlse_lb
  rw [hsum_ub] at hlse_ub
  have herr_lb := abs_toReal_add_logZ_const_sub_le lse_lb C_hat
    (Real.log (∑ k, (volume (I k)).toReal * L k)) C Δ_lb δ_C hadd_lb_fin hlse_lb hC
  have herr_ub := abs_toReal_add_logZ_const_sub_le lse_ub C_hat
    (Real.log (∑ k, (volume (I k)).toReal * U k)) C Δ_ub δ_C hadd_ub_fin hlse_ub hC
  have hlb_step := (abs_le.mp herr_lb).2
  have hub_step := (abs_le.mp herr_ub).1
  exact ⟨by linarith, by linarith⟩

/-- End-to-end Paper 27 rounded `log Z` enclosure bridging
`CollapsedCoreEvidence.collapsedCore_enclosure_sound` with `FloatLib` binary64 `logSumExpFold`
accumulation (left-fold over `Model.logAddExp`) and IEEE binary64 `Model.add` for
`evidenceLogConst`.

Proves that for binary64-accumulated `logZ_lb_hat` and `logZ_ub_hat`, the exact real-valued
widened bounds `[toReal logZ_lb_hat - Δ_lb_tot, toReal logZ_ub_hat + Δ_ub_tot]` rigorously
enclose the exact full hierarchical marginal log-evidence
`Real.log (centeredFullEvidence p m₀ s σ y)`
(`= Real.log (nonCenteredFullEvidence p m₀ s σ y)`), handling `L_k = 0` on the terminal bin.
Here `logZ_lb_hat` and `logZ_ub_hat` are binary64 (`B64`), while `Δ_lb_tot`, `Δ_ub_tot`, and
`toReal logZ_hat ∓ Δ` are exact reals (`ℝ`) — computing the final widened endpoints in `f64`
still requires directed rounding — and `δ_lb`, `δ_ub`, `δ_C` are assumed evaluation error bounds
on the binary64 bin terms and log-constant. -/
theorem collapsedCore_rounded_logZ_enclosure_sound {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] {m n : ℕ}
    (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s)
    (a b : κ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ Real.pi / 2)
    (hd : Pairwise (Function.onFun Disjoint (fun k => Ico (a k) (b k))))
    (hc : (⋃ k, Ico (a k) (b k)) = Ico 0 (Real.pi / 2))
    (xs_lb : Fin (m + 1) → ℝ) (xs_ub : Fin (n + 1) → ℝ)
    (hsum_lb :
      ∑ i : Fin (m + 1), Real.exp (xs_lb i) =
        ∑ k, (volume (Ico (a k) (b k))).toReal *
          binLower p σ (fun j => y j - m₀) s (a k) (b k))
    (hsum_ub :
      ∑ j : Fin (n + 1), Real.exp (xs_ub j) =
        ∑ k, (volume (Ico (a k) (b k))).toReal *
          Real.exp (binUpper p σ (fun j => y j - m₀) s (a k) (b k)))
    (xf_lb : Fin (m + 1) → B64) (xf_ub : Fin (n + 1) → B64) (C_hat : B64)
    {δ_lb δ_ub δ_C B_lb B_ub : ℝ}
    (hδ_lb : 0 ≤ δ_lb) (hδ_ub : 0 ≤ δ_ub)
    (hB_lb_nn : 0 ≤ B_lb) (hB_ub_nn : 0 ≤ B_ub)
    (hfin_lb : ∀ i : Fin (m + 1), Model.isFinite (xf_lb i) = true)
    (hfin_ub : ∀ j : Fin (n + 1), Model.isFinite (xf_ub j) = true)
    (hfin_C : Model.isFinite C_hat = true)
    (hB_lb : ∀ i : Fin (m + 1), |xs_lb i| ≤ B_lb)
    (hB_ub : ∀ j : Fin (n + 1), |xs_ub j| ≤ B_ub)
    (hin_lb : ∀ i : Fin (m + 1), |Model.toReal (xf_lb i) - xs_lb i| ≤ δ_lb)
    (hin_ub : ∀ j : Fin (n + 1), |Model.toReal (xf_ub j) - xs_ub j| ≤ δ_ub)
    (hC_err : |Model.toReal C_hat - evidenceLogConst (Fintype.card ι) p| ≤ δ_C)
    (hrange_lb :
      (B_lb + Real.log (m + 1 : ℝ)) +
          lseFoldBound m u64 (2 * η64) δ_lb (B_lb + Real.log (m + 1 : ℝ)) + 1 ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hrange_ub :
      (B_ub + Real.log (n + 1 : ℝ)) +
          lseFoldBound n u64 (2 * η64) δ_ub (B_ub + Real.log (n + 1 : ℝ)) + 1 ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hadd_lb_range :
      |Model.toReal (logSumExpFold (fun x y => Model.logAddExp x y) xf_lb) + Model.toReal C_hat| ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (hadd_ub_range :
      |Model.toReal (logSumExpFold (fun x y => Model.logAddExp x y) xf_ub) + Model.toReal C_hat| ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    let lse_lb : B64 := logSumExpFold (fun x y => Model.logAddExp x y) xf_lb
    let lse_ub : B64 := logSumExpFold (fun x y => Model.logAddExp x y) xf_ub
    let logZ_lb_hat : B64 := Model.add lse_lb C_hat
    let logZ_ub_hat : B64 := Model.add lse_ub C_hat
    let Δ_lb_tot : ℝ :=
      lseFoldBound m u64 (2 * η64) δ_lb (B_lb + Real.log (m + 1 : ℝ)) +
        δ_C + u64 * |Model.toReal lse_lb + Model.toReal C_hat|
    let Δ_ub_tot : ℝ :=
      lseFoldBound n u64 (2 * η64) δ_ub (B_ub + Real.log (n + 1 : ℝ)) +
        δ_C + u64 * |Model.toReal lse_ub + Model.toReal C_hat|
    Model.isFinite logZ_lb_hat = true ∧
    Model.isFinite logZ_ub_hat = true ∧
    Model.toReal logZ_lb_hat - Δ_lb_tot ≤ Real.log (centeredFullEvidence p m₀ s σ y) ∧
    Real.log (centeredFullEvidence p m₀ s σ y) ≤ Model.toReal logZ_ub_hat + Δ_ub_tot ∧
    Real.log (centeredFullEvidence p m₀ s σ y) = Real.log (nonCenteredFullEvidence p m₀ s σ y) := by
  intro lse_lb lse_ub logZ_lb_hat logZ_ub_hat Δ_lb_tot Δ_ub_tot
  have hpos : 0 < ∑ k, (volume (Ico (a k) (b k))).toReal *
      binLower p σ (fun j => y j - m₀) s (a k) (b k) := by
    rw [← hsum_lb]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨hlog_lb, hlog_ub, hceqnc⟩ :=
    collapsedCore_enclosure_sound p m₀ s σ y hp hσ hs a b ha hb hd hc hpos
  obtain ⟨hlse_lb_fin, hlse_lb_err⟩ :=
    logSumExpFold_modelLogAddExp_bound xs_lb xf_lb hδ_lb hB_lb_nn hfin_lb hB_lb hin_lb hrange_lb
  obtain ⟨hlse_ub_fin, hlse_ub_err⟩ :=
    logSumExpFold_modelLogAddExp_bound xs_ub xf_ub hδ_ub hB_ub_nn hfin_ub hB_ub hin_ub hrange_ub
  have hadd_lb_fin : Model.isFinite logZ_lb_hat = true :=
    Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite
      lse_lb C_hat FloatFormat.isIEEE_binary64 hlse_lb_fin hfin_C hadd_lb_range
  have hadd_ub_fin : Model.isFinite logZ_ub_hat = true :=
    Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite
      lse_ub C_hat FloatFormat.isIEEE_binary64 hlse_ub_fin hfin_C hadd_ub_range
  rw [hsum_lb] at hlse_lb_err
  rw [hsum_ub] at hlse_ub_err
  have herr_lb := abs_toReal_add_logZ_const_sub_le lse_lb C_hat
    (Real.log (∑ k, (volume (Ico (a k) (b k))).toReal *
      binLower p σ (fun j => y j - m₀) s (a k) (b k)))
    (evidenceLogConst (Fintype.card ι) p)
    (lseFoldBound m u64 (2 * η64) δ_lb (B_lb + Real.log (m + 1 : ℝ))) δ_C
    hadd_lb_fin hlse_lb_err hC_err
  have herr_ub := abs_toReal_add_logZ_const_sub_le lse_ub C_hat
    (Real.log (∑ k, (volume (Ico (a k) (b k))).toReal *
      Real.exp (binUpper p σ (fun j => y j - m₀) s (a k) (b k))))
    (evidenceLogConst (Fintype.card ι) p)
    (lseFoldBound n u64 (2 * η64) δ_ub (B_ub + Real.log (n + 1 : ℝ))) δ_C
    hadd_ub_fin hlse_ub_err hC_err
  have hlb_step := (abs_le.mp herr_lb).2
  have hub_step := (abs_le.mp herr_ub).1
  exact ⟨hadd_lb_fin, hadd_ub_fin, by linarith, by linarith, hceqnc⟩

/-! ## Part 5: Concrete Non-Vacuity Witnesses -/

/-- Concrete binary64 `log_add_exp` non-vacuity witness on `a = +1`, `b = -1` (exercising both
`a > b` and `a < b` operand orderings via `(a, b)` and `(b, a)`), simultaneously instantiating:
1. `logAddExp_b64_finite_of_bound` (`FloatLib`'s direct `Model.logAddExp`) on `(a, b) = (+1, -1)`
   (`first > second`),
2. `logAddExpDecomposed_correctlyRounded_bound` (decomposed `max + logp1(exp(-|a-b|))` with
   `FloatLib`'s `CorrectlyRounded` kernels) on `(a, b) = (+1, -1)` (`first > second`), and
3. `logAddExpDecomposed_oneUlp_libm_bound` (explicit 1-ULP libm contract witness) on
   `(b, a) = (-1, +1)` (`first < second`). -/
theorem witness_b64_logAddExp :
    let a : B64 := Model.posOne FloatFormat.binary64
    let b : B64 := Model.negOne FloatFormat.binary64
    let budget : FloatLib.Floats.Certified.Budget := {}
    let expCR : B64 → B64 := fun x => Model.Transcendentals.CorrectlyRounded.exp x budget
    let log1pCR : B64 → B64 := fun y => Model.Transcendentals.CorrectlyRounded.logp1 y budget
    Model.isFinite (Model.logAddExp a b) = true ∧
    |Model.toReal (Model.logAddExp a b) - Real.log (Real.exp 1 + Real.exp (-1))| ≤
      (2 : ℝ) ^ (-53 : ℤ) * |Real.log (Real.exp 1 + Real.exp (-1))| + (2 : ℝ) ^ (-1074 : ℤ) ∧
    Model.isFinite (logAddExpDecomposed expCR log1pCR a b) = true ∧
    |Model.toReal (logAddExpDecomposed expCR log1pCR a b) -
        Real.log (Real.exp 1 + Real.exp (-1))| ≤
      u64 * |Real.log (Real.exp 1 + Real.exp (-1))| + 3 * u64 ∧
    Model.isFinite (logAddExpDecomposed expCR log1pCR b a) = true ∧
    |Model.toReal (logAddExpDecomposed expCR log1pCR b a) -
        Real.log (Real.exp (-1) + Real.exp 1)| ≤
      u64 * |Real.log (Real.exp (-1) + Real.exp 1)| + 5 * u64 := by
  intro a b budget expCR log1pCR
  have ha : Model.isFinite a = true := Model.isFinite_posOne FloatFormat.binary64
  have hb : Model.isFinite b = true := Model.isFinite_negOne FloatFormat.binary64
  have hra : Model.toReal a = 1 := Model.toReal_posOne FloatFormat.binary64
  have hrb : Model.toReal b = -1 := Model.toReal_negOne FloatFormat.binary64
  have hmax_ge : (10 : ℝ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    have h1 := posMaxFinite_binary64_ge
    have h2 : (10 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      calc (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by decide)
    exact h2.trans h1
  have hlog_abs : |Real.log (Real.exp 1 + Real.exp (-1))| ≤ 2 := by
    have hlow : 1 ≤ Real.log (Real.exp 1 + Real.exp (-1)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + Real.exp (-1)) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos (-1)])
    have hup : Real.log (Real.exp 1 + Real.exp (-1)) ≤ 1 + Real.log 2 := by
      have h := FloatLib.Numerics.logAddExp_le_max_add_log_two 1 (-1)
      have hm : max (1 : ℝ) (-1) = 1 := by norm_num
      simpa [FloatLib.Numerics.logAddExp, hm] using h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h1 := logAddExp_b64_finite_of_bound a b ha hb (by rw [hra, hrb]; linarith)
  rw [hra, hrb] at h1
  have hdiff_ab : |Model.toReal a - Model.toReal b| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hra, hrb]; norm_num; linarith
  have hsum_ab : |Real.log (Real.exp (Model.toReal a) + Real.exp (Model.toReal b))| + 3 * u64 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hra, hrb]
    have hu : 3 * u64 ≤ 1 := by linarith [u64_le_milli]
    linarith
  have h2 := logAddExpDecomposed_correctlyRounded_bound budget budget a b ha hb hdiff_ab hsum_ab
  rw [hra, hrb] at h2
  have hexp_1ulp : ExpNonposContract expCR (2 * u64) (2 * η64) := by
    obtain ⟨_, _, hs⟩ := correctlyRounded_exp_contract budget
    refine ⟨by linarith [u64_pos], by linarith [η64_nonneg], fun x hx hx0 => ?_⟩
    obtain ⟨hf, hnn, hbnd⟩ := hs x hx hx0
    exact ⟨hf, hnn, hbnd.trans (by
      have hu : 0 ≤ u64 := u64_pos.le
      have hη : 0 ≤ η64 := η64_nonneg
      nlinarith [Real.exp_pos (Model.toReal x)])⟩
  have hlog1p_1ulp : Log1pNonnegContract log1pCR (2 * u64) (2 * η64) := by
    obtain ⟨_, _, hs⟩ := correctlyRounded_logp1_contract budget
    refine ⟨by linarith [u64_pos], by linarith [η64_nonneg], fun y hy hy0 hy2 => ?_⟩
    obtain ⟨hf, hbnd⟩ := hs y hy hy0 hy2
    exact ⟨hf, hbnd.trans (by
      have hu : 0 ≤ u64 := u64_pos.le
      have hη : 0 ≤ η64 := η64_nonneg
      nlinarith [abs_nonneg (Real.log (1 + Model.toReal y))])⟩
  have hdiff_ba : |Model.toReal b - Model.toReal a| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hra, hrb]; norm_num; linarith
  have hsum_ba : |Real.log (Real.exp (Model.toReal b) + Real.exp (Model.toReal a))| + 5 * u64 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hra, hrb, add_comm (Real.exp (-1)) (Real.exp 1)]
    have hu : 5 * u64 ≤ 1 := by linarith [u64_le_milli]
    linarith
  have h3 := logAddExpDecomposed_oneUlp_libm_bound hexp_1ulp hlog1p_1ulp b a hb ha hdiff_ba hsum_ba
  rw [hra, hrb] at h3
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- Concrete 2-school rounded `log Z` enclosure non-vacuity witness bridging
`CollapsedCoreEvidence.witness_two_school_enclosure` (`J = 2`, `p = 1`, `m₀ = 0`, `s = 1`,
`σ = ![1, 2]`, `y = ![0, 1]`, 2-bin partition `[0, π / 4)` ∪ `[π / 4, π / 2)`):
rounds the exact log-bin terms and `evidenceLogConst 2 1` into IEEE binary64 via
`Model.roundReal`, accumulates them with binary64 `logSumExpFold` + `Model.add`, and proves
rigorous real-widened containment `[toReal logZ_lb_hat - Δ_lb_tot, toReal logZ_ub_hat + Δ_ub_tot]`
of `Real.log (centeredFullEvidence 1 0 1 σ y)`
(`= Real.log (nonCenteredFullEvidence 1 0 1 σ y)`). -/
theorem witness_two_school_rounded_logZ_enclosure :
    let σ : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![0, 1]
    let a : Fin 2 → ℝ := ![0, Real.pi / 4]
    let b : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 2]
    let w : Fin 2 → ℝ := fun k => (volume (Ico (a k) (b k))).toReal
    let L : Fin 2 → ℝ := fun k => binLower 1 σ y 1 (a k) (b k)
    let U : Fin 2 → ℝ := fun k => Real.exp (binUpper 1 σ y 1 (a k) (b k))
    let xs_lb : Fin 1 → ℝ := fun _ => Real.log (w 0 * L 0)
    let xs_ub : Fin 2 → ℝ := fun j => Real.log (w j * U j)
    let xf_lb : Fin 1 → B64 := fun i => Model.roundReal FloatFormat.binary64 .nearest (xs_lb i) false
    let xf_ub : Fin 2 → B64 := fun j => Model.roundReal FloatFormat.binary64 .nearest (xs_ub j) false
    let C_hat : B64 := Model.roundReal FloatFormat.binary64 .nearest (evidenceLogConst 2 1) false
    let lse_lb : B64 := logSumExpFold (fun x y => Model.logAddExp x y) xf_lb
    let lse_ub : B64 := logSumExpFold (fun x y => Model.logAddExp x y) xf_ub
    let logZ_lb_hat : B64 := Model.add lse_lb C_hat
    let logZ_ub_hat : B64 := Model.add lse_ub C_hat
    let δ : ℝ := u64 * 100 + η64
    let Δ_lb_tot : ℝ :=
      lseFoldBound 0 u64 (2 * η64) δ (100 + Real.log 1) +
        δ + u64 * |Model.toReal lse_lb + Model.toReal C_hat|
    let Δ_ub_tot : ℝ :=
      lseFoldBound 1 u64 (2 * η64) δ (100 + Real.log 2) +
        δ + u64 * |Model.toReal lse_ub + Model.toReal C_hat|
    Model.isFinite logZ_lb_hat = true ∧
    Model.isFinite logZ_ub_hat = true ∧
    Model.toReal logZ_lb_hat - Δ_lb_tot ≤ Real.log (centeredFullEvidence 1 0 1 σ y) ∧
    Real.log (centeredFullEvidence 1 0 1 σ y) ≤ Model.toReal logZ_ub_hat + Δ_ub_tot ∧
    Real.log (centeredFullEvidence 1 0 1 σ y) = Real.log (nonCenteredFullEvidence 1 0 1 σ y) := by
  intro σ y a b w L U xs_lb xs_ub xf_lb xf_ub C_hat lse_lb lse_ub logZ_lb_hat logZ_ub_hat
    δ Δ_lb_tot Δ_ub_tot
  have hσ : ∀ j : Fin 2, 0 < σ j := fun j => by fin_cases j <;> norm_num [σ]
  have ha : ∀ k : Fin 2, 0 ≤ a k := fun k => by
    fin_cases k
    · simp [a]
    · simp [a]; positivity
  have hb : ∀ k : Fin 2, b k ≤ Real.pi / 2 := fun k => by
    fin_cases k
    · simp [b]; linarith [Real.pi_pos]
    · simp [b]
  have hd : Pairwise (Function.onFun Disjoint (fun k => Ico (a k) (b k))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h2.1 h1.2
    · exact Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.1 h2.2
    · exact absurd rfl hij
  have hc : (⋃ k : Fin 2, Ico (a k) (b k)) = Ico 0 (Real.pi / 2) := by
    ext u
    simp only [mem_iUnion, Fin.exists_fin_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 4).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hu : u < Real.pi / 4
      · exact Or.inl ⟨h1, hu⟩
      · exact Or.inr ⟨not_lt.mp hu, h2⟩
  have hw0 : w 0 = Real.pi / 4 := by
    simp [w, a, b, Real.volume_Ico, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
  have hw1 : w 1 = Real.pi / 4 := by
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp [w, a, b, Real.volume_Ico, hsub,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
  have hlt0 : b 0 < Real.pi / 2 := by simp [b]; linarith [Real.pi_pos]
  have hnot1 : ¬ b 1 < Real.pi / 2 := by simp [b]
  have hL0_pos : 0 < L 0 := by
    simp only [L, binLower, ite_eq_left hlt0]
    exact Real.exp_pos _
  have hL1_eq : L 1 = 0 := by simp only [L, binLower, ite_eq_right hnot1]
  have hw0_pos : 0 < w 0 := by rw [hw0]; positivity
  have hw1_pos : 0 < w 1 := by rw [hw1]; positivity
  have hU_pos : ∀ j : Fin 2, 0 < U j := fun _ => Real.exp_pos _
  have hy_sub : (fun j : Fin 2 => y j - 0) = y := by funext j; ring
  have hsum_lb :
      ∑ i : Fin 1, Real.exp (xs_lb i) =
        ∑ k : Fin 2, (volume (Ico (a k) (b k))).toReal *
          binLower 1 σ (fun j => y j - 0) 1 (a k) (b k) := by
    simp only [hy_sub, Fin.sum_univ_one, Fin.sum_univ_two, xs_lb]
    change Real.exp (Real.log (w 0 * L 0)) = w 0 * L 0 + w 1 * L 1
    rw [Real.exp_log (mul_pos hw0_pos hL0_pos), hL1_eq, mul_zero, add_zero]
  have hsum_ub :
      ∑ j : Fin 2, Real.exp (xs_ub j) =
        ∑ k : Fin 2, (volume (Ico (a k) (b k))).toReal *
          Real.exp (binUpper 1 σ (fun j => y j - 0) 1 (a k) (b k)) := by
    simp only [hy_sub, xs_ub]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Real.exp_log (mul_pos (by fin_cases j <;> assumption) (hU_pos j))
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hlog_pi4 : |Real.log (Real.pi / 4)| ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.pi / 4 := by linarith
    have h2 : Real.pi / 4 ≤ 1 := by linarith
    have hlo : -Real.log 2 ≤ Real.log (Real.pi / 4) := by
      have := Real.log_le_log (by norm_num) h1
      rwa [one_div, Real.log_inv] at this
    have hhi : Real.log (Real.pi / 4) ≤ 0 := Real.log_nonpos (by positivity) h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [abs_of_nonpos hhi]
    linarith
  have hvar_pi4 : variance 1 (Real.pi / 4) = 1 := by simp [variance, Real.tan_pi_div_four]
  have hlog_le_self : ∀ {z : ℝ}, 1 ≤ z → Real.log z ≤ z := fun {z} hz => by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < z)]
  have hσ0 : σ 0 = 1 := by simp [σ]
  have hσ1 : σ 1 = 2 := by simp [σ]
  have hy0 : y 0 = 0 := by simp [y]
  have hy1 : y 1 = 1 := by simp [y]
  have hfall_bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → -10 ≤ falling σ t ∧ falling σ t ≤ 0 := by
    intro t ht0 ht1
    have hfall_eq : falling σ t = -(1 / 2) * (Real.log (1 ^ 2 + t) + Real.log (2 ^ 2 + t)) := by
      unfold falling
      rw [Fin.sum_univ_two, hσ0, hσ1]
    rw [hfall_eq]
    have h1_ge : (1 : ℝ) ≤ 1 ^ 2 + t := by nlinarith
    have h2_ge : (1 : ℝ) ≤ 2 ^ 2 + t := by nlinarith
    have hl1_nn : 0 ≤ Real.log (1 ^ 2 + t) := Real.log_nonneg h1_ge
    have hl2_nn : 0 ≤ Real.log (2 ^ 2 + t) := Real.log_nonneg h2_ge
    have hl1_le : Real.log (1 ^ 2 + t) ≤ 2 := (hlog_le_self h1_ge).trans (by nlinarith)
    have hl2_le : Real.log (2 ^ 2 + t) ≤ 5 := (hlog_le_self h2_ge).trans (by nlinarith)
    have hsum_nn : 0 ≤ Real.log (1 ^ 2 + t) + Real.log (2 ^ 2 + t) := by linarith
    have hsum_le : Real.log (1 ^ 2 + t) + Real.log (2 ^ 2 + t) ≤ 7 := by linarith
    constructor
    · have := mul_le_mul_of_nonpos_left hsum_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      linarith
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hsum_nn
  have hrise_bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → -10 ≤ rising 1 σ y t ∧ rising 1 σ y t ≤ 0 := by
    intro t ht0 ht1
    unfold rising
    have hP_ge : (1 : ℝ) ≤ precision 1 σ t := by
      have hP_eq : precision 1 σ t = 1 + ((1 ^ 2 + t)⁻¹ + (2 ^ 2 + t)⁻¹) := by
        unfold precision
        rw [Fin.sum_univ_two, hσ0, hσ1]
      rw [hP_eq]
      have h1 : 0 ≤ (1 ^ 2 + t)⁻¹ := by positivity
      have h2 : 0 ≤ (2 ^ 2 + t)⁻¹ := by positivity
      linarith
    have hP_le : precision 1 σ t ≤ 3 := by
      have hP_eq : precision 1 σ t = 1 + ((1 ^ 2 + t)⁻¹ + (2 ^ 2 + t)⁻¹) := by
        unfold precision
        rw [Fin.sum_univ_two, hσ0, hσ1]
      rw [hP_eq]
      have h1 : (1 ^ 2 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h2 : (2 ^ 2 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      linarith
    have hres_nn : 0 ≤ Cascade.Transforms.CollapsedCore.residual 1 σ y t := by
      unfold Cascade.Transforms.CollapsedCore.residual loss
      exact add_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ => by have := hσ j; positivity)
    have hres_le : Cascade.Transforms.CollapsedCore.residual 1 σ y t ≤ 1 := by
      have hle0 : Cascade.Transforms.CollapsedCore.residual 1 σ y t ≤ loss 1 σ y t 0 := by
        have hsq := loss_complete_square 1 σ y zero_lt_one hσ ht0 0
        have hP_pos : 0 < precision 1 σ t := by linarith
        nlinarith [sq_nonneg (0 - mode 1 σ y t)]
      have hloss0 : loss 1 σ y t 0 ≤ 1 := by
        have hl0_eq : loss 1 σ y t 0 =
            1 * 0 ^ 2 + ((1 ^ 2 + t)⁻¹ * (0 - 0) ^ 2 + (2 ^ 2 + t)⁻¹ * (1 - 0) ^ 2) := by
          unfold loss
          rw [Fin.sum_univ_two, hσ0, hσ1, hy0, hy1]
        rw [hl0_eq]
        have h2 : (2 ^ 2 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        linarith
      exact hle0.trans hloss0
    have hlP_nn : 0 ≤ Real.log (precision 1 σ t) := Real.log_nonneg hP_ge
    have hlP_le : Real.log (precision 1 σ t) ≤ 3 := (hlog_le_self hP_ge).trans hP_le
    constructor <;> linarith
  have hB_lb : ∀ i : Fin 1, |xs_lb i| ≤ 100 := by
    intro i
    fin_cases i
    change |Real.log (w 0 * L 0)| ≤ 100
    rw [hw0, Real.log_mul (by positivity) hL0_pos.ne']
    simp only [L, binLower, ite_eq_left hlt0, Real.log_exp, a, b, Matrix.cons_val_zero]
    have hv0 : variance 1 0 = 0 := by simp [variance]
    rw [hv0, hvar_pi4]
    have hr0 := hrise_bound (t := 0) le_rfl (by norm_num)
    have hf1 := hfall_bound (t := 1) (by norm_num) le_rfl
    have htri := abs_add_le (Real.log (Real.pi / 4)) (rising 1 σ y 0 + falling σ 1)
    have h2 : |rising 1 σ y 0 + falling σ 1| ≤ 20 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hB_ub : ∀ j : Fin 2, |xs_ub j| ≤ 100 := by
    intro j
    fin_cases j
    · change |Real.log (w 0 * U 0)| ≤ 100
      rw [hw0, Real.log_mul (by positivity) (hU_pos 0).ne']
      have hU0_eq : Real.log (U 0) = rising 1 σ y (variance 1 (Real.pi / 4)) + falling σ (variance 1 0) := by
        have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
        simp only [U, binUpper, Real.log_exp, a, b, Matrix.cons_val_zero, hpi4_lt, ↓reduceIte]
      rw [hU0_eq]
      have hv0 : variance 1 0 = 0 := by simp [variance]
      rw [hv0, hvar_pi4]
      have hr1 := hrise_bound (t := 1) (by norm_num) le_rfl
      have hf0 := hfall_bound (t := 0) le_rfl (by norm_num)
      have htri := abs_add_le (Real.log (Real.pi / 4)) (rising 1 σ y 1 + falling σ 0)
      have h2 : |rising 1 σ y 1 + falling σ 0| ≤ 20 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · change |Real.log (w 1 * U 1)| ≤ 100
      rw [hw1, Real.log_mul (by positivity) (hU_pos 1).ne']
      have hU1_eq : Real.log (U 1) = -(1 / 2) * Real.log 1 + falling σ (variance 1 (Real.pi / 4)) := by
        simp only [U, binUpper, ite_eq_right hnot1, Real.log_exp, a, Matrix.cons_val_one,
          Matrix.cons_val_zero]
      rw [hU1_eq, Real.log_one, hvar_pi4]
      have hf1 := hfall_bound (t := 1) (by norm_num) le_rfl
      have htri := abs_add_le (Real.log (Real.pi / 4)) (-(1 / 2) * 0 + falling σ 1)
      have h2 : |-(1 / 2) * 0 + falling σ 1| ≤ 10 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hC_abs : |evidenceLogConst 2 1| ≤ 100 := by
    unfold evidenceLogConst
    simp only [Real.log_one, mul_zero, add_zero]
    have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith
    have hl2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi_ge
    have hl2pi_le : Real.log (2 * Real.pi) ≤ 8 := (hlog_le_self h2pi_ge).trans (by linarith)
    have h2ov_ge : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    have h2ov_le : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith
    have hl2ov_hi : Real.log (2 / Real.pi) ≤ 0 := Real.log_nonpos (by positivity) h2ov_le
    have hl2ov_lo : -1 ≤ Real.log (2 / Real.pi) := by
      have h1 := Real.log_le_log (by norm_num) h2ov_ge
      rw [one_div, Real.log_inv] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmax_ge : (1000 : ℝ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    have h1 := posMaxFinite_binary64_ge
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by decide)
    exact h2.trans h1
  have hround_prop : ∀ {x : ℝ}, |x| ≤ 100 →
      Model.isFinite (Model.roundReal FloatFormat.binary64 .nearest x false) = true ∧
      |Model.toReal (Model.roundReal FloatFormat.binary64 .nearest x false) - x| ≤ δ := by
    intro x hx
    have hxr : |x| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by linarith
    obtain ⟨hf, htr⟩ :=
      Model.roundReal_finite_roundAt (fmt := FloatFormat.binary64) .nearest hxr false
    refine ⟨hf, ?_⟩
    rw [htr]
    have herr := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64 x
    rw [unitRoundoffAt_binary64, underflowErrorAt_binary64] at herr
    have hu_nn : 0 ≤ u64 := u64_pos.le
    have hmul : u64 * |x| ≤ u64 * 100 := mul_le_mul_of_nonneg_left hx hu_nn
    dsimp only [δ]
    linarith
  have hfin_lb : ∀ i : Fin 1, Model.isFinite (xf_lb i) = true := fun i => (hround_prop (hB_lb i)).1
  have hin_lb : ∀ i : Fin 1, |Model.toReal (xf_lb i) - xs_lb i| ≤ δ :=
    fun i => (hround_prop (hB_lb i)).2
  have hfin_ub : ∀ j : Fin 2, Model.isFinite (xf_ub j) = true := fun j => (hround_prop (hB_ub j)).1
  have hin_ub : ∀ j : Fin 2, |Model.toReal (xf_ub j) - xs_ub j| ≤ δ :=
    fun j => (hround_prop (hB_ub j)).2
  have hfin_C : Model.isFinite C_hat = true := (hround_prop hC_abs).1
  have hC_err : |Model.toReal C_hat - evidenceLogConst (Fintype.card (Fin 2)) 1| ≤ δ := by
    simpa [Fintype.card_fin] using (hround_prop hC_abs).2
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith [u64_pos, η64_nonneg]
  have hu_milli : u64 ≤ 1 / 1000 := u64_le_milli
  have h2η_milli : 2 * η64 ≤ 1 / 1000 := two_mul_η64_le_milli
  have hη_nn : 0 ≤ η64 := η64_nonneg
  have hδ_small : δ ≤ 1 := by dsimp only [δ]; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrange_lb :
      (100 + Real.log (0 + 1 : ℝ)) +
          lseFoldBound 0 u64 (2 * η64) δ (100 + Real.log (0 + 1 : ℝ)) + 1 ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    simp only [zero_add, Real.log_one, add_zero, lseFoldBound, pow_zero, one_mul, Nat.cast_zero,
      zero_mul]
    linarith
  have hlse_ub_bnd_small : lseFoldBound 1 u64 (2 * η64) δ (100 + Real.log 2) ≤ 2 := by
    unfold lseFoldBound
    simp only [pow_one, Nat.cast_one, one_mul]
    have hu_nn : 0 ≤ u64 := u64_pos.le
    have hmul : u64 * (100 + Real.log 2) ≤ (1 / 1000 : ℝ) * 101 := by nlinarith
    have hinner : δ + (u64 * (100 + Real.log 2) + 2 * η64) ≤ 1.2 := by linarith
    have hinner_nn : 0 ≤ δ + (u64 * (100 + Real.log 2) + 2 * η64) := by
      have : 0 ≤ u64 * (100 + Real.log 2) := mul_nonneg hu_nn (by linarith)
      linarith
    have hprod : (1 + u64) * (δ + (u64 * (100 + Real.log 2) + 2 * η64)) ≤ (1 + 1 / 1000) * 1.2 :=
      mul_le_mul (by linarith) hinner hinner_nn (by norm_num)
    linarith
  have hrange_ub :
      (100 + Real.log (1 + 1 : ℝ)) +
          lseFoldBound 1 u64 (2 * η64) δ (100 + Real.log (1 + 1 : ℝ)) + 1 ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [one_add_one_eq_two]
    linarith
  have hC_hat_abs : |Model.toReal C_hat| ≤ 101 := by
    have h1 := abs_sub_abs_le_abs_sub (Model.toReal C_hat) (evidenceLogConst 2 1)
    have h2 : |Model.toReal C_hat - evidenceLogConst 2 1| ≤ δ := (hround_prop hC_abs).2
    linarith
  have hadd_lb_range :
      |Model.toReal lse_lb + Model.toReal C_hat| ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    have hlse_abs : |Model.toReal lse_lb| ≤ 101 := by
      have h1 := abs_sub_abs_le_abs_sub (Model.toReal (xf_lb 0)) (xs_lb 0)
      have h2 := hin_lb 0
      have h3 := hB_lb 0
      change |Model.toReal (xf_lb 0)| ≤ 101
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hadd_ub_range :
      |Model.toReal lse_ub + Model.toReal C_hat| ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    obtain ⟨_, hlse_ub_err⟩ := logSumExpFold_modelLogAddExp_bound xs_ub xf_ub hδ_nn (by norm_num)
      hfin_ub hB_ub hin_ub (by simpa [Nat.cast_one] using hrange_ub)
    have hex_ub_abs : |Real.log (∑ j : Fin 2, Real.exp (xs_ub j))| ≤ 100 + Real.log 2 := by
      have h := abs_logSumExpExact_le xs_ub hB_ub
      simpa [logSumExpExact, Nat.cast_one, one_add_one_eq_two] using h
    have hlse_abs : |Model.toReal lse_ub| ≤ 103 := by
      have h1 := abs_sub_abs_le_abs_sub (Model.toReal lse_ub)
        (Real.log (∑ j : Fin 2, Real.exp (xs_ub j)))
      have h2 : |Model.toReal lse_ub - Real.log (∑ j : Fin 2, Real.exp (xs_ub j))| ≤
          lseFoldBound 1 u64 (2 * η64) δ (100 + Real.log 2) := by
        simpa [Nat.cast_one, one_add_one_eq_two] using hlse_ub_err
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hmain := collapsedCore_rounded_logZ_enclosure_sound (m := 0) (n := 1)
    1 0 1 σ y zero_lt_one hσ zero_lt_one a b ha hb hd hc
    xs_lb xs_ub hsum_lb hsum_ub xf_lb xf_ub C_hat
    hδ_nn hδ_nn (by norm_num) (by norm_num)
    hfin_lb hfin_ub hfin_C hB_lb hB_ub hin_lb hin_ub hC_err
    hrange_lb hrange_ub hadd_lb_range hadd_ub_range
  simpa only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two] using hmain

end Cascade.Certificates.FloatLibLogAddExp
