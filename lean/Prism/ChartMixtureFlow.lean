module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-! # P2. Gregory–Delbourgo bins, identity tails and finite chart mixtures. -/

@[expose] public section
noncomputable section
namespace Prism.Flow
open Real Set MeasureTheory

structure Bin where
  w : ℝ
  h : ℝ
  d₀ : ℝ
  d₁ : ℝ
  hw : 0 < w
  hh : 0 < h
  hd₀ : 0 < d₀
  hd₁ : 0 < d₁

namespace Bin
variable (r : Bin) {x y t : ℝ}

def s := r.h / r.w

def den (x : ℝ) := r.s + (r.d₀ + r.d₁ - 2*r.s) * x * (1-x)

def R (x : ℝ) := r.h * (r.s * x^2 + r.d₀ * x * (1-x)) / r.den x

/-- Derivative with respect to the physical bin offset, evaluated at fraction x. -/
def slope (x : ℝ) := r.s^2 * (r.d₁ * x^2 + 2*r.s*x*(1-x) +
  r.d₀ * (1-x)^2) / (r.den x)^2

theorem s_pos : 0 < r.s := div_pos r.hh r.hw

theorem den_equiv (x : ℝ) : r.den x =
    r.s * (x^2 + (1-x)^2) + (r.d₀ + r.d₁)*x*(1-x) := by
  unfold den; ring

theorem den_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < r.den x := by
  have hp : 0 < x^2 + (1-x)^2 := by nlinarith [sq_nonneg (2*x-1)]
  rw [den_equiv]
  exact add_pos_of_pos_of_nonneg (mul_pos r.s_pos hp)
    (mul_nonneg (mul_nonneg (add_pos r.hd₀ r.hd₁).le hx.1) (sub_nonneg.mpr hx.2))

theorem endpoints : r.R 0 = 0 ∧ r.R 1 = r.h := by
  simp [R, den, r.s_pos.ne']

theorem slope_endpoints : r.slope 0 = r.d₀ ∧ r.slope 1 = r.d₁ := by
  simp [slope, den, r.s_pos.ne']

theorem slope_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < r.slope x := by
  have hx' := sub_nonneg.mpr hx.2
  have hmid := mul_nonneg (mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 2)
    r.s_pos).le hx.1) hx'
  refine div_pos (mul_pos (sq_pos_of_pos r.s_pos) ?_) (sq_pos_of_pos (r.den_pos hx))
  rcases hx.1.eq_or_lt with he | hp
  · subst x; simpa using r.hd₀
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos r.hd₁ (sq_pos_of_pos hp)) hmid)
      (mul_nonneg r.hd₀.le (sq_nonneg _))

theorem log_slope (hx : x ∈ Icc (0 : ℝ) 1) :
    log (r.slope x) = 2 * log r.s +
      log (r.d₁ * x^2 + 2*r.s*x*(1-x) + r.d₀ * (1-x)^2) - 2 * log (r.den x) := by
  have hn := (lt_div_iff₀ (sq_pos_of_pos (r.den_pos hx))).mp (r.slope_pos hx)
  rw [zero_mul] at hn
  have hp := pos_of_mul_pos_right hn (sq_nonneg r.s)
  rw [slope, log_div hn.ne' (sq_pos_of_pos (r.den_pos hx)).ne',
    log_mul (sq_pos_of_pos r.s_pos).ne' hp.ne', log_pow, log_pow, Nat.cast_ofNat]

/-- The factor w appears because R takes a fraction as its input. -/
theorem derivative (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt r.R (r.w * r.slope x) x := by
  have hi := hasDerivAt_id' x
  have hn := (((hi.pow 2).const_mul r.s).add
    ((hi.const_mul r.d₀).mul (hi.const_sub 1))).const_mul r.h
  have hd := (((hi.const_mul (r.d₀ + r.d₁ - 2*r.s)).mul (hi.const_sub 1))).const_add r.s
  convert hn.fun_div hd (r.den_pos hx).ne' using 1
  · rfl
  · simp only [slope, den, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    rw [show r.h = r.w * r.s from (mul_div_cancel₀ _ r.hw.ne').symm]
    ring

theorem physical_derivative (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun z => r.R (z / r.w)) (r.slope x) (r.w * x) := by
  have he : r.w * x / r.w = x := mul_div_cancel_left₀ x r.hw.ne'
  have hd := (r.derivative hx).comp_of_eq (r.w * x)
    ((hasDerivAt_id' (r.w * x)).div_const r.w) he.symm
  rw [← mul_div_assoc, mul_one, mul_div_cancel_left₀ _ r.hw.ne'] at hd
  exact hd

theorem slope_continuous : ContinuousOn r.slope (Icc 0 1) := by
  unfold slope den
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => (sq_pos_of_pos (r.den_pos hx)).ne'

theorem bin_C1 : ContDiffOn ℝ 1 r.R (Icc 0 1) := by
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  refine (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun _ hx => (r.derivative hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact (continuousOn_const.mul r.slope_continuous).congr fun x hx =>
    (r.derivative hx).hasDerivWithinAt.derivWithin (hu x hx)

theorem strictMono : StrictMonoOn r.R (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (r.derivative hx).continuousAt.continuousWithinAt) fun x hx => ?_
  have h := interior_subset hx
  rw [(r.derivative h).deriv]
  exact mul_pos r.hw (r.slope_pos h)

theorem range (hx : x ∈ Icc (0 : ℝ) 1) : r.R x ∈ Icc 0 r.h := by
  have h := r.strictMono.monotoneOn
  exact ⟨r.endpoints.1.symm.trans_le (h (left_mem_Icc.mpr zero_le_one) hx hx.1),
    (h hx (right_mem_Icc.mpr zero_le_one) hx.2).trans_eq r.endpoints.2⟩

/-! Inverse coefficients after division by the bin height. -/
def a (t : ℝ) := r.s - r.d₀ + t * (r.d₀ + r.d₁ - 2*r.s)
def b (t : ℝ) := r.d₀ - t * (r.d₀ + r.d₁ - 2*r.s)
def c (t : ℝ) := -r.s * t
def disc (t : ℝ) := (r.b t)^2 - 4 * r.a t * r.c t
def rootDen (t : ℝ) := r.b t + √(r.disc t)
def rqsBinInv (y : ℝ) := 2 * (-r.c (y/r.h)) / r.rootDen (y/r.h)

theorem quadratic (hx : x ∈ Icc (0 : ℝ) 1) :
    r.R x = y ↔ r.a (y/r.h)*x^2 + r.b (y/r.h)*x + r.c (y/r.h) = 0 := by
  rw [R, div_eq_iff (r.den_pos hx).ne', ← sub_eq_zero]
  have he : r.h * (r.s * x^2 + r.d₀ * x * (1-x)) - y * r.den x =
      r.h * (r.a (y/r.h)*x^2 + r.b (y/r.h)*x + r.c (y/r.h)) := by
    have := r.hh
    unfold den a b c
    field_simp
    ring
  rw [he, mul_eq_zero, or_iff_right r.hh.ne']

theorem fraction (hy : y ∈ Icc 0 r.h) : y/r.h ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hy.1 r.hh.le, (div_le_one r.hh).mpr hy.2⟩

theorem disc_decomposition (t : ℝ) :
    r.disc t = (r.b t - 2*r.s*t)^2 + 4*r.s^2*t*(1-t) := by
  unfold disc a b c
  ring

theorem disc_bound (ht : t ∈ Icc (0 : ℝ) 1) :
    (r.b t - 2*r.s*t)^2 ≤ r.disc t := by
  rw [disc_decomposition]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) ht.1)
    (sub_nonneg.mpr ht.2))

theorem disc_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ r.disc t :=
  (sq_nonneg _).trans (r.disc_bound ht)

theorem rootDen_bounds (ht : t ∈ Icc (0 : ℝ) 1) :
    r.c t ≤ 0 ∧ 2 * (-r.c t) ≤ r.rootDen t ∧ 0 < r.rootDen t := by
  have hs := Real.sqrt_le_sqrt (r.disc_bound ht)
  rw [Real.sqrt_sq_eq_abs] at hs
  have hb := (neg_le_abs _).trans hs
  have he : 2 * (-r.c t) ≤ r.rootDen t := by unfold c rootDen; linarith
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.s_pos.le) ht.1, he, ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact add_pos_of_pos_of_nonneg (by simpa [b] using r.hd₀) (sqrt_nonneg _)
  · apply lt_of_lt_of_le _ he
    rw [c, neg_mul, neg_neg]
    exact mul_pos (by norm_num) (mul_pos r.s_pos h)

/-- The non-cancelling branch for b < 0 has a positive denominator and
agrees with the Müller expression. -/
theorem negative_b_root (hy : y ∈ Icc 0 r.h) (hb : r.b (y/r.h) < 0) :
    0 < r.a (y/r.h) ∧ r.rqsBinInv y =
      (-r.b (y/r.h) + √(r.disc (y/r.h))) / (2 * r.a (y/r.h)) := by
  have ha : 0 < r.a (y/r.h) := by
    have he : r.a (y/r.h) + r.b (y/r.h) = r.s := by unfold a b; ring
    linarith [r.s_pos]
  have ht := r.fraction hy
  refine ⟨ha, (div_eq_div_iff (r.rootDen_bounds ht).2.2.ne' (by positivity)).mpr ?_⟩
  have hsq := Real.sq_sqrt (r.disc_nonneg ht)
  unfold rootDen
  unfold disc at hsq ⊢
  linear_combination -hsq

theorem inverse_mem (hy : y ∈ Icc 0 r.h) : r.rqsBinInv y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hc, hb, hp⟩ := r.rootDen_bounds (r.fraction hy)
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hc)) hp.le,
    (div_le_one hp).mpr hb⟩

theorem inverse_zero : r.rqsBinInv 0 = 0 := by simp [rqsBinInv, c]

private lemma muller {a b c z : ℝ} (hz : z^2 = b^2 - 4*a*c) (hp : 0 < b + z) :
    a * (2 * -c / (b+z))^2 + b * (2 * -c / (b+z)) + c = 0 := by
  field_simp
  linear_combination c * hz

theorem right_inverse (hy : y ∈ Icc 0 r.h) : r.R (r.rqsBinInv y) = y := by
  have ht := r.fraction hy
  rw [r.quadratic (r.inverse_mem hy)]
  exact muller (Real.sq_sqrt (r.disc_nonneg ht)) (r.rootDen_bounds ht).2.2

theorem left_inverse (hx : x ∈ Icc (0 : ℝ) 1) : r.rqsBinInv (r.R x) = x :=
  r.strictMono.injOn (r.inverse_mem (r.range hx)) hx (r.right_inverse (r.range hx))

end Bin

def linearTails (B : ℝ) (f : ℝ → ℝ) (x : ℝ) := if x ∈ Icc (-B) B then f x else x

/-- Apply to the assembled spline on [-B,B]. Only one-sided derivatives are
required at the knots touching the tails. -/
theorem linearTails_C1 {B : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (-B) B, HasDerivWithinAt f (d x) (Icc (-B) B) x)
    (hc : ContinuousOn d (Icc (-B) B))
    (hl : f (-B) = -B ∧ d (-B) = 1) (hr : f B = B ∧ d B = 1) :
    ContDiff ℝ 1 (linearTails B f) := by
  let S := Icc (-B) B
  let T := (Ioo (-B) B)ᶜ
  let D := fun x => if x ∈ S then d x else 1
  have hU : S ∪ T = univ := eq_univ_of_forall fun x => by
    by_cases h : x ∈ Ioo (-B) B
    · exact Or.inl (Ioo_subset_Icc_self h)
    · exact Or.inr h
  have hs : EqOn (linearTails B f) f S := fun _ h => ite_eq_left h
  have ds : EqOn D d S := fun _ h => ite_eq_left h
  have hout (x : ℝ) (hx : x ∈ T) : linearTails B f x = x ∧ D x = 1 := by
    by_cases h : x ∈ S
    · rw [hs h, ds h]
      rcases h.1.eq_or_lt with he | h₁
      · rw [← he]; exact hl
      rcases h.2.eq_or_lt with he | h₂
      · rw [he]; exact hr
      exact False.elim (hx ⟨h₁, h₂⟩)
    · exact ⟨ite_eq_right h, ite_eq_right h⟩
  have hD (x : ℝ) : HasDerivAt (linearTails B f) (D x) x := by
    by_cases h : x ∈ S
    · have h₁ := (hd x h).congr_of_mem (fun _ ht => hs ht) h
      rw [← ds h] at h₁
      by_cases ht : x ∈ T
      · have h₂ : HasDerivWithinAt (linearTails B f) (D x) T x := by
          rw [(hout x ht).2]
          exact (hasDerivAt_id' x).hasDerivWithinAt.congr_of_mem
            (fun z hz => (hout z hz).1) ht
        have hu := h₁.union h₂
        rw [hU] at hu
        exact hasDerivWithinAt_univ.mp hu
      · exact h₁.hasDerivAt (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds (not_not.mp ht)) Ioo_subset_Icc_self)
    · rw [show D x = 1 from ite_eq_right h]
      exact (hasDerivAt_id' x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds h)
          (fun _ hz => ite_eq_right hz))
  have hct : ContinuousOn D T :=
    continuousOn_const.congr (fun x hx => (hout x hx).2)
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, ?_⟩
  rw [show deriv (linearTails B f) = D from funext fun x => (hD x).deriv,
    ← continuousOn_univ, ← hU]
  exact (hc.congr ds).union_of_isClosed hct isClosed_Icc isOpen_Ioo.isClosed_compl

theorem tails_witness : ContDiff ℝ 1 (linearTails 1 id) :=
  linearTails_C1 (d := fun _ => 1) (fun x _ => (hasDerivAt_id x).hasDerivWithinAt)
    continuousOn_const ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- A non-unit endpoint slope precludes a differentiable identity splice. -/
theorem wrong_slope_counterexample : ¬ DifferentiableAt ℝ (linearTails 1 (fun _ => 1)) 1 := by
  intro h
  have hl : HasDerivWithinAt (linearTails 1 (fun _ => 1)) 0 (Icc (-1) 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_mem
      (fun _ hx => ite_eq_left hx) (by constructor <;> norm_num)
  have hr : HasDerivWithinAt (linearTails 1 (fun _ => 1)) 1 (Ici 1) 1 := by
    refine (hasDerivAt_id' (1 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
    intro x hx
    rcases (show 1 ≤ x from hx).eq_or_lt with rfl | hx
    · simp [linearTails]
    · simp [linearTails, not_le.mpr hx]
  have hu := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) 1
    (right_mem_Icc.mpr (by norm_num))
  have h₀ := (h.derivWithin hu).symm.trans (hl.derivWithin hu)
  have h₁ := (h.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
    (hr.derivWithin (uniqueDiffWithinAt_Ici 1))
  exact zero_ne_one (h₀.symm.trans h₁)

def exampleBin : Bin := ⟨2, 3, 1, 3, by norm_num, by norm_num, one_pos, by norm_num⟩

theorem bin_witness : exampleBin.R (1/2) = 15/14 ∧
    exampleBin.rqsBinInv (exampleBin.R (1/2)) = 1/2 ∧
    exampleBin.R (exampleBin.rqsBinInv 2) = 2 := by
  refine ⟨?_, exampleBin.left_inverse (by constructor <;> norm_num),
    exampleBin.right_inverse (by constructor <;> norm_num [exampleBin])⟩
  norm_num [exampleBin, Bin.R, Bin.s, Bin.den]

theorem negative_b_witness :
    ∃ r : Bin, r.h ∈ Icc 0 r.h ∧ r.b (r.h/r.h) < 0 := by
  refine ⟨⟨1, 1, 1, 3, one_pos, one_pos, one_pos, by norm_num⟩, ?_⟩
  norm_num [Bin.b, Bin.s]

variable {K : ℕ}

def logSumExp (l : Fin K → ℝ) := log (∑ k, exp (l k))

theorem exp_logSumExp [NeZero K] (l : Fin K → ℝ) :
    exp (logSumExp l) = ∑ k, exp (l k) :=
  exp_log (Finset.sum_pos (fun k _ => exp_pos (l k)) Finset.univ_nonempty)

theorem logSumExp_shift [NeZero K] (l : Fin K → ℝ) (c : ℝ) :
    logSumExp (fun k => l k + c) = c + logSumExp l := by
  apply exp_injective
  simp only [exp_logSumExp, exp_add, ← Finset.mul_sum, mul_comm]

theorem gate_simplex [NeZero K] (l : Fin K → ℝ) :
    (∀ k, 0 < exp (l k - logSumExp l)) ∧ ∑ k, exp (l k - logSumExp l) = 1 := by
  refine ⟨fun _ => exp_pos _, ?_⟩
  simp only [exp_sub, ← Finset.sum_div]
  rw [← exp_logSumExp l, div_self (exp_pos _).ne']

/-- At fixed conditioning data y, w and p are the gate and component values. -/
def mix (w p : Fin K → ℝ) := ∑ k, w k * p k

theorem mix_positive {w p : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hp : ∀ k, 0 < p k) : 0 < mix w p := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hp i).le)
    ⟨k, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hw k) (Ne.symm hk)) (hp k)⟩

theorem log_mixture {w p : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hp : ∀ k, 0 < p k) :
    logSumExp (fun k => log (w k) + log (p k)) = log (mix w p) := by
  simp only [logSumExp, exp_add, exp_log (hw _), exp_log (hp _), mix]

theorem mixture_normalized {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : Fin K → ℝ} {f : Fin K → α → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1) (hf : ∀ k x, 0 ≤ f k x)
    (hn : ∀ k, ∫ x, f k x ∂μ = 1) :
    (∀ x, 0 ≤ mix w (fun k => f k x)) ∧ (∫ x, mix w (fun k => f k x) ∂μ) = 1 := by
  refine ⟨fun x => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hf k x), ?_⟩
  have hi (k : Fin K) : Integrable (f k) μ :=
    Integrable.of_integral_ne_zero ((hn k).trans_ne one_ne_zero)
  unfold mix
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul (w k))]
  simpa only [integral_const_mul, hn, mul_one] using hs

/-- Train-split regularized shrinkage covariance `(1 - γ) S + γ diag(S) + ε I`. -/
def shrinkCov (S : Matrix (Fin K) (Fin K) ℝ) (γ ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - γ) • S + γ • Matrix.diagonal (Matrix.diag S) + ε • (1 : Matrix (Fin K) (Fin K) ℝ)

theorem shrinkWeight_bounds (n K : ℕ) :
    0 ≤ ((K + 2 : ℝ) / (n + K + 2)) ∧ ((K + 2 : ℝ) / (n + K + 2)) ≤ 1 := by
  have hden : (0 : ℝ) < n + K + 2 := by positivity
  refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem shrinkCov_apply (S : Matrix (Fin K) (Fin K) ℝ) (γ ε : ℝ) (i j : Fin K) :
    shrinkCov S γ ε i j = if i = j then S i i + ε else (1 - γ) * S i j := by
  unfold shrinkCov
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal, Matrix.diag]
    ring
  · simp [Matrix.diagonal, h]

theorem shrinkCov_posDef {S : Matrix (Fin K) (Fin K) ℝ} {γ ε : ℝ}
    (hS : S.PosSemidef) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (shrinkCov S γ ε).PosDef := by
  have h1 : ((1 - γ) • S).PosSemidef := hS.smul (sub_nonneg.mpr hγ₁)
  have h2 : (γ • Matrix.diagonal (Matrix.diag S)).PosSemidef :=
    (Matrix.PosSemidef.diagonal (fun _ => hS.diag_nonneg)).smul hγ₀
  have h3 : (ε • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef := Matrix.PosDef.one.smul hε
  exact Matrix.PosDef.posSemidef_add (h1.add h2) h3

theorem cholesky_det {A : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : A.IsLowerTriangular) (hd : ∀ j, A j j = exp (a j)) :
    A.det = ∏ j, exp (a j) ∧ (∏ j, exp (a j)) = exp (∑ j, a j) ∧ 0 < A.det := by
  rw [Matrix.det_of_isLowerTriangular A ht]
  simp only [hd, ← Real.exp_sum, exp_pos, and_self]

/-- Forward affine Cholesky whitening `u = L⁻¹ (w - μ)`. -/
def whiten (L : Matrix (Fin K) (Fin K) ℝ) (μ w : Fin K → ℝ) : Fin K → ℝ :=
  L⁻¹.mulVec (w - μ)

/-- Inverse affine Cholesky unwhitening `w = μ + L u`. -/
def unwhiten (L : Matrix (Fin K) (Fin K) ℝ) (μ u : Fin K → ℝ) : Fin K → ℝ :=
  μ + L.mulVec u

theorem whiten_unwhiten {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ u : Fin K → ℝ) :
    whiten L μ (unwhiten L μ u) = u := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr (cholesky_det a ht hd).2.2.ne'
  simp [whiten, unwhiten, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hu]

theorem unwhiten_whiten {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ w : Fin K → ℝ) :
    unwhiten L μ (whiten L μ w) = w := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr (cholesky_det a ht hd).2.2.ne'
  simp [whiten, unwhiten, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hu]

theorem whiten_bijective {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ : Fin K → ℝ) :
    Function.Bijective (whiten L μ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨unwhiten L μ, unwhiten_whiten a ht hd μ, whiten_unwhiten a ht hd μ⟩

theorem whiten_unit_cov {L C : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (hC : C = L * L.transpose) :
    L⁻¹ * C * L⁻¹.transpose = 1 := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr (cholesky_det a ht hd).2.2.ne'
  have hinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hu
  calc
    L⁻¹ * C * L⁻¹.transpose = (L⁻¹ * L) * (L.transpose * L⁻¹.transpose) := by
      rw [hC]
      simp only [Matrix.mul_assoc]
    _ = (L⁻¹ * L) * (L⁻¹ * L).transpose := by rw [Matrix.transpose_mul]
    _ = 1 := by simp [hinv]

theorem whiten_det {A : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : A.IsLowerTriangular) (hd : ∀ j, A j j = exp (a j)) :
    log A.det = ∑ j, a j ∧ log A.transpose.det = ∑ j, a j := by
  obtain ⟨he, hp, _⟩ := cholesky_det a ht hd
  rw [Matrix.det_transpose, he, hp, log_exp]
  exact ⟨rfl, rfl⟩

theorem whiten_inv_log_det {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) :
    L⁻¹.det = (exp (∑ j, a j))⁻¹ ∧ 0 < L⁻¹.det ∧ log L⁻¹.det = -∑ j, a j := by
  obtain ⟨he, hp, hpos⟩ := cholesky_det a ht hd
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hmul : L.det * L⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv L hu, Matrix.det_one]
  have hdetL : L.det = exp (∑ j, a j) := he.trans hp
  rw [hdetL] at hmul
  have hinv : L⁻¹.det = (exp (∑ j, a j))⁻¹ := eq_inv_of_mul_eq_one_right hmul
  refine ⟨hinv, hinv ▸ inv_pos.mpr (exp_pos _), ?_⟩
  rw [hinv, log_inv, log_exp]

theorem cholesky_witness :
    (shrinkCov (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 1).PosDef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular ∧
    (∀ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) j j = exp 0) ∧
    log (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det = 0 :=
  ⟨shrinkCov_posDef Matrix.PosSemidef.zero (by norm_num) (by norm_num) zero_lt_one,
    Matrix.blockTriangular_one, by simp, by simp⟩

end Prism.Flow
