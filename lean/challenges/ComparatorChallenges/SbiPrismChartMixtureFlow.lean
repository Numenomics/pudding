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

/-!
Statement-only comparator challenge for `Sbi.Prism.ChartMixtureFlow`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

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

def slope (x : ℝ) := r.s^2 * (r.d₁ * x^2 + 2*r.s*x*(1-x) +
  r.d₀ * (1-x)^2) / (r.den x)^2

theorem s_pos : 0 < r.s := by
  sorry

theorem den_equiv (x : ℝ) : r.den x =
    r.s * (x^2 + (1-x)^2) + (r.d₀ + r.d₁)*x*(1-x) := by
  sorry

theorem den_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < r.den x := by
  sorry

theorem endpoints : r.R 0 = 0 ∧ r.R 1 = r.h := by
  sorry

theorem slope_endpoints : r.slope 0 = r.d₀ ∧ r.slope 1 = r.d₁ := by
  sorry

theorem slope_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < r.slope x := by
  sorry

theorem log_slope (hx : x ∈ Icc (0 : ℝ) 1) :
    log (r.slope x) = 2 * log r.s +
      log (r.d₁ * x^2 + 2*r.s*x*(1-x) + r.d₀ * (1-x)^2) - 2 * log (r.den x) := by
  sorry

theorem derivative (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt r.R (r.w * r.slope x) x := by
  sorry

theorem physical_derivative (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun z => r.R (z / r.w)) (r.slope x) (r.w * x) := by
  sorry

theorem slope_continuous : ContinuousOn r.slope (Icc 0 1) := by
  sorry

theorem bin_C1 : ContDiffOn ℝ 1 r.R (Icc 0 1) := by
  sorry

theorem strictMono : StrictMonoOn r.R (Icc 0 1) := by
  sorry

theorem range (hx : x ∈ Icc (0 : ℝ) 1) : r.R x ∈ Icc 0 r.h := by
  sorry

def a (t : ℝ) := r.s - r.d₀ + t * (r.d₀ + r.d₁ - 2*r.s)
def b (t : ℝ) := r.d₀ - t * (r.d₀ + r.d₁ - 2*r.s)
def c (t : ℝ) := -r.s * t
def disc (t : ℝ) := (r.b t)^2 - 4 * r.a t * r.c t
def rootDen (t : ℝ) := r.b t + √(r.disc t)
def rqsBinInv (y : ℝ) := 2 * (-r.c (y/r.h)) / r.rootDen (y/r.h)

theorem quadratic (hx : x ∈ Icc (0 : ℝ) 1) :
    r.R x = y ↔ r.a (y/r.h)*x^2 + r.b (y/r.h)*x + r.c (y/r.h) = 0 := by
  sorry

theorem fraction (hy : y ∈ Icc 0 r.h) : y/r.h ∈ Icc (0 : ℝ) 1 := by
  sorry

theorem disc_decomposition (t : ℝ) :
    r.disc t = (r.b t - 2*r.s*t)^2 + 4*r.s^2*t*(1-t) := by
  sorry

theorem disc_bound (ht : t ∈ Icc (0 : ℝ) 1) :
    (r.b t - 2*r.s*t)^2 ≤ r.disc t := by
  sorry

theorem disc_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ r.disc t := by
  sorry

theorem rootDen_bounds (ht : t ∈ Icc (0 : ℝ) 1) :
    r.c t ≤ 0 ∧ 2 * (-r.c t) ≤ r.rootDen t ∧ 0 < r.rootDen t := by
  sorry

theorem negative_b_root (hy : y ∈ Icc 0 r.h) (hb : r.b (y/r.h) < 0) :
    0 < r.a (y/r.h) ∧ r.rqsBinInv y =
      (-r.b (y/r.h) + √(r.disc (y/r.h))) / (2 * r.a (y/r.h)) := by
  sorry

theorem inverse_mem (hy : y ∈ Icc 0 r.h) : r.rqsBinInv y ∈ Icc (0 : ℝ) 1 := by
  sorry

theorem inverse_zero : r.rqsBinInv 0 = 0 := by
  sorry

theorem right_inverse (hy : y ∈ Icc 0 r.h) : r.R (r.rqsBinInv y) = y := by
  sorry

theorem left_inverse (hx : x ∈ Icc (0 : ℝ) 1) : r.rqsBinInv (r.R x) = x := by
  sorry

end Bin

def linearTails (B : ℝ) (f : ℝ → ℝ) (x : ℝ) := if x ∈ Icc (-B) B then f x else x

theorem linearTails_C1 {B : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (-B) B, HasDerivWithinAt f (d x) (Icc (-B) B) x)
    (hc : ContinuousOn d (Icc (-B) B))
    (hl : f (-B) = -B ∧ d (-B) = 1) (hr : f B = B ∧ d B = 1) :
    ContDiff ℝ 1 (linearTails B f) := by
  sorry

theorem tails_witness : ContDiff ℝ 1 (linearTails 1 id) := by
  sorry

theorem wrong_slope_counterexample : ¬ DifferentiableAt ℝ (linearTails 1 (fun _ => 1)) 1 := by
  sorry

def exampleBin : Bin := ⟨2, 3, 1, 3, by norm_num, by norm_num, one_pos, by norm_num⟩

theorem bin_witness : exampleBin.R (1/2) = 15/14 ∧
    exampleBin.rqsBinInv (exampleBin.R (1/2)) = 1/2 ∧
    exampleBin.R (exampleBin.rqsBinInv 2) = 2 := by
  sorry

theorem negative_b_witness :
    ∃ r : Bin, r.h ∈ Icc 0 r.h ∧ r.b (r.h/r.h) < 0 := by
  sorry

variable {K : ℕ}

def logSumExp (l : Fin K → ℝ) := log (∑ k, exp (l k))

theorem exp_logSumExp [NeZero K] (l : Fin K → ℝ) :
    exp (logSumExp l) = ∑ k, exp (l k) := by
  sorry

theorem logSumExp_shift [NeZero K] (l : Fin K → ℝ) (c : ℝ) :
    logSumExp (fun k => l k + c) = c + logSumExp l := by
  sorry

theorem gate_simplex [NeZero K] (l : Fin K → ℝ) :
    (∀ k, 0 < exp (l k - logSumExp l)) ∧ ∑ k, exp (l k - logSumExp l) = 1 := by
  sorry

def mix (w p : Fin K → ℝ) := ∑ k, w k * p k

theorem mix_positive {w p : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hp : ∀ k, 0 < p k) : 0 < mix w p := by
  sorry

theorem log_mixture {w p : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hp : ∀ k, 0 < p k) :
    logSumExp (fun k => log (w k) + log (p k)) = log (mix w p) := by
  sorry

theorem mixture_normalized {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : Fin K → ℝ} {f : Fin K → α → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1) (hf : ∀ k x, 0 ≤ f k x)
    (hn : ∀ k, ∫ x, f k x ∂μ = 1) :
    (∀ x, 0 ≤ mix w (fun k => f k x)) ∧ (∫ x, mix w (fun k => f k x) ∂μ) = 1 := by
  sorry

def shrinkCov (S : Matrix (Fin K) (Fin K) ℝ) (γ ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - γ) • S + γ • Matrix.diagonal (Matrix.diag S) + ε • (1 : Matrix (Fin K) (Fin K) ℝ)

theorem shrinkWeight_bounds (n K : ℕ) :
    0 ≤ ((K + 2 : ℝ) / (n + K + 2)) ∧ ((K + 2 : ℝ) / (n + K + 2)) ≤ 1 := by
  sorry

theorem shrinkCov_apply (S : Matrix (Fin K) (Fin K) ℝ) (γ ε : ℝ) (i j : Fin K) :
    shrinkCov S γ ε i j = if i = j then S i i + ε else (1 - γ) * S i j := by
  sorry

theorem shrinkCov_posDef {S : Matrix (Fin K) (Fin K) ℝ} {γ ε : ℝ}
    (hS : S.PosSemidef) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (shrinkCov S γ ε).PosDef := by
  sorry

theorem cholesky_det {A : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : A.IsLowerTriangular) (hd : ∀ j, A j j = exp (a j)) :
    A.det = ∏ j, exp (a j) ∧ (∏ j, exp (a j)) = exp (∑ j, a j) ∧ 0 < A.det := by
  sorry

def whiten (L : Matrix (Fin K) (Fin K) ℝ) (μ w : Fin K → ℝ) : Fin K → ℝ :=
  L⁻¹.mulVec (w - μ)

def unwhiten (L : Matrix (Fin K) (Fin K) ℝ) (μ u : Fin K → ℝ) : Fin K → ℝ :=
  μ + L.mulVec u

theorem whiten_unwhiten {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ u : Fin K → ℝ) :
    whiten L μ (unwhiten L μ u) = u := by
  sorry

theorem unwhiten_whiten {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ w : Fin K → ℝ) :
    unwhiten L μ (whiten L μ w) = w := by
  sorry

theorem whiten_bijective {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (μ : Fin K → ℝ) :
    Function.Bijective (whiten L μ) := by
  sorry

theorem whiten_unit_cov {L C : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) (hC : C = L * L.transpose) :
    L⁻¹ * C * L⁻¹.transpose = 1 := by
  sorry

theorem whiten_det {A : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : A.IsLowerTriangular) (hd : ∀ j, A j j = exp (a j)) :
    log A.det = ∑ j, a j ∧ log A.transpose.det = ∑ j, a j := by
  sorry

theorem whiten_inv_log_det {L : Matrix (Fin K) (Fin K) ℝ} (a : Fin K → ℝ)
    (ht : L.IsLowerTriangular) (hd : ∀ j, L j j = exp (a j)) :
    L⁻¹.det = (exp (∑ j, a j))⁻¹ ∧ 0 < L⁻¹.det ∧ log L⁻¹.det = -∑ j, a j := by
  sorry

theorem cholesky_witness :
    (shrinkCov (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 1).PosDef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular ∧
    (∀ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) j j = exp 0) ∧
    log (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.det = 0 := by
  sorry

end Prism.Flow
