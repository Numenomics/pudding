import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
# Multivariate `LogQuad` Gaussian marginalization and `BlockDiag(k)` plate elimination

* `LogQuadMv K` — multivariate quadratic log-density `-(1/2) xᵀ P x + bᵀ x + c` on `Fin K → ℝ`.
* `LogQuadMv.marginalLogZOf` — closed-form marginal log-normalizer given Cholesky factor `L`
  with `P = L Lᵀ` and posterior mean `m` with `P m = b`.
* `sum_quadForm_eq_trace_outer` and `logQuadMv_group_prior_hoist` — shared prior calculations.
* `logQuadMv_complete_square` — completing the square for symmetric `P` and `P *ᵥ m = b`.
* `logQuadMv_lintegral_eq` / `logQuadMv_integral_eq` — exact `K`-dimensional Gaussian marginal
  integral proved via the linear change of variables `x = m + L⁻¹ᵀ z` and Haar determinant Jacobian.
* `mvGaussKernel` — measurable multivariate Gaussian conditional Markov kernel
  `θ ↦ Law(m θ + (Linv θ)ᵀ z)` for `z ~ N(0, I_K)`.
* `mvGaussBlockKernel` — product conditional Markov kernel on `Fin G → Fin K → ℝ`.
* `logQuad_blockDiag_mv_sound` — `SoundRewrite` eliminating an independent finite plate
  `Fin G → Fin K → ℝ` of correlated `K`-dimensional conditionally Gaussian varying-slope blocks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace NumenomicsPPL

/-! ## Multivariate `LogQuadMv` algebra -/

/-- Multivariate quadratic log-density `x ↦ -(1/2) (x ⬝ᵥ P *ᵥ x) + b ⬝ᵥ x + c` on `Fin K → ℝ`. -/
structure LogQuadMv (K : ℕ) where
  /-- Symmetric precision matrix `P`. -/
  P : Matrix (Fin K) (Fin K) ℝ
  /-- Natural linear parameter `b`. -/
  b : Fin K → ℝ
  /-- Constant offset `c`. -/
  c : ℝ

/-- Evaluates a `LogQuadMv K` quadratic form at `x : Fin K → ℝ`. -/
def LogQuadMv.eval {K : ℕ} (q : LogQuadMv K) (x : Fin K → ℝ) : ℝ :=
  -(1 / 2) * (x ⬝ᵥ q.P.mulVec x) + q.b ⬝ᵥ x + q.c

/-- Closed-form marginal log-normalizer `log ∫ exp(q.eval x) dx` given a factor `L` with
`q.P = L * Lᵀ`, `L.det ≠ 0`, and posterior mean `m` satisfying `q.P *ᵥ m = q.b`. -/
def LogQuadMv.marginalLogZOf {K : ℕ} (q : LogQuadMv K)
    (L : Matrix (Fin K) (Fin K) ℝ) (m : Fin K → ℝ) : ℝ :=
  (1 / 2) * (q.b ⬝ᵥ m) + (K : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log |L.det| + q.c

/-- Contract the sum of group outer products with the shared precision just once.
The trace identity does not require symmetry or invertibility. -/
theorem sum_quadForm_eq_trace_outer {G K : ℕ} (d : Fin G → Fin K → ℝ)
    (P : Matrix (Fin K) (Fin K) ℝ) :
    ∑ g, d g ⬝ᵥ P.mulVec (d g) =
      Matrix.trace (P * ∑ g, Matrix.vecMulVec (d g) (d g)) := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- Add a shared Gaussian prior to each group likelihood `(A g, b g, c g)`.
Here `L₀` factors the prior covariance, while `L g` factors the posterior precision
`P₀ + A g` and `m g` is the posterior mean. Collecting the constant terms is algebraic,
so it holds for any supplied factors and means. -/
theorem logQuadMv_group_prior_hoist {G K : ℕ} (μ : Fin K → ℝ)
    (P₀ L₀ : Matrix (Fin K) (Fin K) ℝ) (A : Fin G → Matrix (Fin K) (Fin K) ℝ)
    (b : Fin G → Fin K → ℝ) (c : Fin G → ℝ)
    (L : Fin G → Matrix (Fin K) (Fin K) ℝ) (m : Fin G → Fin K → ℝ) :
    ∑ g, (LogQuadMv.mk (P₀ + A g) (P₀.mulVec μ + b g)
      (c g - (1 / 2) * (μ ⬝ᵥ P₀.mulVec μ) - Real.log |L₀.det| -
        (K : ℝ) / 2 * Real.log (2 * Real.pi))).marginalLogZOf (L g) (m g) =
      -(G : ℝ) * ((1 / 2) * (μ ⬝ᵥ P₀.mulVec μ) + Real.log |L₀.det|) +
        ∑ g, ((1 / 2) * ((P₀.mulVec μ + b g) ⬝ᵥ m g) - Real.log |(L g).det| + c g) := by
  simp only [LogQuadMv.marginalLogZOf, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pointwise addition of two `LogQuadMv K` forms adds their natural parameters componentwise. -/
theorem logQuadMv_add {K : ℕ} (q₁ q₂ : LogQuadMv K) (x : Fin K → ℝ) :
    q₁.eval x + q₂.eval x =
      (LogQuadMv.mk (q₁.P + q₂.P) (q₁.b + q₂.b) (q₁.c + q₂.c)).eval x := by
  unfold LogQuadMv.eval
  rw [Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Completing the square for a symmetric `LogQuadMv K` with `q.P *ᵥ m = q.b`. -/
theorem logQuadMv_complete_square {K : ℕ} (q : LogQuadMv K)
    (hsymm : q.Pᵀ = q.P) (m : Fin K → ℝ) (hm : q.P.mulVec m = q.b) (x : Fin K → ℝ) :
    q.eval x =
      -(1 / 2) * ((x - m) ⬝ᵥ q.P.mulVec (x - m)) + ((1 / 2) * (q.b ⬝ᵥ m) + q.c) := by
  have hcross : m ⬝ᵥ q.P.mulVec x = x ⬝ᵥ q.P.mulVec m := by
    calc
      m ⬝ᵥ q.P.mulVec x = (m ᵥ* q.P) ⬝ᵥ x := Matrix.dotProduct_mulVec m q.P x
      _ = (m ᵥ* q.Pᵀ) ⬝ᵥ x := by rw [hsymm]
      _ = (q.P.mulVec m) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ q.P.mulVec m := dotProduct_comm _ _
  have hquad :
      (x - m) ⬝ᵥ q.P.mulVec (x - m) =
        x ⬝ᵥ q.P.mulVec x - 2 * (q.b ⬝ᵥ x) + q.b ⬝ᵥ m := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hm,
      dotProduct_comm x q.b, dotProduct_comm m q.b]
    ring
  unfold LogQuadMv.eval
  rw [hquad]
  ring

/-! ## Measurability helpers for matrix-vector affine maps -/

private lemma measurable_mulVec_const {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Measurable (fun z : Fin K → ℝ => A.mulVec z) := by
  refine measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun z : Fin K → ℝ => ∑ j : Fin K, A i j * z j)
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul (measurable_pi_apply j)

private lemma measurable_mat_mulVec_joint {Θ : Type*} [MeasurableSpace Θ] {K : ℕ}
    {m : Θ → Fin K → ℝ} {A : Θ → Matrix (Fin K) (Fin K) ℝ}
    (hm : Measurable m) (hA : ∀ i j, Measurable (fun θ => A θ i j)) :
    Measurable (fun p : Θ × (Fin K → ℝ) => m p.1 + (A p.1).mulVec p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hmi : Measurable (fun p : Θ × (Fin K → ℝ) => m p.1 i) :=
    (measurable_pi_apply i).comp (hm.comp measurable_fst)
  have hsum : Measurable (fun p : Θ × (Fin K → ℝ) => ∑ j : Fin K, A p.1 i j * p.2 j) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hAij : Measurable (fun p : Θ × (Fin K → ℝ) => A p.1 i j) :=
      (hA i j).comp measurable_fst
    have hzj : Measurable (fun p : Θ × (Fin K → ℝ) => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact hAij.mul hzj
  exact hmi.add hsum

lemma measurable_cholesky_mean {Θ : Type*} [MeasurableSpace Θ] {K : ℕ}
    {Linv : Θ → Matrix (Fin K) (Fin K) ℝ} {b : Θ → Fin K → ℝ}
    (hLinv : ∀ i j, Measurable (fun θ => Linv θ i j)) (hb : Measurable b) :
    Measurable (fun θ => (Linv θ)ᵀ.mulVec ((Linv θ).mulVec (b θ))) := by
  have hlb : ∀ j : Fin K, Measurable (fun θ => (Linv θ).mulVec (b θ) j) := fun j => by
    change Measurable (fun θ => ∑ r : Fin K, Linv θ j r * b θ r)
    exact Finset.measurable_sum _ fun r _ => (hLinv j r).mul ((measurable_pi_apply r).comp hb)
  refine measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun θ => ∑ j : Fin K, Linv θ j i * (Linv θ).mulVec (b θ) j)
  exact Finset.measurable_sum _ fun j _ => (hLinv j i).mul (hlb j)

private lemma measurable_dotProduct_pair {α : Type*} [MeasurableSpace α] {K : ℕ}
    {u v : α → Fin K → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u a ⬝ᵥ v a) := by
  change Measurable (fun a => ∑ i : Fin K, u a i * v a i)
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

private lemma measurable_mv_eval {Θ : Type*} [MeasurableSpace Θ] {K : ℕ}
    {P : Θ → Matrix (Fin K) (Fin K) ℝ} {b : Θ → Fin K → ℝ} {c : Θ → ℝ}
    (hP : ∀ i j, Measurable (fun θ => P θ i j)) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun p : Θ × (Fin K → ℝ) =>
      (LogQuadMv.mk (P p.1) (b p.1) (c p.1)).eval p.2) := by
  have hPx : Measurable (fun p : Θ × (Fin K → ℝ) => (P p.1).mulVec p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun p : Θ × (Fin K → ℝ) => ∑ j : Fin K, P p.1 i j * p.2 j)
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((hP i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have hquad := measurable_dotProduct_pair measurable_snd hPx
  have hlin := measurable_dotProduct_pair (hb.comp measurable_fst) measurable_snd
  unfold LogQuadMv.eval
  exact ((measurable_const.mul hquad).add hlin).add (hc.comp measurable_fst)

lemma measurable_det_fin {Θ : Type*} [MeasurableSpace Θ] {K : ℕ}
    {L : Θ → Matrix (Fin K) (Fin K) ℝ} (hL : ∀ i j, Measurable (fun θ => L θ i j)) :
    Measurable (fun θ => (L θ).det) := by
  have heq : (fun θ => (L θ).det) =
      fun θ => ∑ σ : Equiv.Perm (Fin K), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin K, L θ (σ i) i := by
    funext θ
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine measurable_const.mul ?_
  exact Finset.measurable_prod (Finset.univ : Finset (Fin K)) fun i _ => hL (σ i) i

/-! ## Standard multivariate Gaussian and Haar change of variables -/

/-- Standard isotropic `K`-dimensional Gaussian measure `N(0, I_K)` on `Fin K → ℝ`. -/
def stdMvGauss (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K => gaussianReal 0 1

instance instIsProbabilityMeasureStdMvGauss (K : ℕ) :
    IsProbabilityMeasure (stdMvGauss K) := by
  unfold stdMvGauss
  infer_instance

private lemma ofReal_gaussianPDFReal_zero_one (y : ℝ) :
    gaussianPDF 0 1 y =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)) := by
  rw [gaussianPDF, gaussianPDFReal]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    simp only [NNReal.coe_one, mul_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]
    congr 1
    ring
  rw [hsqrt, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _)]
  congr 2
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  ring

/-- `stdMvGauss K` has density `(2π)^(-K/2) exp(-(1/2) (z ⬝ᵥ z))` against Lebesgue measure. -/
private lemma lintegral_stdMvGauss_eq_volume :
    ∀ (K : ℕ) {f : (Fin K → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ z, f z ∂(stdMvGauss K) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2)) *
          ∫⁻ z, f z * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z)))
            ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))
  | 0, f, hf => by
    have h1 : stdMvGauss 0 = Measure.dirac Fin.elim0 := Measure.pi_of_empty _ _
    have h2 : Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) =
        Measure.dirac Fin.elim0 := Measure.pi_of_empty _ _
    rw [h1, h2, lintegral_dirac' _ hf]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hdot0 : ∀ z : Fin 0 → ℝ, z ⬝ᵥ z = 0 := fun _ => by simp [dotProduct]
    simp_rw [hdot0]
    rw [lintegral_dirac' Fin.elim0
      (f := fun z : Fin 0 → ℝ => f z * ENNReal.ofReal (Real.exp (-(1 / 2) * 0)))
      (hf.mul measurable_const)]
    simp
  | K + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0
    have hmp_g := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) => gaussianReal 0 1) 0).symm
    have hmp_v := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) => (volume : Measure ℝ)) 0).symm
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hpow :
        ENNReal.ofReal ((2 * Real.pi) ^ (-((K + 1 : ℕ) : ℝ) / 2)) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _),
        ← Real.rpow_add h2pi]
      congr 2
      push_cast
      ring
    have hLHS :
        ∫⁻ z, f z ∂(stdMvGauss (K + 1)) =
          ∫⁻ y : ℝ, ∫⁻ rest : Fin K → ℝ,
            f (e.symm (y, rest)) ∂(stdMvGauss K) ∂(gaussianReal 0 1) := by
      change ∫⁻ z, f z ∂(Measure.pi fun _ : Fin (K + 1) => gaussianReal 0 1) = _
      conv_lhs => rw [← hmp_g.map_eq]
      rw [lintegral_map hf e.symm.measurable,
        MeasureTheory.lintegral_prod (f := fun p => f (e.symm p))
          (hf.comp e.symm.measurable).aemeasurable]
      rfl
    have hinner : ∀ y : ℝ,
        ∫⁻ rest : Fin K → ℝ, f (e.symm (y, rest)) ∂(stdMvGauss K) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2)) *
            ∫⁻ rest : Fin K → ℝ,
              f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
              ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)) := fun y =>
      lintegral_stdMvGauss_eq_volume K ((hf.comp e.symm.measurable).comp measurable_prodMk_left)
    have hRHS_split :
        ∫⁻ z, f z * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z)))
          ∂(Measure.pi fun _ : Fin (K + 1) => (volume : Measure ℝ)) =
        ∫⁻ y : ℝ,
          ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)) *
            ∫⁻ rest : Fin K → ℝ,
              f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
              ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))
          ∂volume := by
      let gFn : (Fin (K + 1) → ℝ) → ℝ≥0∞ := fun z =>
        f z * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z)))
      have hgFn : Measurable gFn :=
        hf.mul (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_dotProduct_pair measurable_id measurable_id))))
      conv_lhs => rw [← hmp_v.map_eq]
      rw [lintegral_map hgFn e.symm.measurable,
        MeasureTheory.lintegral_prod (f := fun p => gFn (e.symm p))
          (hgFn.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y => ?_
      have hm_rest : Measurable (fun rest : Fin K → ℝ =>
          f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))) := by
        refine ((hf.comp e.symm.measurable).comp measurable_prodMk_left).mul ?_
        exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_dotProduct_pair measurable_id measurable_id)))
      rw [← lintegral_const_mul _ hm_rest]
      refine lintegral_congr fun rest => ?_
      have hdot :
          e.symm (y, rest) ⬝ᵥ e.symm (y, rest) = y ^ 2 + rest ⬝ᵥ rest := by
        change ∑ i : Fin (K + 1), e.symm (y, rest) i * e.symm (y, rest) i = _
        rw [Fin.sum_univ_succ]
        have h0 : e.symm (y, rest) 0 = y := by simp [e]
        have hsucc : ∀ i : Fin K, e.symm (y, rest) i.succ = rest i := fun i => by simp [e]
        simp_rw [h0, hsucc]
        change y * y + rest ⬝ᵥ rest = y ^ 2 + rest ⬝ᵥ rest
        ring
      change f (e.symm (y, rest)) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * (e.symm (y, rest) ⬝ᵥ e.symm (y, rest)))) = _
      rw [hdot, show -(1 / 2 : ℝ) * (y ^ 2 + rest ⬝ᵥ rest) =
          -(1 / 2) * y ^ 2 + -(1 / 2) * (rest ⬝ᵥ rest) by ring,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ring
    rw [hLHS, hpow, hRHS_split]
    simp_rw [hinner]
    have hm_outer : Measurable (fun y : ℝ =>
        ∫⁻ rest : Fin K → ℝ,
          f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
          ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))) := by
      have hjoint : Measurable (fun p : ℝ × (Fin K → ℝ) =>
          f (e.symm p) * ENNReal.ofReal (Real.exp (-(1 / 2) * (p.2 ⬝ᵥ p.2)))) :=
        (hf.comp e.symm.measurable).mul
          (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul
                (measurable_dotProduct_pair measurable_snd measurable_snd))))
      exact hjoint.lintegral_prod_right'
    rw [lintegral_const_mul _ hm_outer,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm_outer]
    simp_rw [Pi.mul_apply, ofReal_gaussianPDFReal_zero_one]
    have hmul_assoc : ∀ y : ℝ,
        ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)) *
            (∫⁻ rest : Fin K → ℝ,
              f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
              ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            (ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)) *
              ∫⁻ rest : Fin K → ℝ,
                f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
                ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))) := fun y => by
      ring
    simp_rw [hmul_assoc]
    have hm_prod : Measurable (fun y : ℝ =>
        ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)) *
          ∫⁻ rest : Fin K → ℝ,
            f (e.symm (y, rest)) * ENNReal.ofReal (Real.exp (-(1 / 2) * (rest ⬝ᵥ rest)))
            ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ))) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.pow_const 2)))).mul hm_outer
    rw [lintegral_const_mul (ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) hm_prod]
    ring

/-- Change of variables under an invertible affine transformation `z ↦ m + A *ᵥ z` on
`K`-dimensional Lebesgue measure. -/
private lemma lintegral_affine_linearMap {K : ℕ}
    (m : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    {f : (Fin K → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal |A.det| *
        ∫⁻ z, f (m + A.mulVec z) ∂(volume : Measure (Fin K → ℝ)) =
      ∫⁻ x, f x ∂(volume : Measure (Fin K → ℝ)) := by
  let g : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) := A.mulVecLin
  have hg_det : LinearMap.det g ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    exact hA
  have hg_meas : Measurable g := measurable_mulVec_const A
  have hmap : Measure.map g (volume : Measure (Fin K → ℝ)) =
      ENNReal.ofReal |(A.det)⁻¹| • (volume : Measure (Fin K → ℝ)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Fin K → ℝ)) hg_det
    rwa [Matrix.det_mulVecLin] at h
  have hshift :
      ∫⁻ y, f (m + y) ∂(volume : Measure (Fin K → ℝ)) =
        ∫⁻ x, f x ∂(volume : Measure (Fin K → ℝ)) :=
    lintegral_add_left_eq_self f m
  have hchg :
      ∫⁻ z, f (m + A.mulVec z) ∂(volume : Measure (Fin K → ℝ)) =
        ENNReal.ofReal |(A.det)⁻¹| * ∫⁻ x, f x ∂(volume : Measure (Fin K → ℝ)) := by
    have h := lintegral_map (μ := (volume : Measure (Fin K → ℝ)))
      (hf.comp (measurable_const_add m)) hg_meas
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h
    dsimp only [Function.comp_apply] at h
    rw [hshift] at h
    exact h.symm
  rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hA), ENNReal.ofReal_one, one_mul]

/-- Exact factorization relating integration against `stdMvGauss K` pushed forward by
`z ↦ m + Linvᵀ *ᵥ z` to Lebesgue integration against `exp(q.eval x)`. -/
private lemma lintegral_mv_logQuad_mul {K : ℕ}
    (q : LogQuadMv K) (L Linv : Matrix (Fin K) (Fin K) ℝ)
    (hLinv_left : Linv * L = 1) (_hLinv_right : L * Linv = 1)
    (hP : q.P = L * Lᵀ)
    (m : Fin K → ℝ) (hm : q.P.mulVec m = q.b)
    {f : (Fin K → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.exp (q.marginalLogZOf L m)) *
        ∫⁻ z, f (m + Linvᵀ.mulVec z) ∂(stdMvGauss K) =
      ∫⁻ x, f x * ENNReal.ofReal (Real.exp (q.eval x))
        ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)) := by
  have hdet_mul : Linv.det * L.det = 1 := by
    rw [← Matrix.det_mul, hLinv_left, Matrix.det_one]
  have hL_ne : L.det ≠ 0 := fun h0 => by simp [h0] at hdet_mul
  have hLinv_ne : Linv.det ≠ 0 := fun h0 => by simp [h0] at hdet_mul
  have hLinvT_ne : Linvᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hLinv_ne
  have hdet_invT : |Linvᵀ.det| = |L.det|⁻¹ := by
    rw [Matrix.det_transpose, ← abs_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left hdet_mul
  have hsymm : q.Pᵀ = q.P := by
    rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hquad_id : ∀ z : Fin K → ℝ,
      (Linvᵀ.mulVec z) ⬝ᵥ q.P.mulVec (Linvᵀ.mulVec z) = z ⬝ᵥ z := by
    intro z
    have hlt : Lᵀ.mulVec (Linvᵀ.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLinv_left, Matrix.transpose_one,
        Matrix.one_mulVec]
    calc
      (Linvᵀ.mulVec z) ⬝ᵥ q.P.mulVec (Linvᵀ.mulVec z)
          = (Linvᵀ.mulVec z) ⬝ᵥ (L * Lᵀ).mulVec (Linvᵀ.mulVec z) := by rw [hP]
      _ = (Linvᵀ.mulVec z) ⬝ᵥ L.mulVec (Lᵀ.mulVec (Linvᵀ.mulVec z)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (Linvᵀ.mulVec z) ⬝ᵥ L.mulVec z := by rw [hlt]
      _ = ((Linvᵀ.mulVec z) ᵥ* L) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
      _ = (Lᵀ.mulVec (Linvᵀ.mulVec z)) ⬝ᵥ z := by
          rw [← Matrix.vecMul_transpose Lᵀ, Matrix.transpose_transpose]
      _ = z ⬝ᵥ z := by rw [hlt]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmarg_split :
      ENNReal.ofReal (Real.exp (q.marginalLogZOf L m)) *
          ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2)) =
        ENNReal.ofReal (Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c)) *
          ENNReal.ofReal |Linvᵀ.det| := by
    have hpow_log : Real.exp ((K : ℝ) / 2 * Real.log (2 * Real.pi)) =
        (2 * Real.pi) ^ ((K : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos h2pi]
      congr 1
      ring
    have hdet_log : Real.exp (-Real.log |L.det|) = |L.det|⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (abs_pos.mpr hL_ne)]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    unfold LogQuadMv.marginalLogZOf
    rw [show (1 / 2) * (q.b ⬝ᵥ m) + (K : ℝ) / 2 * Real.log (2 * Real.pi) -
          Real.log |L.det| + q.c =
        ((1 / 2) * (q.b ⬝ᵥ m) + q.c) +
          ((K : ℝ) / 2 * Real.log (2 * Real.pi) + (-Real.log |L.det|)) by ring,
      Real.exp_add]
    rw [Real.exp_add ((K : ℝ) / 2 * Real.log (2 * Real.pi)) (-Real.log |L.det|),
      hpow_log, hdet_log, hdet_invT]
    have hcancel : (2 * Real.pi) ^ ((K : ℝ) / 2) * (2 * Real.pi) ^ (-(K : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi]
      ring_nf
      exact Real.rpow_zero _
    calc
      Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c) *
          ((2 * Real.pi) ^ ((K : ℝ) / 2) * |L.det|⁻¹) *
          (2 * Real.pi) ^ (-(K : ℝ) / 2)
          = Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c) * |L.det|⁻¹ *
              ((2 * Real.pi) ^ ((K : ℝ) / 2) * (2 * Real.pi) ^ (-(K : ℝ) / 2)) := by ring
      _ = Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c) * |L.det|⁻¹ := by rw [hcancel, mul_one]
  let gMap : (Fin K → ℝ) → (Fin K → ℝ) := fun z => m + Linvᵀ.mulVec z
  have hgMap : Measurable gMap := (measurable_const_add m).comp (measurable_mulVec_const Linvᵀ)
  rw [lintegral_stdMvGauss_eq_volume K (f := fun z => f (gMap z)) (hf.comp hgMap),
    ← mul_assoc, hmarg_split, mul_assoc]
  have hintegrand_eq : ∀ z : Fin K → ℝ,
      f (gMap z) * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z))) *
          ENNReal.ofReal (Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c)) =
        (fun x => f x * ENNReal.ofReal (Real.exp (q.eval x))) (gMap z) := by
    intro z
    simp only [gMap, logQuadMv_complete_square q hsymm m hm (m + Linvᵀ.mulVec z),
      add_sub_cancel_left, hquad_id z, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  have hprod_meas : Measurable (fun x : Fin K → ℝ => f x * ENNReal.ofReal (Real.exp (q.eval x))) :=
    hf.mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        (by
          unfold LogQuadMv.eval
          have hPx : Measurable (fun z : Fin K → ℝ => q.P.mulVec z) := measurable_mulVec_const q.P
          have hquad := measurable_dotProduct_pair measurable_id hPx
          have hlin := measurable_dotProduct_pair (u := fun _ : Fin K → ℝ => q.b) (v := id)
            measurable_const measurable_id
          exact ((measurable_const.mul hquad).add hlin).add measurable_const)))
  have hdot_meas : Measurable (fun z : Fin K → ℝ =>
      f (gMap z) * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z)))) :=
    (hf.comp hgMap).mul
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul
            (measurable_dotProduct_pair measurable_id measurable_id))))
  calc
    ENNReal.ofReal (Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c)) *
        (ENNReal.ofReal |Linvᵀ.det| *
          ∫⁻ z, f (gMap z) * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z)))
            ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)))
        = ENNReal.ofReal |Linvᵀ.det| *
            ∫⁻ z, f (gMap z) * ENNReal.ofReal (Real.exp (-(1 / 2) * (z ⬝ᵥ z))) *
              ENNReal.ofReal (Real.exp ((1 / 2) * (q.b ⬝ᵥ m) + q.c))
              ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)) := by
          rw [mul_left_comm]
          congr 1
          rw [← lintegral_const_mul _ hdot_meas]
          refine lintegral_congr fun z => mul_comm _ _
    _ = ENNReal.ofReal |Linvᵀ.det| *
          ∫⁻ z, (fun x => f x * ENNReal.ofReal (Real.exp (q.eval x))) (gMap z)
            ∂(volume : Measure (Fin K → ℝ)) := by
          simp_rw [hintegrand_eq]
          rfl
    _ = ∫⁻ x, f x * ENNReal.ofReal (Real.exp (q.eval x))
          ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)) :=
          lintegral_affine_linearMap m Linvᵀ hLinvT_ne hprod_meas

/-- Exact `K`-dimensional Gaussian marginal Lebesgue integral (`ENNReal`) of a `LogQuadMv K`. -/
theorem logQuadMv_lintegral_eq {K : ℕ}
    (q : LogQuadMv K) (L Linv : Matrix (Fin K) (Fin K) ℝ)
    (hLinv_left : Linv * L = 1) (hLinv_right : L * Linv = 1)
    (hP : q.P = L * Lᵀ)
    (m : Fin K → ℝ) (hm : q.P.mulVec m = q.b) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (q.eval x))
        ∂(Measure.pi fun _ : Fin K => (volume : Measure ℝ)) =
      ENNReal.ofReal (Real.exp (q.marginalLogZOf L m)) := by
  have h := lintegral_mv_logQuad_mul q L Linv hLinv_left hLinv_right hP m hm
    (f := fun _ => 1) measurable_const
  simpa [measure_univ] using h.symm

/-! ## Conditional multivariate Gaussian Markov kernels -/

/-- Measurable Markov kernel mapping `θ` to the pushforward of `N(0, I_K)` along
`z ↦ m θ + (Linv θ)ᵀ *ᵥ z`. -/
def mvGaussKernel {Θ : Type*} [MeasurableSpace Θ] (K : ℕ)
    (m : Θ → Fin K → ℝ) (Linv : Θ → Matrix (Fin K) (Fin K) ℝ)
    (hm : Measurable m) (hLinv : ∀ i j, Measurable (fun θ => Linv θ i j)) :
    Kernel Θ (Fin K → ℝ) where
  toFun θ := (stdMvGauss K).map (fun z => m θ + (Linv θ)ᵀ.mulVec z)
  measurable' := by
    have hT : ∀ i j, Measurable (fun θ => (Linv θ)ᵀ i j) := fun i j => hLinv j i
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hmap_eq : ∀ θ, ((stdMvGauss K).map (fun z => m θ + (Linv θ)ᵀ.mulVec z)) s =
        ∫⁻ z, s.indicator (1 : (Fin K → ℝ) → ℝ≥0∞) (m θ + (Linv θ)ᵀ.mulVec z)
          ∂(stdMvGauss K) := by
      intro θ
      have hg : Measurable (fun z : Fin K → ℝ => m θ + (Linv θ)ᵀ.mulVec z) :=
        (measurable_const_add (m θ)).comp (measurable_mulVec_const (Linv θ)ᵀ)
      rw [Measure.map_apply hg hs, ← lintegral_indicator_one (hg hs)]
      refine lintegral_congr fun z => ?_
      by_cases hz : m θ + (Linv θ)ᵀ.mulVec z ∈ s <;> simp [hz]
    simp_rw [hmap_eq]
    have hjoint : Measurable (fun p : Θ × (Fin K → ℝ) =>
        s.indicator (1 : (Fin K → ℝ) → ℝ≥0∞) (m p.1 + (Linv p.1)ᵀ.mulVec p.2)) :=
      (measurable_const.indicator hs).comp (measurable_mat_mulVec_joint hm hT)
    exact hjoint.lintegral_prod_right'

instance instIsMarkovKernelMvGaussKernel {Θ : Type*} [MeasurableSpace Θ] (K : ℕ)
    (m : Θ → Fin K → ℝ) (Linv : Θ → Matrix (Fin K) (Fin K) ℝ)
    (hm : Measurable m) (hLinv : ∀ i j, Measurable (fun θ => Linv θ i j)) :
    IsMarkovKernel (mvGaussKernel K m Linv hm hLinv) :=
  ⟨fun θ => by
    refine ⟨?_⟩
    have hg : Measurable (fun z : Fin K → ℝ => m θ + (Linv θ)ᵀ.mulVec z) :=
      (measurable_const_add (m θ)).comp (measurable_mulVec_const (Linv θ)ᵀ)
    change ((stdMvGauss K).map (fun z => m θ + (Linv θ)ᵀ.mulVec z)) Set.univ = 1
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Product multivariate Gaussian Markov kernel on `Fin G → Fin K → ℝ`, built recursively via
`Kernel.prod` and `MeasurableEquiv.piFinSuccAbove`. -/
def mvGaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] (K : ℕ) :
    (G : ℕ) → (m : Fin G → Θ → Fin K → ℝ) → (Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ) →
    (∀ g, Measurable (m g)) → (∀ g i j, Measurable (fun θ => Linv g θ i j)) →
    Kernel Θ (Fin G → Fin K → ℝ)
  | 0, _, _, _, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | G + 1, m, Linv, hm, hLinv =>
    let k0 := mvGaussKernel K (m 0) (Linv 0) (hm 0) (hLinv 0)
    let kRest := mvGaussBlockKernel K G (fun g => m g.succ) (fun g => Linv g.succ)
      (fun g => hm g.succ) (fun g => hLinv g.succ)
    (k0 ×ₖ kRest).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => Fin K → ℝ) 0).symm

instance instIsMarkovKernelMvGaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] (K : ℕ) :
    ∀ (G : ℕ) (m : Fin G → Θ → Fin K → ℝ) (Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
      (hm : ∀ g, Measurable (m g)) (hLinv : ∀ g i j, Measurable (fun θ => Linv g θ i j)),
      IsMarkovKernel (mvGaussBlockKernel K G m Linv hm hLinv)
  | 0, _, _, _, _ => by
    change IsMarkovKernel (Kernel.deterministic (fun _ => Fin.elim0) measurable_const)
    infer_instance
  | G + 1, m, Linv, hm, hLinv => by
    let k0 := mvGaussKernel K (m 0) (Linv 0) (hm 0) (hLinv 0)
    let kRest := mvGaussBlockKernel K G (fun g => m g.succ) (fun g => Linv g.succ)
      (fun g => hm g.succ) (fun g => hLinv g.succ)
    have : IsMarkovKernel kRest :=
      instIsMarkovKernelMvGaussBlockKernel K G (fun g => m g.succ) (fun g => Linv g.succ)
        (fun g => hm g.succ) (fun g => hLinv g.succ)
    have : IsMarkovKernel (k0 ×ₖ kRest) := Kernel.IsMarkovKernel.prod k0 kRest
    exact Kernel.IsMarkovKernel.map (k0 ×ₖ kRest)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => Fin K → ℝ) 0).symm.measurable

/-! ## Inductive Fubini identity and plate elimination -/

private lemma lintegral_mvGaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] (K : ℕ) :
    ∀ (G : ℕ) (L Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
      (b : Fin G → Θ → Fin K → ℝ) (c : Fin G → Θ → ℝ),
      (∀ g i j, Measurable (fun θ => L g θ i j)) →
      ∀ (hLinv : ∀ g i j, Measurable (fun θ => Linv g θ i j))
      (hb : ∀ g, Measurable (b g)),
      (∀ g, Measurable (c g)) →
      (∀ g θ, Linv g θ * L g θ = 1) →
      (∀ g θ, L g θ * Linv g θ = 1) →
      ∀ (θ : Θ) {f : (Fin G → Fin K → ℝ) → ℝ≥0∞}, Measurable f →
      ENNReal.ofReal (Real.exp (∑ g : Fin G,
        (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).marginalLogZOf
          (L g θ) ((Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ))))) *
        ∫⁻ x, f x ∂(mvGaussBlockKernel K G
          (fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ)))
          Linv
          (fun g => measurable_cholesky_mean (hLinv g) (hb g))
          hLinv θ) =
      ∫⁻ x, f x *
          ENNReal.ofReal (Real.exp (∑ g : Fin G,
            (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).eval (x g)))
        ∂(Measure.pi fun _ : Fin G => Measure.pi fun _ : Fin K => (volume : Measure ℝ))
  | 0, _, _, _, _, _, _, _, _, _, _, θ, f, hf => by
    change ENNReal.ofReal (Real.exp 0) *
        ∫⁻ x, f x ∂(Kernel.deterministic (fun _ : Θ => (Fin.elim0 : Fin 0 → Fin K → ℝ))
          measurable_const θ) = _
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hf]
    have hvol : Measure.pi (fun _ : Fin 0 =>
        Measure.pi fun _ : Fin K => (volume : Measure ℝ)) =
        Measure.dirac Fin.elim0 := Measure.pi_of_empty _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, mul_one]
    rw [hvol, lintegral_dirac' _ hf]
  | G + 1, L, Linv, b, c, hL, hLinv, hb, hc, hLinv_left, hLinv_right, θ, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => Fin K → ℝ) 0
    let mFn : Fin (G + 1) → Θ → Fin K → ℝ :=
      fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ))
    have hm_meas : ∀ g, Measurable (mFn g) := fun g =>
      measurable_cholesky_mean (hLinv g) (hb g)
    have hm_sol : ∀ g, (L g θ * (L g θ)ᵀ).mulVec (mFn g θ) = b g θ := fun g => by
      dsimp only [mFn]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Linv g θ |>.mulVec (b g θ)) (L g θ)ᵀ (Linv g θ)ᵀ,
        ← Matrix.transpose_mul, hLinv_left g θ, Matrix.transpose_one, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hLinv_right g θ, Matrix.one_mulVec]
    let k0 := mvGaussKernel K (mFn 0) (Linv 0) (hm_meas 0) (hLinv 0)
    let kRest := mvGaussBlockKernel K G (fun g => mFn g.succ) (fun g => Linv g.succ)
      (fun g => hm_meas g.succ) (fun g => hLinv g.succ)
    have : IsMarkovKernel kRest :=
      instIsMarkovKernelMvGaussBlockKernel K G (fun g => mFn g.succ) (fun g => Linv g.succ)
        (fun g => hm_meas g.succ) (fun g => hLinv g.succ)
    let q0 := LogQuadMv.mk (L 0 θ * (L 0 θ)ᵀ) (b 0 θ) (c 0 θ)
    let w0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q0.marginalLogZOf (L 0 θ) (mFn 0 θ)))
    let wRest : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ g : Fin G,
      (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).marginalLogZOf
        (L g.succ θ) (mFn g.succ θ)))
    have hw_split :
        ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).marginalLogZOf
            (L g θ) (mFn g θ))) = w0 * wRest := by
      rw [Fin.sum_univ_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    let μK : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K => volume
    have hinner : ∀ y : Fin K → ℝ,
        wRest * ∫⁻ rest, f (e.symm (y, rest)) ∂kRest θ =
          ∫⁻ rest, f (e.symm (y, rest)) *
            ENNReal.ofReal (Real.exp (∑ g : Fin G,
              (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
                (rest g)))
            ∂(Measure.pi fun _ : Fin G => μK) := fun y =>
      lintegral_mvGaussBlockKernel K G
        (fun g => L g.succ) (fun g => Linv g.succ) (fun g => b g.succ) (fun g => c g.succ)
        (fun g => hL g.succ) (fun g => hLinv g.succ) (fun g => hb g.succ) (fun g => hc g.succ)
        (fun g => hLinv_left g.succ) (fun g => hLinv_right g.succ) θ
        ((hf.comp e.symm.measurable).comp measurable_prodMk_left)
    have hrest_exp_meas : Measurable (fun rest : Fin G → Fin K → ℝ =>
        ENNReal.ofReal (Real.exp (∑ g : Fin G,
          (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
            (rest g)))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine Finset.measurable_sum _ fun g _ => ?_
      unfold LogQuadMv.eval
      have hPg := measurable_mulVec_const (L g.succ θ * (L g.succ θ)ᵀ)
      have hvg : Measurable (fun rest : Fin G → Fin K → ℝ => rest g) := measurable_pi_apply g
      have hq := measurable_dotProduct_pair hvg (hPg.comp hvg)
      have hl := measurable_dotProduct_pair
        (u := fun _ : Fin G → Fin K → ℝ => b g.succ θ) measurable_const hvg
      exact ((measurable_const.mul hq).add hl).add measurable_const
    have hm_int : Measurable (fun y : Fin K → ℝ =>
        ∫⁻ rest, f (e.symm (y, rest)) *
          ENNReal.ofReal (Real.exp (∑ g : Fin G,
            (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
              (rest g)))
          ∂(Measure.pi fun _ : Fin G => μK)) :=
      ((hf.comp e.symm.measurable).mul (hrest_exp_meas.comp measurable_snd)).lintegral_prod_right'
    have hg0 : Measurable (fun z : Fin K → ℝ => mFn 0 θ + (Linv 0 θ)ᵀ.mulVec z) :=
      (measurable_const_add (mFn 0 θ)).comp (measurable_mulVec_const (Linv 0 θ)ᵀ)
    have hLHS :
        ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).marginalLogZOf
            (L g θ) (mFn g θ))) *
          ∫⁻ x, f x ∂(((k0 ×ₖ kRest).map e.symm) θ) =
        ∫⁻ y : Fin K → ℝ, ∫⁻ rest : Fin G → Fin K → ℝ,
          f (e.symm (y, rest)) *
            (ENNReal.ofReal (Real.exp (q0.eval y)) *
              ENNReal.ofReal (Real.exp (∑ g : Fin G,
                (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
                  (rest g))))
          ∂(Measure.pi fun _ : Fin G => μK) ∂μK := by
      rw [hw_split, Kernel.map_apply _ e.symm.measurable,
        lintegral_map hf e.symm.measurable, Kernel.prod_apply,
        MeasureTheory.lintegral_prod (f := fun p => f (e.symm p))
          (hf.comp e.symm.measurable).aemeasurable]
      have hm_inner : Measurable (fun y : Fin K → ℝ => ∫⁻ rest, f (e.symm (y, rest)) ∂kRest θ) :=
        (hf.comp e.symm.measurable).lintegral_prod_right'
      rw [mul_assoc, ← lintegral_const_mul _ hm_inner]
      simp_rw [hinner]
      change w0 * ∫⁻ y, _ ∂((stdMvGauss K).map (fun z => mFn 0 θ + (Linv 0 θ)ᵀ.mulVec z)) = _
      rw [lintegral_map hm_int hg0]
      refine (lintegral_mv_logQuad_mul q0 (L 0 θ) (Linv 0 θ)
        (hLinv_left 0 θ) (hLinv_right 0 θ) rfl (mFn 0 θ) (hm_sol 0) hm_int).trans ?_
      refine lintegral_congr fun y => ?_
      have hm_rest : Measurable (fun rest : Fin G → Fin K → ℝ =>
          f (e.symm (y, rest)) *
            ENNReal.ofReal (Real.exp (∑ g : Fin G,
              (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
                (rest g)))) :=
        ((hf.comp e.symm.measurable).comp measurable_prodMk_left).mul hrest_exp_meas
      rw [mul_comm, ← lintegral_const_mul (ENNReal.ofReal (Real.exp (q0.eval y))) hm_rest]
      refine lintegral_congr fun rest => ?_
      ring
    have hRHS :
        ∫⁻ x, f x *
            ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
              (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).eval (x g)))
          ∂(Measure.pi fun _ : Fin (G + 1) => μK) =
        ∫⁻ y : Fin K → ℝ, ∫⁻ rest : Fin G → Fin K → ℝ,
          f (e.symm (y, rest)) *
            (ENNReal.ofReal (Real.exp (q0.eval y)) *
              ENNReal.ofReal (Real.exp (∑ g : Fin G,
                (LogQuadMv.mk (L g.succ θ * (L g.succ θ)ᵀ) (b g.succ θ) (c g.succ θ)).eval
                  (rest g))))
          ∂(Measure.pi fun _ : Fin G => μK) ∂μK := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (G + 1) => μK) 0).symm
      let gFn : (Fin (G + 1) → Fin K → ℝ) → ℝ≥0∞ := fun x =>
        f x * ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).eval (x g)))
      have hgFn : Measurable gFn := by
        refine hf.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_))
        refine Finset.measurable_sum _ fun g _ => ?_
        unfold LogQuadMv.eval
        have hPg := measurable_mulVec_const (L g θ * (L g θ)ᵀ)
        have hvg : Measurable (fun x : Fin (G + 1) → Fin K → ℝ => x g) := measurable_pi_apply g
        have hq := measurable_dotProduct_pair hvg (hPg.comp hvg)
        have hl := measurable_dotProduct_pair
          (u := fun _ : Fin (G + 1) → Fin K → ℝ => b g θ) measurable_const hvg
        exact ((measurable_const.mul hq).add hl).add measurable_const
      conv_lhs => rw [← hmp.map_eq]
      rw [lintegral_map hgFn e.symm.measurable,
        MeasureTheory.lintegral_prod (f := fun p => gFn (e.symm p))
          (hgFn.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y => lintegral_congr fun rest => ?_
      change f (e.symm (y, rest)) *
          ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
            (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).eval
              (e.symm (y, rest) g))) = _
      rw [Fin.sum_univ_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have h0 : e.symm (y, rest) 0 = y := by simp [e]
      have hsucc : ∀ g : Fin G, e.symm (y, rest) g.succ = rest g := fun g => by simp [e]
      simp_rw [h0, hsucc]
      rfl
    exact hLHS.trans hRHS.symm

/-- Eliminating an independent finite plate `Fin G → Fin K → ℝ` of
correlated `K`-dimensional conditionally Gaussian blocks (`P g θ = L g θ * (L g θ)ᵀ` with
inverse `Linv g θ`) from a joint measure on `Θ × (Fin G → Fin K → ℝ)` yields the marginalized
measure on `Θ` together with the exact Cholesky conditional Markov kernel. -/
theorem logQuad_blockDiag_mv_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (G K : ℕ)
    (L Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
    (b : Fin G → Θ → Fin K → ℝ) (c : Fin G → Θ → ℝ)
    (hL : ∀ g i j, Measurable (fun θ => L g θ i j))
    (hLinv : ∀ g i j, Measurable (fun θ => Linv g θ i j))
    (hb : ∀ g, Measurable (b g)) (hc : ∀ g, Measurable (c g))
    (hLinv_left : ∀ g θ, Linv g θ * L g θ = 1)
    (hLinv_right : ∀ g θ, L g θ * Linv g θ = 1) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ : Fin G =>
          Measure.pi fun _ : Fin K => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          (∑ g : Fin G,
            (LogQuadMv.mk (L g p.1 * (L g p.1)ᵀ) (b g p.1) (c g p.1)).eval (p.2 g)))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp
        (∑ g : Fin G,
          (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).marginalLogZOf (L g θ)
            ((Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ))))))
      (Kernel.id ×ₖ mvGaussBlockKernel K G
        (fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ)))
        Linv
        (fun g => measurable_cholesky_mean (hLinv g) (hb g))
        hLinv) := by
  let mFn : Fin G → Θ → Fin K → ℝ :=
    fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ))
  have hm_meas : ∀ g, Measurable (mFn g) := fun g =>
    measurable_cholesky_mean (hLinv g) (hb g)
  let kBlock : Kernel Θ (Fin G → Fin K → ℝ) := mvGaussBlockKernel K G mFn Linv hm_meas hLinv
  have : IsMarkovKernel kBlock :=
    instIsMarkovKernelMvGaussBlockKernel K G mFn Linv hm_meas hLinv
  let w : Θ → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp
    (∑ g : Fin G,
      (LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ)).marginalLogZOf (L g θ) (mFn g θ)))
  let d : Θ × (Fin G → Fin K → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    (∑ g : Fin G,
      (LogQuadMv.mk (L g p.1 * (L g p.1)ᵀ) (b g p.1) (c g p.1)).eval (p.2 g)))
  have hw : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    refine Finset.measurable_sum _ fun g _ => ?_
    unfold LogQuadMv.marginalLogZOf
    have hbm := measurable_dotProduct_pair (hb g) (hm_meas g)
    have hdet := measurable_det_fin (hL g)
    exact (((measurable_const.mul hbm).add measurable_const).sub
      (Real.measurable_log.comp (continuous_abs.measurable.comp hdet))).add (hc g)
  have hd : Measurable d := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    refine Finset.measurable_sum _ fun g _ => ?_
    have hvg : Measurable (fun p : Θ × (Fin G → Fin K → ℝ) => p.2 g) :=
      (measurable_pi_apply (X := fun _ : Fin G => Fin K → ℝ) g).comp measurable_snd
    have hP : ∀ i j, Measurable (fun θ => (L g θ * (L g θ)ᵀ) i j) := fun i j => by
      change Measurable (fun θ => ∑ r : Fin K, L g θ i r * L g θ j r)
      exact Finset.measurable_sum _ fun r _ => (hL g i r).mul (hL g j r)
    have hPx : Measurable (fun p : Θ × (Fin G → Fin K → ℝ) =>
        (L g p.1 * (L g p.1)ᵀ).mulVec (p.2 g)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      change Measurable (fun p : Θ × (Fin G → Fin K → ℝ) =>
        ∑ j : Fin K, (L g p.1 * (L g p.1)ᵀ) i j * p.2 g j)
      exact Finset.measurable_sum _ fun j _ =>
        ((hP i j).comp measurable_fst).mul ((measurable_pi_apply j).comp hvg)
    have hq := measurable_dotProduct_pair hvg hPx
    have hl := measurable_dotProduct_pair ((hb g).comp measurable_fst) hvg
    unfold LogQuadMv.eval
    exact ((measurable_const.mul hq).add hl).add ((hc g).comp measurable_fst)
  refine
    { markov := inferInstance
      sound := ?_
      fiberwise := isFiberwiseKernel_id_prod kBlock }
  ext s hs
  let Kprod : Kernel Θ (Θ × (Fin G → Fin K → ℝ)) := Kernel.id ×ₖ kBlock
  have hKprod_aemeas : AEMeasurable (Kprod : Θ → Measure (Θ × (Fin G → Fin K → ℝ)))
      (μΘ.withDensity w) := Kprod.measurable.aemeasurable
  have hKprod_coe_meas : Measurable (fun θ => Kprod θ s) := Kprod.measurable_coe hs
  rw [Measure.bind_apply hs hKprod_aemeas,
    lintegral_withDensity_eq_lintegral_mul μΘ hw hKprod_coe_meas,
    withDensity_apply _ hs,
    ← lintegral_indicator hs,
    MeasureTheory.lintegral_prod _ (hd.indicator hs).aemeasurable]
  refine lintegral_congr fun θ => ?_
  change w θ * (Kernel.id ×ₖ kBlock) θ s = _
  rw [Kernel.id_prod_apply' kBlock θ hs]
  have hKθ : kBlock θ (Prod.mk θ ⁻¹' s) =
      ∫⁻ x, s.indicator 1 (θ, x) ∂(kBlock θ) := by
    have hm : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
    rw [← lintegral_indicator_one hm]
    rfl
  have hm_ind : Measurable (fun x : Fin G → Fin K → ℝ =>
      s.indicator (1 : Θ × (Fin G → Fin K → ℝ) → ℝ≥0∞) (θ, x)) :=
    (measurable_const.indicator hs).comp measurable_prodMk_left
  rw [hKθ]
  refine (lintegral_mvGaussBlockKernel K G L Linv b c hL hLinv hb hc hLinv_left hLinv_right
    θ hm_ind).trans ?_
  refine lintegral_congr fun x => ?_
  by_cases hmem : (θ, x) ∈ s <;> simp [hmem, d]

/-- Fiberwise preservation (`IsFiberwiseKernel`) for multivariate block-diagonal `LogQuadMv`
elimination. -/
theorem logQuad_blockDiag_mv_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (G K : ℕ)
    (Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
    (b : Fin G → Θ → Fin K → ℝ)
    (hLinv : ∀ g i j, Measurable (fun θ => Linv g θ i j))
    (hb : ∀ g, Measurable (b g)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ mvGaussBlockKernel K G
        (fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ)))
        Linv
        (fun g => measurable_cholesky_mean (hLinv g) (hb g))
        hLinv) := by
  have : IsMarkovKernel (mvGaussBlockKernel K G
      (fun g θ => (Linv g θ)ᵀ.mulVec ((Linv g θ).mulVec (b g θ)))
      Linv
      (fun g => measurable_cholesky_mean (hLinv g) (hb g))
      hLinv) :=
    instIsMarkovKernelMvGaussBlockKernel K G _ Linv _ hLinv
  exact isFiberwiseKernel_id_prod _

end NumenomicsPPL
