import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.LogQuad`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumenomicsPPL

/-! ## Sufficient statistics and `LogQuad` algebra -/

theorem sufficient_stats_normal_sum (n : ℕ) (y : Fin n → ℝ) (α σ : ℝ) (hσ : 0 < σ) :
    ∑ i : Fin n, (-(y i - α) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) =
      (LogQuad.mk ((n : ℝ) / σ ^ 2) ((∑ i, y i) / σ ^ 2)
        (-(∑ i, (y i) ^ 2) / (2 * σ ^ 2) -
          (n : ℝ) * (Real.log σ + (1 / 2) * Real.log (2 * Real.pi)))).eval α := by
  sorry

def LogQuad.marginalLogZ (q : LogQuad) : ℝ :=
  q.b ^ 2 / (2 * q.P) + (1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log q.P + q.c

theorem logQuad_add (q₁ q₂ : LogQuad) (x : ℝ) :
    q₁.eval x + q₂.eval x =
      (LogQuad.mk (q₁.P + q₂.P) (q₁.b + q₂.b) (q₁.c + q₂.c)).eval x := by
  sorry

theorem logQuad_complete_square (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    q.eval x = -(1 / 2) * q.P * (x - q.b / q.P) ^ 2 + (q.b ^ 2 / (2 * q.P) + q.c) := by
  sorry

/-! ## Weighted Gaussian observations -/

def normal_logQuad (μ τ : ℝ) : LogQuad :=
  ⟨1 / τ ^ 2, μ / τ ^ 2, -(μ ^ 2) / (2 * τ ^ 2) - Real.log τ -
    (1 / 2) * Real.log (2 * Real.pi)⟩

def weightedNormalLogQuad {n : ℕ} (y s : Fin n → ℝ) : LogQuad :=
  ⟨∑ i, 1 / (s i) ^ 2, ∑ i, 1 / (s i) ^ 2 * y i,
    -(∑ i, 1 / (s i) ^ 2 * (y i) ^ 2) / 2 - ∑ i, Real.log (s i) -
      (n : ℝ) / 2 * Real.log (2 * Real.pi)⟩

def LogQuad.combine (p q : LogQuad) : LogQuad :=
  ⟨p.P + q.P, p.b + q.b, p.c + q.c⟩

theorem sufficient_stats_normal_weighted (n : ℕ) (y s : Fin n → ℝ) (α : ℝ)
    (hs : ∀ i, 0 < s i) :
    ∑ i, (-(y i - α) ^ 2 / (2 * (s i) ^ 2) - Real.log (s i) -
      (1 / 2) * Real.log (2 * Real.pi)) = (weightedNormalLogQuad y s).eval α := by
  sorry

theorem weighted_scatter_shift {n : ℕ} (w y : Fin n → ℝ) (m a : ℝ)
    (hm : ∑ i, w i * y i = (∑ i, w i) * m) :
    ∑ i, w i * (y i - a) ^ 2 =
      (∑ i, w i * (y i - m) ^ 2) + (∑ i, w i) * (m - a) ^ 2 := by
  sorry

lemma weighted_mean_moment {n : ℕ} (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i, w i * y i = (∑ i, w i) * ((∑ i, w i * y i) / ∑ i, w i) := by
  sorry

theorem sufficient_stats_normal_weighted_centered (n : ℕ) (y s : Fin n → ℝ)
    (μ τ : ℝ) (hs : ∀ i, 0 < s i) (hτ : 0 < τ) :
    let w := fun i => 1 / (s i) ^ 2
    let W := ∑ i, w i
    let ybar := (∑ i, w i * y i) / W
    let S := ∑ i, w i * (y i - ybar) ^ 2
    let D := ∑ i, Real.log (s i)
    ((normal_logQuad μ τ).combine (weightedNormalLogQuad y s)).marginalLogZ =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - D - (1 / 2) * Real.log (1 + τ ^ 2 * W) -
        (1 / 2) * (S + W * (ybar - μ) ^ 2 / (1 + τ ^ 2 * W)) := by
  sorry

theorem sufficient_stats_normal_weighted_empty (y s : Fin 0 → ℝ) (μ τ : ℝ) (hτ : 0 < τ) :
    ((normal_logQuad μ τ).combine (weightedNormalLogQuad y s)).marginalLogZ = 0 := by
  sorry

/-! ## Online weighted scatter -/

theorem west_weighted_scatter_step (W₀ w ybar₀ y : ℝ) (hW₀ : 0 ≤ W₀) (hw : 0 < w) :
    let W := W₀ + w
    let ybar' := ybar₀ + (w / W) * (y - ybar₀)
    W₀ * (ybar₀ - ybar') ^ 2 + w * (y - ybar') ^ 2 =
      W₀ * (w / W) * (y - ybar₀) ^ 2 := by
  sorry

@[ext] structure CenteredStats where
  weight : ℝ
  mean : ℝ
  scatter : ℝ

def CenteredStats.push (z : CenteredStats) (w y : ℝ) : CenteredStats :=
  let W := z.weight + w
  let r := w / W
  let δ := y - z.mean
  ⟨W, z.mean + r * δ, z.scatter + z.weight * r * δ ^ 2⟩

def westWeightedStats : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → CenteredStats
  | 0, _, _ => ⟨0, 0, 0⟩
  | n + 1, w, y =>
    (westWeightedStats n (fun i => w i.castSucc) (fun i => y i.castSucc)).push
      (w (Fin.last n)) (y (Fin.last n))

theorem west_weighted_stats_exact (n : ℕ) (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let z := westWeightedStats n w y
    z.weight = ∑ i, w i ∧
    z.mean = (∑ i, w i * y i) / (∑ i, w i) ∧
    z.scatter = ∑ i, w i * (y i - z.mean) ^ 2 := by
  sorry

theorem west_weighted_stats_perm (n : ℕ) (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (e : Equiv.Perm (Fin n)) :
    westWeightedStats n (w ∘ e) (y ∘ e) = westWeightedStats n w y := by
  sorry

/-! ## Conditional Gaussian parameters -/

theorem conditional_mean_obs_anchored (μ τ W ybar : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    ybar + (μ - ybar) / (1 + τ ^ 2 * W) =
      μ + (τ ^ 2 * W / (1 + τ ^ 2 * W)) * (ybar - μ) := by
  sorry

theorem conditional_mean_obs_anchored_eq_precision (μ τ W ybar : ℝ)
    (hτ : 0 < τ) (hW : 0 ≤ W) :
    ybar + (μ - ybar) / (1 + τ ^ 2 * W) =
      (μ / τ ^ 2 + W * ybar) / (1 / τ ^ 2 + W) := by
  sorry

theorem conditional_var_obs_anchored (τ W : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    1 / (W + 1 / τ ^ 2) = τ ^ 2 / (1 + τ ^ 2 * W) := by
  sorry

theorem conditional_var_obs_anchored_eq_precision (τ W : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    τ ^ 2 / (1 + τ ^ 2 * W) = 1 / (1 / τ ^ 2 + W) := by
  sorry

/-! ## Bridge to `gaussianPDFReal` and exact 1D integration -/

def invPrec (p : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / p)

lemma measurable_invPrec {Θ : Type*} [MeasurableSpace Θ] {P : Θ → ℝ}
    (hP : Measurable P) : Measurable (fun θ => invPrec (P θ)) := by
  sorry

lemma exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    Real.exp (q.eval x) =
      Real.exp q.marginalLogZ *
        gaussianPDFReal (q.b / q.P) (invPrec q.P) x := by
  sorry

lemma ofReal_exp_logQuad_eval_eq (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZ) *
        gaussianPDF (q.b / q.P) (invPrec q.P) x := by
  sorry

theorem logQuad_integral_eq (q : LogQuad) (hP : 0 < q.P) :
    ∫ x : ℝ, Real.exp (q.eval x) = Real.exp q.marginalLogZ := by
  sorry

theorem logQuad_lintegral_eq (q : LogQuad) (hP : 0 < q.P) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (q.eval x)) ∂volume =
      ENNReal.ofReal (Real.exp q.marginalLogZ) := by
  sorry

/-! ## Conditional Gaussian kernels -/

def gaussKernel {Θ : Type*} [MeasurableSpace Θ] (μ : Θ → ℝ) (v : Θ → ℝ≥0)
    (hμ : Measurable μ) (hv : Measurable v) : Kernel Θ ℝ where
  toFun θ := gaussianReal (μ θ) (v θ)
  measurable' := measurable_gaussianReal.comp (hμ.prodMk hv)

instance instIsMarkovKernelGaussKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Θ → ℝ) (v : Θ → ℝ≥0) (hμ : Measurable μ) (hv : Measurable v) :
    IsMarkovKernel (gaussKernel μ v hμ hv) :=
  ⟨fun θ => instIsProbabilityMeasureGaussianReal (μ θ) (v θ)⟩

def gaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    (G : ℕ) → (μ : Fin G → Θ → ℝ) → (v : Fin G → Θ → ℝ≥0) →
    (∀ g, Measurable (μ g)) → (∀ g, Measurable (v g)) →
    Kernel Θ (Fin G → ℝ)
  | 0, _, _, _, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | G + 1, μ, v, hμ, hv =>
    let k0 := gaussKernel (μ 0) (v 0) (hμ 0) (hv 0)
    let kRest := gaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
      (fun g => hμ g.succ) (fun g => hv g.succ)
    (k0 ×ₖ kRest).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm

instance instIsMarkovKernelGaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (μ : Fin G → Θ → ℝ) (v : Fin G → Θ → ℝ≥0)
      (hμ : ∀ g, Measurable (μ g)) (hv : ∀ g, Measurable (v g)),
      IsMarkovKernel (gaussBlockKernel G μ v hμ hv)
  | 0, _, _, _, _ => by
    change IsMarkovKernel (Kernel.deterministic (fun _ => Fin.elim0) measurable_const)
    infer_instance
  | G + 1, μ, v, hμ, hv => by
    let k0 := gaussKernel (μ 0) (v 0) (hμ 0) (hv 0)
    let kRest := gaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
      (fun g => hμ g.succ) (fun g => hv g.succ)
    have hRest : IsMarkovKernel kRest :=
      instIsMarkovKernelGaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
        (fun g => hμ g.succ) (fun g => hv g.succ)
    have hprod : IsMarkovKernel (k0 ×ₖ kRest) :=
      Kernel.IsMarkovKernel.prod k0 kRest
    exact Kernel.IsMarkovKernel.map (k0 ×ₖ kRest)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm.measurable

theorem gaussBlockKernel_apply {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (μ : Fin G → Θ → ℝ) (v : Fin G → Θ → ℝ≥0)
      (hμ : ∀ g, Measurable (μ g)) (hv : ∀ g, Measurable (v g)) (θ : Θ),
      gaussBlockKernel G μ v hμ hv θ =
        Measure.pi (fun g => gaussianReal (μ g θ) (v g θ)) := by
  sorry

/-! ## Soundness of Gaussian elimination -/

theorem logQuad_eliminate_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (P b c : Θ → ℝ) (hP : Measurable P) (hb : Measurable b) (hc : Measurable c)
    (hPpos : ∀ θ, 0 < P θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod volume).withDensity
        (fun p => ENNReal.ofReal (Real.exp ((LogQuad.mk (P p.1) (b p.1) (c p.1)).eval p.2))))
      (μΘ.withDensity
        (fun θ => ENNReal.ofReal (Real.exp ((LogQuad.mk (P θ) (b θ) (c θ)).marginalLogZ))))
      (Kernel.id ×ₖ gaussKernel (fun θ => b θ / P θ) (fun θ => invPrec (P θ))
        (hb.div hP) (measurable_invPrec hP)) := by
  sorry

theorem logQuad_eliminate_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (P b : Θ → ℝ) (hP : Measurable P) (hb : Measurable b) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussKernel (fun θ => b θ / P θ) (fun θ => invPrec (P θ))
        (hb.div hP) (measurable_invPrec hP)) := by
  sorry

theorem logQuad_blockDiag_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (G : ℕ) (P b c : Fin G → Θ → ℝ)
    (hP : ∀ g, Measurable (P g)) (hb : ∀ g, Measurable (b g)) (hc : ∀ g, Measurable (c g))
    (hPpos : ∀ g θ, 0 < P g θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ => volume)).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          (∑ g : Fin G, (LogQuad.mk (P g p.1) (b g p.1) (c g p.1)).eval (p.2 g)))))
      (μΘ.withDensity
        (fun θ => ENNReal.ofReal (Real.exp
          (∑ g : Fin G, (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ))))
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) := by
  sorry

theorem logQuad_blockDiag_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (G : ℕ) (P b : Fin G → Θ → ℝ)
    (hP : ∀ g, Measurable (P g)) (hb : ∀ g, Measurable (b g)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) := by
  sorry

end NumenomicsPPL
