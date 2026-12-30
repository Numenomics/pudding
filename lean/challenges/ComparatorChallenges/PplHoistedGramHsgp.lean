import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.HoistedGramHsgp`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## General `PosDef` `LogQuadMv` Marginalization and Conditional Kernel -/

def LogQuadMv.marginalLogZPosDef {M : ℕ} (q : LogQuadMv M) : ℝ :=
  (1 / 2 : ℝ) * (q.b ⬝ᵥ q.P⁻¹.mulVec q.b) +
    (M : ℝ) / 2 * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log q.P.det + q.c

theorem logQuadMv_marginalLogZPosDef_eq_of_cholesky {M : ℕ}
    (q : LogQuadMv M) (L : Matrix (Fin M) (Fin M) ℝ)
    (hP : q.P = L * Lᵀ) :
    q.marginalLogZPosDef = q.marginalLogZOf L (q.P⁻¹.mulVec q.b) := by
  sorry

theorem logQuadMv_posDef_eval_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef) (x : Fin M → ℝ) :
    q.eval x =
      q.marginalLogZPosDef + DenseGp.logPdf q.P⁻¹ (x - q.P⁻¹.mulVec q.b) := by
  sorry

theorem logQuadMv_posDef_exp_eval_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef)
    (x : Fin M → ℝ) :
    ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZPosDef) *
        DenseGp.pdf q.P⁻¹ (x - q.P⁻¹.mulVec q.b) := by
  sorry

theorem logQuadMv_posDef_lintegral_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef) :
    ∫⁻ x : Fin M → ℝ, ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZPosDef) := by
  sorry

lemma measurable_matrix_inv_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    {A : Θ → Matrix (Fin M) (Fin M) ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (i j : Fin M) :
    Measurable (fun θ => (A θ)⁻¹ i j) := by
  sorry

private lemma measurable_mat_mulVec {Θ : Type*} [MeasurableSpace Θ] {M N : ℕ}
    {A : Θ → Matrix (Fin M) (Fin N) ℝ} {v : Θ → Fin N → ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (hv : Measurable v) :
    Measurable (fun θ => (A θ).mulVec (v θ)) := by
  sorry

private lemma measurable_logPdf_param {α : Type*} [MeasurableSpace α] {M : ℕ}
    {K : α → Matrix (Fin M) (Fin M) ℝ} {x : α → Fin M → ℝ}
    (hK : ∀ i j, Measurable (fun a => K a i j)) (hx : Measurable x) :
    Measurable (fun a => DenseGp.logPdf (K a) (x a)) := by
  sorry

def posDefGaussKernel {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (Q : Θ → Matrix (Fin M) (Fin M) ℝ) (b : Θ → Fin M → ℝ)
    (hQ : ∀ i j, Measurable (fun θ => Q θ i j)) (hb : Measurable b) :
    Kernel Θ (Fin M → ℝ) where
  toFun θ := volume.withDensity fun x => DenseGp.pdf (Q θ)⁻¹ (x - (Q θ)⁻¹.mulVec (b θ))
  measurable' := by
    have hQinv : ∀ i j, Measurable (fun θ => (Q θ)⁻¹ i j) :=
      fun i j => measurable_matrix_inv_entry hQ i j
    have hm : Measurable (fun θ => (Q θ)⁻¹.mulVec (b θ)) := measurable_mat_mulVec hQinv hb
    have hpdf : Measurable (fun p : Θ × (Fin M → ℝ) =>
        DenseGp.pdf (Q p.1)⁻¹ (p.2 - (Q p.1)⁻¹.mulVec (b p.1))) :=
      (measurable_logPdf_param
        (fun i j => (hQinv i j).comp measurable_fst)
        (measurable_snd.sub (hm.comp measurable_fst))).exp.ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : ∀ θ,
        (volume.withDensity fun x => DenseGp.pdf (Q θ)⁻¹ (x - (Q θ)⁻¹.mulVec (b θ))) s =
          ∫⁻ x : Fin M → ℝ,
            s.indicator (fun x => DenseGp.pdf (Q θ)⁻¹ (x - (Q θ)⁻¹.mulVec (b θ))) x := fun θ => by
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    simp_rw [heq]
    have hind : Measurable (fun p : Θ × (Fin M → ℝ) =>
        s.indicator (fun x => DenseGp.pdf (Q p.1)⁻¹ (x - (Q p.1)⁻¹.mulVec (b p.1))) p.2) := by
      have hset : MeasurableSet (Set.univ ×ˢ s : Set (Θ × (Fin M → ℝ))) :=
        MeasurableSet.univ.prod hs
      have hEq : (fun p : Θ × (Fin M → ℝ) =>
          s.indicator (fun x => DenseGp.pdf (Q p.1)⁻¹ (x - (Q p.1)⁻¹.mulVec (b p.1))) p.2) =
          (Set.univ ×ˢ s).indicator
            (fun p => DenseGp.pdf (Q p.1)⁻¹ (p.2 - (Q p.1)⁻¹.mulVec (b p.1))) := by
        funext p
        by_cases hp : p.2 ∈ s <;> simp [hp]
      rw [hEq]
      exact hpdf.indicator hset
    exact hind.lintegral_prod_right'

lemma isMarkovKernel_posDefGaussKernel {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (Q : Θ → Matrix (Fin M) (Fin M) ℝ) (b : Θ → Fin M → ℝ)
    (hQ : ∀ i j, Measurable (fun θ => Q θ i j)) (hb : Measurable b)
    (hQ_pos : ∀ θ, (Q θ).PosDef) :
    IsMarkovKernel (posDefGaussKernel Q b hQ hb) := by
  sorry

theorem logQuadMv_posDef_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ) (M : ℕ)
    (Q : Θ → Matrix (Fin M) (Fin M) ℝ) (b : Θ → Fin M → ℝ) (c : Θ → ℝ)
    (hQ : ∀ i j, Measurable (fun θ => Q θ i j)) (hb : Measurable b) (hc : Measurable c)
    (hQ_pos : ∀ θ, (Q θ).PosDef) :
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp ((LogQuadMv.mk (Q p.1) (b p.1) (c p.1)).eval p.2))))
      (μΘ.withDensity fun θ =>
        ENNReal.ofReal (Real.exp (LogQuadMv.mk (Q θ) (b θ) (c θ)).marginalLogZPosDef))
      (Kernel.id ×ₖ posDefGaussKernel Q b hQ hb) := by
  sorry

/-! ## Part A.1: Static Hoisted HSGP Sufficient Statistics (`O(M²)`) -/

def hsgpGram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Φᵀ * Φ

def hsgpCross {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) : Fin M → ℝ :=
  Φᵀ.mulVec y

def hsgpColSum {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : Fin M → ℝ :=
  Φᵀ.mulVec (fun _ => 1)

def hsgpYNormSq {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  y ⬝ᵥ y

def hsgpYSum {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, y i

def hsgpPrec {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun j => (s j ^ 2)⁻¹) + (σ ^ 2)⁻¹ • G

def hsgpHoistedLogQuad {M : ℕ} (N : ℕ)
    (G : Matrix (Fin M) (Fin M) ℝ) (g sΦ : Fin M → ℝ) (syy sy : ℝ)
    (α : ℝ) (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpPrec G s σ
  b := (σ ^ 2)⁻¹ • (g - α • sΦ)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (syy - 2 * α * sy + (N : ℝ) * α ^ 2) -
    (∑ j : Fin M, Real.log (s j)) - (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

def hsgpOffsetLogQuad {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y c : Fin N → ℝ)
    (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpPrec (hsgpGram Φ) s σ
  b := (σ ^ 2)⁻¹ • Φᵀ.mulVec (y - c)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * ((y - c) ⬝ᵥ (y - c)) -
    (∑ j : Fin M, Real.log (s j)) - (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

theorem hsgp_hoisted_residual_sq_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ) (β : Fin M → ℝ) :
    ∑ i : Fin N, (y i - (α + (Φ.mulVec β) i)) ^ 2 =
      (hsgpYNormSq y - 2 * α * hsgpYSum y + (N : ℝ) * α ^ 2) -
        2 * (hsgpCross Φ y - α • hsgpColSum Φ) ⬝ᵥ β +
        β ⬝ᵥ (hsgpGram Φ).mulVec β := by
  sorry

theorem hsgp_hoisted_loglik_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α σ : ℝ) (β : Fin M → ℝ) :
    ∑ i : Fin N,
        (-(y i - (α + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
          Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
      -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ *
          ((hsgpYNormSq y - 2 * α * hsgpYSum y + (N : ℝ) * α ^ 2) -
            2 * (hsgpCross Φ y - α • hsgpColSum Φ) ⬝ᵥ β +
            β ⬝ᵥ (hsgpGram Φ).mulVec β) -
        (N : ℝ) * Real.log σ - (N : ℝ) / 2 * Real.log (2 * Real.pi) := by
  sorry

theorem hsgp_hoisted_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (β : Fin M → ℝ) :
    (∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
        Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (α + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).eval β := by
  sorry

theorem hsgp_offset_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y c : Fin N → ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (β : Fin M → ℝ) :
    (∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
        Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (c i + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpOffsetLogQuad Φ y c s σ).eval β := by
  sorry

theorem hsgp_offset_const_eq_hoisted {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) :
    hsgpOffsetLogQuad Φ y (fun _ => α) s σ =
      hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ := by
  sorry

/-! ## Part A.2: Unconditional Strict Positive Definiteness of `Q = D⁻¹ + σ⁻² G` -/

theorem hsgpPrec_symm {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) :
    (hsgpPrec (hsgpGram Φ) s σ)ᵀ = hsgpPrec (hsgpGram Φ) s σ := by
  sorry

theorem hsgpPrec_posDef {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    (hsgpPrec (hsgpGram Φ) s σ).PosDef := by
  sorry

/-! ## Part A.3: Non-Centered Equivalence (`β_j = s_j z_j`) -/

def hsgpNonCenteredPrec {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 + (σ ^ 2)⁻¹ • (Matrix.diagonal s * G * Matrix.diagonal s)

def hsgpNonCenteredLogQuad {M : ℕ} (N : ℕ)
    (G : Matrix (Fin M) (Fin M) ℝ) (g sΦ : Fin M → ℝ) (syy sy : ℝ)
    (α : ℝ) (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpNonCenteredPrec G s σ
  b := (σ ^ 2)⁻¹ • (Matrix.diagonal s).mulVec (g - α • sΦ)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (syy - 2 * α * sy + (N : ℝ) * α ^ 2) -
    (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

theorem hsgpNonCenteredPrec_posDef {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hσ : 0 < σ) :
    (hsgpNonCenteredPrec (hsgpGram Φ) s σ).PosDef := by
  sorry

theorem hsgp_nonCentered_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (z : Fin M → ℝ) :
    (∑ j : Fin M, (-(z j) ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (α + (Φ.mulVec ((Matrix.diagonal s).mulVec z)) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).eval z := by
  sorry

theorem hsgp_nonCentered_prec_congruence {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, s j ≠ 0) :
    hsgpNonCenteredPrec G s σ =
        Matrix.diagonal s * hsgpPrec G s σ * Matrix.diagonal s ∧
      (hsgpNonCenteredPrec G s σ).det =
        (∏ j : Fin M, (s j) ^ 2) * (hsgpPrec G s σ).det := by
  sorry

theorem hsgp_nonCentered_conditional_equiv {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    let G := hsgpGram Φ
    let Q := hsgpPrec G s σ
    let Qz := hsgpNonCenteredPrec G s σ
    let qβ := hsgpHoistedLogQuad N G (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    let qz := hsgpNonCenteredLogQuad N G (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    Matrix.diagonal s * Qz⁻¹ * Matrix.diagonal s = Q⁻¹ ∧
      (Matrix.diagonal s).mulVec (Qz⁻¹.mulVec qz.b) = Q⁻¹.mulVec qβ.b := by
  sorry

theorem hsgp_whitened_logDet_and_quad_cancel {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    let G := hsgpGram Φ
    let Q := hsgpPrec G s σ
    let Qw := hsgpNonCenteredPrec G s σ
    let qβ := hsgpHoistedLogQuad N G (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    let qw := hsgpNonCenteredLogQuad N G (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    Real.log Qw.det = Real.log Q.det + 2 * (∑ j : Fin M, Real.log (s j)) ∧
      qw.b ⬝ᵥ Qw⁻¹.mulVec qw.b = qβ.b ⬝ᵥ Q⁻¹.mulVec qβ.b := by
  sorry

theorem hsgp_nonCentered_marginalLogZ_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).marginalLogZPosDef =
      (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).marginalLogZPosDef := by
  sorry

/-! ## Part A.4: Measure-Level `FiberwiseSoundRewrite` Eliminating `β ∈ ℝ^M` -/

private lemma measurable_hsgpPrec_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ)
    (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hs : Measurable s) (hσ : Measurable σ) (i j : Fin M) :
    Measurable (fun θ => hsgpPrec G (s θ) (σ θ) i j) := by
  sorry

theorem hsgp_hoisted_collapse_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (α : Θ → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hα : Measurable α) (hs : Measurable s) (hσ : Measurable σ)
    (hs_pos : ∀ θ j, 0 < s θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let G := hsgpGram Φ
    let g := hsgpCross Φ y
    let sΦ := hsgpColSum Φ
    let syy := hsgpYNormSq y
    let sy := hsgpYSum y
    let Q := fun θ => hsgpPrec G (s θ) (σ θ)
    let b := fun θ => (σ θ ^ 2)⁻¹ • (g - α θ • sΦ)
    let q := fun θ => hsgpHoistedLogQuad N G g sΦ syy sy (α θ) (s θ) (σ θ)
    have hQ : ∀ i j, Measurable (fun θ => Q θ i j) :=
      measurable_hsgpPrec_entry G s σ hs hσ
    have hb : Measurable b := by
      refine measurable_pi_iff.mpr fun j => ?_
      change Measurable (fun θ => (σ θ ^ 2)⁻¹ * (g j - α θ * sΦ j))
      exact ((hσ.pow_const 2).inv).mul (measurable_const.sub (hα.mul measurable_const))
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / (2 * (s p.1 j) ^ 2) -
              Real.log (s p.1 j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N, (-(y i - (α p.1 + (Φ.mulVec p.2) i)) ^ 2 / (2 * (σ p.1) ^ 2) -
              Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp (q θ).marginalLogZPosDef))
      (Kernel.id ×ₖ posDefGaussKernel Q b hQ hb) := by
  sorry

theorem hsgp_offset_collapse_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hc_meas : Measurable c) (hs : Measurable s) (hσ : Measurable σ)
    (hs_pos : ∀ θ j, 0 < s θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let Q := fun θ => hsgpPrec (hsgpGram Φ) (s θ) (σ θ)
    let b := fun θ => (σ θ ^ 2)⁻¹ • Φᵀ.mulVec (y - c θ)
    let q := fun θ => hsgpOffsetLogQuad Φ y (c θ) (s θ) (σ θ)
    have hQ : ∀ i j, Measurable (fun θ => Q θ i j) :=
      measurable_hsgpPrec_entry (hsgpGram Φ) s σ hs hσ
    have hb : Measurable b := by
      have hΦr : Measurable (fun θ => Φᵀ.mulVec (y - c θ)) :=
        measurable_mat_mulVec (fun _ _ => measurable_const) (measurable_const.sub hc_meas)
      refine measurable_pi_iff.mpr fun j => ?_
      change Measurable (fun θ => (σ θ ^ 2)⁻¹ * (Φᵀ.mulVec (y - c θ)) j)
      exact ((hσ.pow_const 2).inv).mul ((measurable_pi_apply j).comp hΦr)
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / (2 * (s p.1 j) ^ 2) -
              Real.log (s p.1 j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N, (-(y i - (c p.1 i + (Φ.mulVec p.2) i)) ^ 2 / (2 * (σ p.1) ^ 2) -
              Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp (q θ).marginalLogZPosDef))
      (Kernel.id ×ₖ posDefGaussKernel Q b hQ hb) := by
  sorry

private lemma measurable_hsgpNonCenteredPrec_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ)
    (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hs : Measurable s) (hσ : Measurable σ) (i j : Fin M) :
    Measurable (fun θ => hsgpNonCenteredPrec G (s θ) (σ θ) i j) := by
  sorry

private lemma measurable_hsgpNonCentered_b {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (g sΦ : Fin M → ℝ) (α : Θ → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hα : Measurable α) (hs : Measurable s) (hσ : Measurable σ) :
    Measurable (fun θ => (σ θ ^ 2)⁻¹ • (Matrix.diagonal (s θ)).mulVec (g - α θ • sΦ)) := by
  sorry

theorem hsgp_whitened_collapse_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (α : Θ → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hα : Measurable α) (hs : Measurable s) (hσ : Measurable σ)
    (hσ_pos : ∀ θ, 0 < σ θ) :
    let G := hsgpGram Φ
    let g := hsgpCross Φ y
    let sΦ := hsgpColSum Φ
    let syy := hsgpYNormSq y
    let sy := hsgpYSum y
    let Qw := fun θ => hsgpNonCenteredPrec G (s θ) (σ θ)
    let bw := fun θ => (σ θ ^ 2)⁻¹ • (Matrix.diagonal (s θ)).mulVec (g - α θ • sΦ)
    let qw := fun θ => hsgpNonCenteredLogQuad N G g sΦ syy sy (α θ) (s θ) (σ θ)
    have hQw : ∀ i j, Measurable (fun θ => Qw θ i j) :=
      measurable_hsgpNonCenteredPrec_entry G s σ hs hσ
    have hbw : Measurable bw := measurable_hsgpNonCentered_b g sΦ α s σ hα hs hσ
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N,
              (-(y i - (α p.1 + (Φ.mulVec ((Matrix.diagonal (s p.1)).mulVec p.2)) i)) ^ 2 /
                (2 * (σ p.1) ^ 2) -
                Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp (qw θ).marginalLogZPosDef))
      (Kernel.id ×ₖ posDefGaussKernel Qw bw hQw hbw) := by
  sorry

theorem hsgp_hoisted_collapse_evidence {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (α : Θ → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hα : Measurable α) (hs : Measurable s) (hσ : Measurable σ)
    (hs_pos : ∀ θ j, 0 < s θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let q := fun θ => hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) (α θ) (s θ) (σ θ)
    let μ := (μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
      ENNReal.ofReal (Real.exp
        ((∑ j : Fin M, (-(p.2 j) ^ 2 / (2 * (s p.1 j) ^ 2) -
            Real.log (s p.1 j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
          (∑ i : Fin N, (-(y i - (α p.1 + (Φ.mulVec p.2) i)) ^ 2 / (2 * (σ p.1) ^ 2) -
            Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)))))
    let ν := μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp (q θ).marginalLogZPosDef)
    ν Set.univ = μ Set.univ ∧
      ENNReal.log (ν Set.univ) = ENNReal.log (μ Set.univ) ∧
      μ.map Prod.fst = ν := by
  sorry

end NumenomicsPPL
