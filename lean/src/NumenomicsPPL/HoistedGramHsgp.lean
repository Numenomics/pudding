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
# Hoisted-Gram Dynamic-Scale HSGP / `MatVecDot` Collapse (`N ≫ M`)

Formalizes exact Pass-4 collapse for linear-Gaussian / Hilbert-Space Gaussian Process (HSGP)
models (`Numenomics/numenomics#352`, `16 ≤ M ≤ N`) with static design matrix
`Φ : Matrix (Fin N) (Fin M) ℝ`, static response `y : Fin N → ℝ`, dynamic intercept `α : Θ → ℝ`
(or general dynamic offset `c : Θ → Fin N → ℝ`), dynamic diagonal prior standard deviations
`s : Θ → Fin M → ℝ`, and dynamic observation noise scale `σ : Θ → ℝ` (`σ θ > 0`).

1. **Hoisted sufficient-statistic identities**:
   Precomputing the static `O(M²)` statistics `G = Φᵀ Φ`, `g = Φᵀ y`, `s_Φ = Φᵀ 1`,
   `s_yy = yᵀ y`, and `s_y = 1ᵀ y` turns the full `N`-observation Gaussian log-likelihood plus
   dynamic diagonal prior into an exact `LogQuadMv M` depending ONLY on `(N, G, g, s_Φ, s_yy, s_y)`
   and the dynamic parameters `(α, s, σ)` — with zero `O(N)` loops. The general dynamic vector
   offset `c(θ) ∈ ℝ^N` is also formalized and shown to specialize identically to the hoisted
   scalar-intercept form when `c(θ) = α(θ) · 1`.
2. **Unconditional strict positive definiteness**:
   `Q = diag(s_j⁻²) + σ⁻² G` is strictly positive definite (`Matrix.PosDef`) for all `s_j > 0`
   and `σ > 0`, with NO rank assumption on `Φ`.
3. **Whitened primal / non-centered equivalence (`β_j = s_j z_j`, `Numenomics/numenomics#352`)**:
   In standardized whitened coordinates `z ~ N(0, I_M)` with `β = diag(s) *ᵥ z` (avoiding any
   division by `s_j²`), `Q_white = I_M + σ⁻² diag(s) G diag(s)` is strictly `PosDef` for ALL
   real `s` (including `s_j = 0`, completely singularity-free as `s_j → 0`). Whenever `s_j > 0`,
   `Q_white = diag(s) Q diag(s)`, `log det Q_white = log det Q + 2 ∑ log s_j`,
   `b_whiteᵀ Q_white⁻¹ b_white = bᵀ Q⁻¹ b`, the prior normalization `-∑ log s_j` cancels
   identically to give the exact same marginal log-normalizer, and the transformed conditional
   Gaussian mean and covariance under `β = diag(s) *ᵥ z` match centered coordinates identically
   (`diag(s) *ᵥ m_z = m_β` and `diag(s) * Q_white⁻¹ * diag(s) = Q⁻¹`).
4. **Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`)**:
   Provides `logQuadMv_posDef_sound` (general single-block `PosDef` `LogQuadMv M` elimination
   without requiring a pre-supplied Cholesky factor) and instantiates it to
   `hsgp_hoisted_collapse_sound`, `hsgp_whitened_collapse_sound` (singularity-free for all real
   `s θ j`), and `hsgp_offset_collapse_sound`, preserving exact marginal density, total evidence,
   and exact conditional Gaussian reconstruction.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## General `PosDef` `LogQuadMv` Marginalization and Conditional Kernel -/

/-- Exact marginal log-normalizer `log ∫ exp(q.eval x) dx` for any `LogQuadMv M` with
positive definite precision `q.P`:
`(1/2) bᵀ P⁻¹ b + (M/2) log(2π) - (1/2) log det(P) + c`. -/
def LogQuadMv.marginalLogZPosDef {M : ℕ} (q : LogQuadMv M) : ℝ :=
  (1 / 2 : ℝ) * (q.b ⬝ᵥ q.P⁻¹.mulVec q.b) +
    (M : ℝ) / 2 * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log q.P.det + q.c

/-- When a Cholesky factor `L` satisfies `q.P = L * Lᵀ`,
`q.marginalLogZPosDef` equals `q.marginalLogZOf L (q.P⁻¹ *ᵥ q.b)`. -/
theorem logQuadMv_marginalLogZPosDef_eq_of_cholesky {M : ℕ}
    (q : LogQuadMv M) (L : Matrix (Fin M) (Fin M) ℝ)
    (hP : q.P = L * Lᵀ) :
    q.marginalLogZPosDef = q.marginalLogZOf L (q.P⁻¹.mulVec q.b) := by
  unfold LogQuadMv.marginalLogZPosDef LogQuadMv.marginalLogZOf
  have hdet : q.P.det = L.det ^ 2 := by
    rw [hP, Matrix.det_mul, Matrix.det_transpose, sq]
  have hlog : Real.log q.P.det = 2 * Real.log |L.det| := by
    rw [hdet, Real.log_pow, Real.log_abs]
    ring
  rw [hlog]
  ring

/-- Pointwise density factorization for a `PosDef` `LogQuadMv M`:
`q.eval x = q.marginalLogZPosDef + DenseGp.logPdf q.P⁻¹ (x - q.P⁻¹ *ᵥ q.b)`. -/
theorem logQuadMv_posDef_eval_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef) (x : Fin M → ℝ) :
    q.eval x =
      q.marginalLogZPosDef + DenseGp.logPdf q.P⁻¹ (x - q.P⁻¹.mulVec q.b) := by
  have hunit : IsUnit q.P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hsymm : q.Pᵀ = q.P := hP.isHermitian.isSymm
  have hm : q.P.mulVec (q.P⁻¹.mulVec q.b) = q.b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv q.P hunit, Matrix.one_mulVec]
  have hsq := logQuadMv_complete_square q hsymm (q.P⁻¹.mulVec q.b) hm x
  have hdet_inv : Real.log (q.P⁻¹).det = -Real.log q.P.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have hinv_inv : (q.P⁻¹)⁻¹ = q.P := Matrix.nonsing_inv_nonsing_inv q.P hunit
  unfold LogQuadMv.marginalLogZPosDef DenseGp.logPdf
  rw [hsq, hdet_inv, hinv_inv]
  ring

/-- Exact `ENNReal` density factorization for a `PosDef` `LogQuadMv M`. -/
theorem logQuadMv_posDef_exp_eval_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef)
    (x : Fin M → ℝ) :
    ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZPosDef) *
        DenseGp.pdf q.P⁻¹ (x - q.P⁻¹.mulVec q.b) := by
  unfold DenseGp.pdf
  rw [logQuadMv_posDef_eval_eq q hP x, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Exact Lebesgue integral of `exp(q.eval x)` for any `PosDef` `LogQuadMv M`. -/
theorem logQuadMv_posDef_lintegral_eq {M : ℕ} (q : LogQuadMv M) (hP : q.P.PosDef) :
    ∫⁻ x : Fin M → ℝ, ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZPosDef) := by
  simp_rw [logQuadMv_posDef_exp_eval_eq q hP]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    DenseGp.shift_normalized hP.inv (q.P⁻¹.mulVec q.b), mul_one]

/-- Entrywise measurability of matrix inverse `θ ↦ (A θ)⁻¹ i j` via Cramer's rule
(`A⁻¹ = (det A)⁻¹ • adjugate A`). -/
lemma measurable_matrix_inv_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    {A : Θ → Matrix (Fin M) (Fin M) ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (i j : Fin M) :
    Measurable (fun θ => (A θ)⁻¹ i j) := by
  have hd : Measurable (fun θ => (A θ).det) := measurable_det_fin hA
  have hadj : Measurable (fun θ => (A θ).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_fin fun r c => ?_
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne hr]
      exact hA r c
  have heq : (fun θ => (A θ)⁻¹ i j) = fun θ => (A θ).det⁻¹ * (A θ).adjugate i j := by
    funext θ
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact hd.inv.mul hadj

private lemma measurable_mat_mulVec_entry {Θ : Type*} [MeasurableSpace Θ] {M N : ℕ}
    {A : Θ → Matrix (Fin M) (Fin N) ℝ} {v : Θ → Fin N → ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (hv : Measurable v) (i : Fin M) :
    Measurable (fun θ => (A θ).mulVec (v θ) i) := by
  change Measurable (fun θ => ∑ j : Fin N, A θ i j * v θ j)
  exact Finset.measurable_sum _ fun j _ => (hA i j).mul ((measurable_pi_apply j).comp hv)

private lemma measurable_mat_mulVec {Θ : Type*} [MeasurableSpace Θ] {M N : ℕ}
    {A : Θ → Matrix (Fin M) (Fin N) ℝ} {v : Θ → Fin N → ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (hv : Measurable v) :
    Measurable (fun θ => (A θ).mulVec (v θ)) :=
  measurable_pi_iff.mpr fun i => measurable_mat_mulVec_entry hA hv i

private lemma measurable_dot_pair {α : Type*} [MeasurableSpace α] {M : ℕ}
    {u v : α → Fin M → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u a ⬝ᵥ v a) := by
  change Measurable (fun a => ∑ i : Fin M, u a i * v a i)
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

private lemma measurable_logPdf_param {α : Type*} [MeasurableSpace α] {M : ℕ}
    {K : α → Matrix (Fin M) (Fin M) ℝ} {x : α → Fin M → ℝ}
    (hK : ∀ i j, Measurable (fun a => K a i j)) (hx : Measurable x) :
    Measurable (fun a => DenseGp.logPdf (K a) (x a)) := by
  have hd : Measurable (fun a => (K a).det) := measurable_det_fin hK
  have hKinv : ∀ i j, Measurable (fun a => (K a)⁻¹ i j) :=
    fun i j => measurable_matrix_inv_entry hK i j
  have hquad : Measurable (fun a => x a ⬝ᵥ (K a)⁻¹.mulVec (x a)) :=
    measurable_dot_pair hx (measurable_mat_mulVec hKinv hx)
  unfold DenseGp.logPdf
  exact (measurable_const.sub ((Real.measurable_log.comp hd).div_const 2)).sub (hquad.div_const 2)

/-- Conditional Gaussian Markov kernel `θ ↦ N(Q(θ)⁻¹ b(θ), Q(θ)⁻¹)` defined directly via its
`DenseGp.pdf` density against Lebesgue measure on `Fin M → ℝ`, requiring only `PosDef` and
measurability of `(Q, b)` (no pre-supplied Cholesky factor). -/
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

/-- `posDefGaussKernel` is a Markov kernel whenever `Q θ` is positive definite for every `θ`. -/
lemma isMarkovKernel_posDefGaussKernel {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (Q : Θ → Matrix (Fin M) (Fin M) ℝ) (b : Θ → Fin M → ℝ)
    (hQ : ∀ i j, Measurable (fun θ => Q θ i j)) (hb : Measurable b)
    (hQ_pos : ∀ θ, (Q θ).PosDef) :
    IsMarkovKernel (posDefGaussKernel Q b hQ hb) := by
  refine ⟨fun θ => ⟨?_⟩⟩
  change (volume.withDensity fun x => DenseGp.pdf (Q θ)⁻¹ (x - (Q θ)⁻¹.mulVec (b θ))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact DenseGp.shift_normalized (hQ_pos θ).inv ((Q θ)⁻¹.mulVec (b θ))

/-- General `FiberwiseSoundRewrite` eliminating a single `M`-dimensional `PosDef` `LogQuadMv`
latent block from `Θ × (Fin M → ℝ)` to `Θ` with exact reduced marginal density
`exp(q.marginalLogZPosDef)` and exact conditional Gaussian kernel `posDefGaussKernel`. -/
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
  let κ := posDefGaussKernel Q b hQ hb
  have : IsMarkovKernel κ := isMarkovKernel_posDefGaussKernel Q b hQ hb hQ_pos
  have hQinv : ∀ i j, Measurable (fun θ => (Q θ)⁻¹ i j) :=
    fun i j => measurable_matrix_inv_entry hQ i j
  have hm : Measurable (fun θ => (Q θ)⁻¹.mulVec (b θ)) := measurable_mat_mulVec hQinv hb
  have hw : Measurable (fun θ =>
      ENNReal.ofReal (Real.exp (LogQuadMv.mk (Q θ) (b θ) (c θ)).marginalLogZPosDef)) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    unfold LogQuadMv.marginalLogZPosDef
    have hbm := measurable_dot_pair hb hm
    have hdet := measurable_det_fin hQ
    exact (((measurable_const.mul hbm).add measurable_const).sub
      (measurable_const.mul (Real.measurable_log.comp hdet))).add hc
  have hd : Measurable (fun p : Θ × (Fin M → ℝ) =>
      ENNReal.ofReal (Real.exp ((LogQuadMv.mk (Q p.1) (b p.1) (c p.1)).eval p.2))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    unfold LogQuadMv.eval
    have hQx := measurable_mat_mulVec (fun i j => (hQ i j).comp measurable_fst) measurable_snd
    have hq := measurable_dot_pair measurable_snd hQx
    have hl := measurable_dot_pair (hb.comp measurable_fst) measurable_snd
    exact ((measurable_const.mul hq).add hl).add (hc.comp measurable_fst)
  refine
    { markov := inferInstance
      sound := ?_
      fiberwise := isFiberwiseKernel_id_prod κ }
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul μΘ hw (Kernel.measurable_coe _ hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    MeasureTheory.lintegral_prod _ (hd.indicator hs).aemeasurable]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply]
  rw [Kernel.id_prod_apply' κ θ hs]
  change ENNReal.ofReal (Real.exp (LogQuadMv.mk (Q θ) (b θ) (c θ)).marginalLogZPosDef) *
      (volume.withDensity fun x => DenseGp.pdf (Q θ)⁻¹ (x - (Q θ)⁻¹.mulVec (b θ)))
        (Prod.mk θ ⁻¹' s) = _
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  by_cases hmem : (θ, x) ∈ s
  · have hmem' : x ∈ Prod.mk θ ⁻¹' s := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    exact (logQuadMv_posDef_exp_eval_eq (LogQuadMv.mk (Q θ) (b θ) (c θ)) (hQ_pos θ) x).symm
  · have hnot' : x ∉ Prod.mk θ ⁻¹' s := hmem
    simp [hmem, hnot']

/-! ## Part A.1: Static Hoisted HSGP Sufficient Statistics (`O(M²)`) -/

/-- Precomputed Gram matrix `G = Φᵀ Φ ∈ ℝ^{M × M}` for a static HSGP / regression design `Φ`. -/
def hsgpGram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Φᵀ * Φ

/-- Precomputed cross-moment vector `g = Φᵀ y ∈ ℝ^M`. -/
def hsgpCross {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) : Fin M → ℝ :=
  Φᵀ.mulVec y

/-- Precomputed column-sum vector `s_Φ = Φᵀ 1 ∈ ℝ^M`. -/
def hsgpColSum {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : Fin M → ℝ :=
  Φᵀ.mulVec (fun _ => 1)

/-- Precomputed squared response norm `s_yy = yᵀ y = ‖y‖²`. -/
def hsgpYNormSq {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  y ⬝ᵥ y

/-- Precomputed response sum `s_y = 1ᵀ y = ∑ i, y i`. -/
def hsgpYSum {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, y i

/-- Hoisted dynamic-scale precision matrix `Q = diag(s_j⁻²) + σ⁻² G ∈ ℝ^{M × M}` computed
entirely from the precomputed `M × M` Gram matrix `G` and dynamic scales `(s, σ)`. -/
def hsgpPrec {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun j => (s j ^ 2)⁻¹) + (σ ^ 2)⁻¹ • G

/-- Exact `O(M²)` hoisted `LogQuadMv M` for the full `N`-observation HSGP Gaussian model
`β_j ~ N(0, s_j²)`, `y_i ~ N(α + (Φ β)_i, σ²)`. Depends ONLY on the static precomputed
constants `(N, G, g, s_Φ, s_yy, s_y)` and the dynamic parameters `(α, s, σ)` — no `O(N)` loops. -/
def hsgpHoistedLogQuad {M : ℕ} (N : ℕ)
    (G : Matrix (Fin M) (Fin M) ℝ) (g sΦ : Fin M → ℝ) (syy sy : ℝ)
    (α : ℝ) (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpPrec G s σ
  b := (σ ^ 2)⁻¹ • (g - α • sΦ)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (syy - 2 * α * sy + (N : ℝ) * α ^ 2) -
    (∑ j : Fin M, Real.log (s j)) - (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

/-- General dynamic vector-offset `LogQuadMv M` for `β_j ~ N(0, s_j²)` and
`y_i ~ N(c_i + (Φ β)_i, σ²)`, reusing the hoisted Gram matrix `G = Φᵀ Φ`. -/
def hsgpOffsetLogQuad {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y c : Fin N → ℝ)
    (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpPrec (hsgpGram Φ) s σ
  b := (σ ^ 2)⁻¹ • Φᵀ.mulVec (y - c)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * ((y - c) ⬝ᵥ (y - c)) -
    (∑ j : Fin M, Real.log (s j)) - (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

/-- Exact hoisted residual sum-of-squares identity for scalar intercept `α`:
`∑ i, (y i - (α + (Φ *ᵥ β) i))² = (s_yy - 2 α s_y + N α²) - 2 (g - α s_Φ) ⬝ᵥ β + β ⬝ᵥ G *ᵥ β`. -/
theorem hsgp_hoisted_residual_sq_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ) (β : Fin M → ℝ) :
    ∑ i : Fin N, (y i - (α + (Φ.mulVec β) i)) ^ 2 =
      (hsgpYNormSq y - 2 * α * hsgpYSum y + (N : ℝ) * α ^ 2) -
        2 * (hsgpCross Φ y - α • hsgpColSum Φ) ⬝ᵥ β +
        β ⬝ᵥ (hsgpGram Φ).mulVec β := by
  let r : Fin N → ℝ := fun i => y i - α
  have hsq : ∑ i : Fin N, (y i - (α + (Φ.mulVec β) i)) ^ 2 =
      ∑ i : Fin N, (r i - (Φ.mulVec β) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [r]; ring
  have hvecMul : ∀ u : Fin N → ℝ, u ᵥ* Φ = Φᵀ.mulVec u := fun u => by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hrr : r ⬝ᵥ r = hsgpYNormSq y - 2 * α * hsgpYSum y + (N : ℝ) * α ^ 2 := by
    unfold hsgpYNormSq hsgpYSum dotProduct
    have hterm : ∀ i : Fin N, r i * r i = y i * y i - 2 * α * y i + α ^ 2 := fun i => by
      simp [r]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hΦr : Φᵀ.mulVec r = hsgpCross Φ y - α • hsgpColSum Φ := by
    have hr_eq : r = y - α • (fun _ : Fin N => (1 : ℝ)) := by
      ext i; simp [r]
    rw [hr_eq, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rfl
  have hquad : ∑ i : Fin N, (r i - (Φ.mulVec β) i) ^ 2 =
      r ⬝ᵥ r - 2 * (Φᵀ.mulVec r) ⬝ᵥ β + β ⬝ᵥ (hsgpGram Φ).mulVec β := by
    have h1 : ∑ i : Fin N, (r i - (Φ.mulVec β) i) ^ 2 =
        (r - Φ.mulVec β) ⬝ᵥ (r - Φ.mulVec β) := by
      simp only [dotProduct, Pi.sub_apply, sq]
    have hc1 : r ⬝ᵥ Φ.mulVec β = (Φᵀ.mulVec r) ⬝ᵥ β := by
      rw [Matrix.dotProduct_mulVec, hvecMul]
    have hc2 : (Φ.mulVec β) ⬝ᵥ r = (Φᵀ.mulVec r) ⬝ᵥ β := by
      rw [dotProduct_comm, hc1]
    have hq : (Φ.mulVec β) ⬝ᵥ (Φ.mulVec β) = β ⬝ᵥ (hsgpGram Φ).mulVec β := by
      unfold hsgpGram
      calc
        (Φ.mulVec β) ⬝ᵥ (Φ.mulVec β)
            = (Φᵀ.mulVec (Φ.mulVec β)) ⬝ᵥ β := by rw [Matrix.dotProduct_mulVec, hvecMul]
        _ = β ⬝ᵥ Φᵀ.mulVec (Φ.mulVec β) := dotProduct_comm _ _
        _ = β ⬝ᵥ (Φᵀ * Φ).mulVec β := by rw [Matrix.mulVec_mulVec]
    rw [h1, sub_dotProduct, dotProduct_sub r, dotProduct_sub (Φ.mulVec β), hc1, hc2, hq]
    ring
  rw [hsq, hquad, hrr, hΦr]

/-- Exact hoisted `N`-observation Gaussian log-likelihood algebraic identity for scalar
intercept `α`, depending ONLY on `(N, G, g, s_Φ, s_yy, s_y, α, σ, β)`. -/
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
  have hterm : ∀ i : Fin N,
      -(y i - (α + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) =
        -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (y i - (α + (Φ.mulVec β) i)) ^ 2 := fun i => by
    rw [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [Finset.sum_sub_distrib, hterm, ← Finset.mul_sum, hsgp_hoisted_residual_sq_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact hoisted joint log-density identity for HSGP with dynamic diagonal prior
`β_j ~ N(0, s_j²)` and `N`-observation likelihood `y_i ~ N(α + (Φ β)_i, σ²)`:
the full `M + N`-term log-density equals `(hsgpHoistedLogQuad ...).eval β`. -/
theorem hsgp_hoisted_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (β : Fin M → ℝ) :
    (∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
        Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (α + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).eval β := by
  rw [hsgp_hoisted_loglik_eq]
  have hprior_quad :
      β ⬝ᵥ (Matrix.diagonal (fun j : Fin M => (s j ^ 2)⁻¹)).mulVec β =
        ∑ j : Fin M, (s j ^ 2)⁻¹ * (β j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hprior :
      ∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
          Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
        -(1 / 2 : ℝ) * (β ⬝ᵥ (Matrix.diagonal (fun j : Fin M => (s j ^ 2)⁻¹)).mulVec β) -
          (∑ j : Fin M, Real.log (s j)) - (M : ℝ) / 2 * Real.log (2 * Real.pi) := by
    rw [hprior_quad, Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hq :
        ∑ j : Fin M, -(β j) ^ 2 / (2 * s j ^ 2) =
          ∑ j : Fin M, -(1 / 2 : ℝ) * ((s j ^ 2)⁻¹ * (β j) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hq]
    ring
  rw [hprior]
  unfold LogQuadMv.eval hsgpHoistedLogQuad hsgpPrec
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- General dynamic vector-offset joint log-density identity for `β_j ~ N(0, s_j²)` and
`y_i ~ N(c_i + (Φ β)_i, σ²)`, reusing the hoisted Gram matrix `G = Φᵀ Φ`. -/
theorem hsgp_offset_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y c : Fin N → ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (β : Fin M → ℝ) :
    (∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
        Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (c i + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpOffsetLogQuad Φ y c s σ).eval β := by
  let r : Fin N → ℝ := y - c
  have hvecMul : ∀ u : Fin N → ℝ, u ᵥ* Φ = Φᵀ.mulVec u := fun u => by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hlik_sq : ∑ i : Fin N, (y i - (c i + (Φ.mulVec β) i)) ^ 2 =
      r ⬝ᵥ r - 2 * (Φᵀ.mulVec r) ⬝ᵥ β + β ⬝ᵥ (hsgpGram Φ).mulVec β := by
    have h1 : ∑ i : Fin N, (y i - (c i + (Φ.mulVec β) i)) ^ 2 =
        (r - Φ.mulVec β) ⬝ᵥ (r - Φ.mulVec β) := by
      simp only [dotProduct, Pi.sub_apply, r, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hc1 : r ⬝ᵥ Φ.mulVec β = (Φᵀ.mulVec r) ⬝ᵥ β := by
      rw [Matrix.dotProduct_mulVec, hvecMul]
    have hc2 : (Φ.mulVec β) ⬝ᵥ r = (Φᵀ.mulVec r) ⬝ᵥ β := by
      rw [dotProduct_comm, hc1]
    have hq : (Φ.mulVec β) ⬝ᵥ (Φ.mulVec β) = β ⬝ᵥ (hsgpGram Φ).mulVec β := by
      unfold hsgpGram
      calc
        (Φ.mulVec β) ⬝ᵥ (Φ.mulVec β)
            = (Φᵀ.mulVec (Φ.mulVec β)) ⬝ᵥ β := by rw [Matrix.dotProduct_mulVec, hvecMul]
        _ = β ⬝ᵥ Φᵀ.mulVec (Φ.mulVec β) := dotProduct_comm _ _
        _ = β ⬝ᵥ (Φᵀ * Φ).mulVec β := by rw [Matrix.mulVec_mulVec]
    rw [h1, sub_dotProduct, dotProduct_sub r, dotProduct_sub (Φ.mulVec β), hc1, hc2, hq]
    ring
  have hlik :
      ∑ i : Fin N, (-(y i - (c i + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) -
          Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
        -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ *
            (r ⬝ᵥ r - 2 * (Φᵀ.mulVec r) ⬝ᵥ β + β ⬝ᵥ (hsgpGram Φ).mulVec β) -
          (N : ℝ) * Real.log σ - (N : ℝ) / 2 * Real.log (2 * Real.pi) := by
    have hterm : ∀ i : Fin N,
        -(y i - (c i + (Φ.mulVec β) i)) ^ 2 / (2 * σ ^ 2) =
          -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (y i - (c i + (Φ.mulVec β) i)) ^ 2 := fun i => by
      rw [div_eq_mul_inv, mul_inv]
      ring
    simp_rw [Finset.sum_sub_distrib, hterm, ← Finset.mul_sum, hlik_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hprior_quad :
      β ⬝ᵥ (Matrix.diagonal (fun j : Fin M => (s j ^ 2)⁻¹)).mulVec β =
        ∑ j : Fin M, (s j ^ 2)⁻¹ * (β j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hprior :
      ∑ j : Fin M, (-(β j) ^ 2 / (2 * (s j) ^ 2) -
          Real.log (s j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
        -(1 / 2 : ℝ) * (β ⬝ᵥ (Matrix.diagonal (fun j : Fin M => (s j ^ 2)⁻¹)).mulVec β) -
          (∑ j : Fin M, Real.log (s j)) - (M : ℝ) / 2 * Real.log (2 * Real.pi) := by
    rw [hprior_quad, Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hq :
        ∑ j : Fin M, -(β j) ^ 2 / (2 * s j ^ 2) =
          ∑ j : Fin M, -(1 / 2 : ℝ) * ((s j ^ 2)⁻¹ * (β j) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hq]
    ring
  rw [hprior, hlik]
  unfold LogQuadMv.eval hsgpOffsetLogQuad hsgpPrec
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, r]
  ring

/-- Specializing the general offset `c = fun _ => α` recovers the fully hoisted scalar-intercept
`LogQuadMv M` identically. -/
theorem hsgp_offset_const_eq_hoisted {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) :
    hsgpOffsetLogQuad Φ y (fun _ => α) s σ =
      hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ := by
  unfold hsgpOffsetLogQuad hsgpHoistedLogQuad
  have hb : Φᵀ.mulVec (y - fun _ => α) = hsgpCross Φ y - α • hsgpColSum Φ := by
    have hr : (y - fun _ : Fin N => α) = y - α • (fun _ : Fin N => (1 : ℝ)) := by
      ext i; simp
    rw [hr, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rfl
  have hc : (y - fun _ => α) ⬝ᵥ (y - fun _ => α) =
      hsgpYNormSq y - 2 * α * hsgpYSum y + (N : ℝ) * α ^ 2 := by
    unfold hsgpYNormSq hsgpYSum dotProduct
    have hterm : ∀ i : Fin N, (y i - α) * (y i - α) = y i * y i - 2 * α * y i + α ^ 2 :=
      fun i => by ring
    simp only [Pi.sub_apply]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hb, hc]

/-! ## Part A.2: Unconditional Strict Positive Definiteness of `Q = D⁻¹ + σ⁻² G` -/

/-- Symmetry of the hoisted precision `Q = diag(s_j⁻²) + σ⁻² (Φᵀ Φ)`. -/
theorem hsgpPrec_symm {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) :
    (hsgpPrec (hsgpGram Φ) s σ)ᵀ = hsgpPrec (hsgpGram Φ) s σ := by
  unfold hsgpPrec hsgpGram
  simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Unconditional strict positive definiteness of the hoisted precision
`Q = diag(s_j⁻²) + σ⁻² (Φᵀ Φ)` for any `s_j > 0` and `σ > 0`, with no rank assumption on `Φ`. -/
theorem hsgpPrec_posDef {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    (hsgpPrec (hsgpGram Φ) s σ).PosDef := by
  unfold hsgpPrec hsgpGram
  have hD : (Matrix.diagonal (fun j : Fin M => (s j ^ 2)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j => inv_pos.mpr (pow_pos (hs j) 2)
  have hG : (Φᵀ * Φ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Φ
  have hσ_nonneg : 0 ≤ (σ ^ 2)⁻¹ := (inv_pos.mpr (pow_pos hσ 2)).le
  exact hD.add_posSemidef (hG.smul hσ_nonneg)

/-! ## Part A.3: Non-Centered Equivalence (`β_j = s_j z_j`) -/

/-- Non-centered precision matrix `Q_z = I_M + σ⁻² diag(s) G diag(s)` for `z ~ N(0, I_M)` with
`β = diag(s) *ᵥ z`. When `G = hsgpGram Φ = Φᵀ * Φ` (hence `G.PosSemidef`) and `σ > 0`, `Q_z` is
strictly `PosDef` for ALL real `s` (even `s_j = 0`; see `hsgpNonCenteredPrec_posDef`). -/
def hsgpNonCenteredPrec {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 + (σ ^ 2)⁻¹ • (Matrix.diagonal s * G * Matrix.diagonal s)

/-- Non-centered `LogQuadMv M` in `z`-space (`β = diag(s) *ᵥ z`, `z ~ N(0, I_M)`) built
entirely from the hoisted statistics `(N, G, g, s_Φ, s_yy, s_y)`. -/
def hsgpNonCenteredLogQuad {M : ℕ} (N : ℕ)
    (G : Matrix (Fin M) (Fin M) ℝ) (g sΦ : Fin M → ℝ) (syy sy : ℝ)
    (α : ℝ) (s : Fin M → ℝ) (σ : ℝ) : LogQuadMv M where
  P := hsgpNonCenteredPrec G s σ
  b := (σ ^ 2)⁻¹ • (Matrix.diagonal s).mulVec (g - α • sΦ)
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (syy - 2 * α * sy + (N : ℝ) * α ^ 2) -
    (N : ℝ) * Real.log σ -
    ((M : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

/-- Unconditional strict positive definiteness of `Q_z = I_M + σ⁻² diag(s) (Φᵀ Φ) diag(s)`
for ALL real scales `s : Fin M → ℝ` (including `s_j = 0`) and all `σ > 0`. -/
theorem hsgpNonCenteredPrec_posDef {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hσ : 0 < σ) :
    (hsgpNonCenteredPrec (hsgpGram Φ) s σ).PosDef := by
  unfold hsgpNonCenteredPrec hsgpGram
  have hG : (Φᵀ * Φ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Φ
  have hcong : (Matrix.diagonal s * (Φᵀ * Φ) * Matrix.diagonal s).PosSemidef := by
    have h := hG.conjTranspose_mul_mul_same (Matrix.diagonal s)
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using h
  exact Matrix.PosDef.one.add_posSemidef (hcong.smul (inv_pos.mpr (pow_pos hσ 2)).le)

/-- Exact pointwise `z`-space quadratic form for `z ~ N(0, I_M)` and `β = diag(s) *ᵥ z`. -/
theorem hsgp_nonCentered_joint_logQuad_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (z : Fin M → ℝ) :
    (∑ j : Fin M, (-(z j) ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ i : Fin N, (-(y i - (α + (Φ.mulVec ((Matrix.diagonal s).mulVec z)) i)) ^ 2 / (2 * σ ^ 2) -
        Real.log σ - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).eval z := by
  rw [hsgp_hoisted_loglik_eq]
  have hz_prior :
      ∑ j : Fin M, (-(z j) ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
        -(1 / 2 : ℝ) * (z ⬝ᵥ z) - (M : ℝ) / 2 * Real.log (2 * Real.pi) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, dotProduct]
    have hq : ∑ j : Fin M, -(z j) ^ 2 / 2 = -(1 / 2 : ℝ) * ∑ j : Fin M, z j * z j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    ring
  have hlin : (hsgpCross Φ y - α • hsgpColSum Φ) ⬝ᵥ (Matrix.diagonal s).mulVec z =
      ((Matrix.diagonal s).mulVec (hsgpCross Φ y - α • hsgpColSum Φ)) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
  have hquad :
      (Matrix.diagonal s).mulVec z ⬝ᵥ (hsgpGram Φ).mulVec ((Matrix.diagonal s).mulVec z) =
        z ⬝ᵥ (Matrix.diagonal s * hsgpGram Φ * Matrix.diagonal s).mulVec z := by
    rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.diagonal_transpose, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, dotProduct_comm]
  rw [hz_prior, hlin, hquad]
  unfold LogQuadMv.eval hsgpNonCenteredLogQuad hsgpNonCenteredPrec
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Congruence and determinant identity linking non-centered `Q_z` and centered `Q` for `s_j > 0`:
`Q_z = diag(s) Q diag(s)` and `det(Q_z) = (∏ s_j²) · det(Q)`. -/
theorem hsgp_nonCentered_prec_congruence {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ) (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, s j ≠ 0) :
    hsgpNonCenteredPrec G s σ =
        Matrix.diagonal s * hsgpPrec G s σ * Matrix.diagonal s ∧
      (hsgpNonCenteredPrec G s σ).det =
        (∏ j : Fin M, (s j) ^ 2) * (hsgpPrec G s σ).det := by
  have hdiag : Matrix.diagonal s * Matrix.diagonal (fun j => (s j ^ 2)⁻¹) * Matrix.diagonal s = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.mul_diagonal, sq, hs i]
    · simp [Matrix.mul_diagonal, h]
  have hcong : hsgpNonCenteredPrec G s σ =
      Matrix.diagonal s * hsgpPrec G s σ * Matrix.diagonal s := by
    unfold hsgpNonCenteredPrec hsgpPrec
    rw [Matrix.mul_add, Matrix.add_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hcong, ?_⟩
  rw [hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin M, s j) * (hsgpPrec G s σ).det * (∏ j : Fin M, s j) =
      (∏ j : Fin M, s j ^ 2) * (hsgpPrec G s σ).det := by
    rw [Finset.prod_pow, sq]
    ring
  exact hprod

/-- Exact conditional covariance and mean pushforward equivalence under `β = diag(s) *ᵥ z`:
`diag(s) Q_z⁻¹ diag(s) = Q⁻¹` and `diag(s) *ᵥ m_z = m_β` whenever `s_j > 0` and `σ > 0`. -/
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
  intro G Q Qz qβ qz
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs j).ne'
  have hcong : Qz = Matrix.diagonal s * Q * Matrix.diagonal s :=
    (hsgp_nonCentered_prec_congruence G s σ hsne).1
  have hQz_unit : IsUnit Qz.det :=
    isUnit_iff_ne_zero.mpr (hsgpNonCenteredPrec_posDef Φ s σ hσ).det_pos.ne'
  have hS_unit : IsUnit (Matrix.diagonal s).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hsne j)
  have hQ_mul : Q * (Matrix.diagonal s * Qz⁻¹ * Matrix.diagonal s) = 1 := by
    have h1 : (Matrix.diagonal s)⁻¹ * Qz * (Matrix.diagonal s)⁻¹ = Q := by
      rw [hcong]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal s)⁻¹ (Matrix.diagonal s),
        Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hS_unit, Matrix.mul_one]
    calc
      Q * (Matrix.diagonal s * Qz⁻¹ * Matrix.diagonal s)
          = ((Matrix.diagonal s)⁻¹ * Qz * (Matrix.diagonal s)⁻¹) *
              (Matrix.diagonal s * Qz⁻¹ * Matrix.diagonal s) := by rw [h1]
      _ = (Matrix.diagonal s)⁻¹ * Qz * ((Matrix.diagonal s)⁻¹ * Matrix.diagonal s) *
            Qz⁻¹ * Matrix.diagonal s := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal s)⁻¹ * (Qz * Qz⁻¹) * Matrix.diagonal s := by
            rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal s)⁻¹ * Matrix.diagonal s := by
            rw [Matrix.mul_nonsing_inv Qz hQz_unit, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hS_unit
  have hcov : Matrix.diagonal s * Qz⁻¹ * Matrix.diagonal s = Q⁻¹ :=
    (Matrix.inv_eq_right_inv hQ_mul).symm
  refine ⟨hcov, ?_⟩
  have hbz : qz.b = (Matrix.diagonal s).mulVec qβ.b := by
    simp [qz, qβ, hsgpNonCenteredLogQuad, hsgpHoistedLogQuad, Matrix.mulVec_smul]
  rw [hbz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcov]

/-- Explicit whitened primal log-determinant and quadratic-form cancellation identities
(`Numenomics/numenomics#352`) for `s_j > 0` and `σ > 0`:
1. `log det Q_white = log det Q + 2 * ∑ j, log (s j)`.
2. `b_white ⬝ᵥ Q_white⁻¹ *ᵥ b_white = b ⬝ᵥ Q⁻¹ *ᵥ b`. -/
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
  intro G Q Qw qβ qw
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs j).ne'
  have hQpos : 0 < Q.det := (hsgpPrec_posDef Φ s σ hs hσ).det_pos
  have hprod_pos : 0 < ∏ j : Fin M, (s j) ^ 2 :=
    Finset.prod_pos fun j _ => pow_pos (hs j) 2
  have hdet := (hsgp_nonCentered_prec_congruence G s σ hsne).2
  have hlog : Real.log Qw.det = Real.log Q.det + 2 * (∑ j : Fin M, Real.log (s j)) := by
    rw [show Qw.det = (∏ j : Fin M, (s j) ^ 2) * Q.det from hdet,
      Real.log_mul hprod_pos.ne' hQpos.ne',
      Real.log_prod fun j _ => (pow_pos (hs j) 2).ne']
    have hsum : ∑ j : Fin M, Real.log (s j ^ 2) = 2 * ∑ j : Fin M, Real.log (s j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_pow]
      ring
    rw [hsum]
    ring
  have hmean := (hsgp_nonCentered_conditional_equiv Φ y α s σ hs hσ).2
  have hbz : qw.b = (Matrix.diagonal s).mulVec qβ.b := by
    simp [qw, qβ, hsgpNonCenteredLogQuad, hsgpHoistedLogQuad, Matrix.mulVec_smul]
  have hquad : qw.b ⬝ᵥ Qw⁻¹.mulVec qw.b = qβ.b ⬝ᵥ Q⁻¹.mulVec qβ.b := by
    calc
      qw.b ⬝ᵥ Qw⁻¹.mulVec qw.b
          = (Matrix.diagonal s).mulVec qβ.b ⬝ᵥ Qw⁻¹.mulVec qw.b := by rw [hbz]
      _ = qβ.b ⬝ᵥ (Matrix.diagonal s).mulVec (Qw⁻¹.mulVec qw.b) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.diagonal_transpose, dotProduct_comm]
      _ = qβ.b ⬝ᵥ Q⁻¹.mulVec qβ.b := by
            dsimp only [Qw, Q, qw, qβ, G] at hmean ⊢
            rw [hmean]
  exact ⟨hlog, hquad⟩

/-- Exact marginal log-normalizer equivalence between non-centered `z`-space and centered
`β`-space for all `s_j > 0` and `σ > 0` (the `∑ log s_j` Jacobian cancels identically). -/
theorem hsgp_nonCentered_marginalLogZ_eq {N M : ℕ}
    (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) (α : ℝ)
    (s : Fin M → ℝ) (σ : ℝ) (hs : ∀ j, 0 < s j) (hσ : 0 < σ) :
    (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).marginalLogZPosDef =
      (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).marginalLogZPosDef := by
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs j).ne'
  have hQpos : 0 < (hsgpPrec (hsgpGram Φ) s σ).det :=
    (hsgpPrec_posDef Φ s σ hs hσ).det_pos
  have hprod_pos : 0 < ∏ j : Fin M, (s j) ^ 2 :=
    Finset.prod_pos fun j _ => pow_pos (hs j) 2
  have hdet := (hsgp_nonCentered_prec_congruence (hsgpGram Φ) s σ hsne).2
  have hlog_det :
      Real.log (hsgpNonCenteredPrec (hsgpGram Φ) s σ).det =
        2 * (∑ j : Fin M, Real.log (s j)) + Real.log (hsgpPrec (hsgpGram Φ) s σ).det := by
    rw [hdet, Real.log_mul hprod_pos.ne' hQpos.ne', Real.log_prod fun j _ => (pow_pos (hs j) 2).ne']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_pow]
    ring
  have hmean := (hsgp_nonCentered_conditional_equiv Φ y α s σ hs hσ).2
  have hquad :
      (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
          (hsgpYNormSq y) (hsgpYSum y) α s σ).b ⬝ᵥ
        (hsgpNonCenteredPrec (hsgpGram Φ) s σ)⁻¹.mulVec
          (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
            (hsgpYNormSq y) (hsgpYSum y) α s σ).b =
      (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
          (hsgpYNormSq y) (hsgpYSum y) α s σ).b ⬝ᵥ
        (hsgpPrec (hsgpGram Φ) s σ)⁻¹.mulVec
          (hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
            (hsgpYNormSq y) (hsgpYSum y) α s σ).b := by
    set qβ := hsgpHoistedLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    set qz := hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
      (hsgpYNormSq y) (hsgpYSum y) α s σ
    have hbz : qz.b = (Matrix.diagonal s).mulVec qβ.b := by
      simp [qz, qβ, hsgpNonCenteredLogQuad, hsgpHoistedLogQuad, Matrix.mulVec_smul]
    calc
      qz.b ⬝ᵥ qz.P⁻¹.mulVec qz.b
          = (Matrix.diagonal s).mulVec qβ.b ⬝ᵥ qz.P⁻¹.mulVec qz.b := by rw [hbz]
      _ = qβ.b ⬝ᵥ (Matrix.diagonal s).mulVec (qz.P⁻¹.mulVec qz.b) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.diagonal_transpose, dotProduct_comm]
      _ = qβ.b ⬝ᵥ qβ.P⁻¹.mulVec qβ.b := by
            dsimp only [qz, qβ, hsgpNonCenteredLogQuad, hsgpHoistedLogQuad] at hmean ⊢
            rw [hmean]
  unfold LogQuadMv.marginalLogZPosDef
  change (1 / 2 : ℝ) *
      ((hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
          (hsgpYNormSq y) (hsgpYSum y) α s σ).b ⬝ᵥ
        (hsgpNonCenteredPrec (hsgpGram Φ) s σ)⁻¹.mulVec
          (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
            (hsgpYNormSq y) (hsgpYSum y) α s σ).b) +
      (M : ℝ) / 2 * Real.log (2 * Real.pi) -
      (1 / 2 : ℝ) * Real.log (hsgpNonCenteredPrec (hsgpGram Φ) s σ).det +
      (hsgpNonCenteredLogQuad N (hsgpGram Φ) (hsgpCross Φ y) (hsgpColSum Φ)
        (hsgpYNormSq y) (hsgpYSum y) α s σ).c = _
  rw [hquad, hlog_det]
  simp only [hsgpNonCenteredLogQuad, hsgpHoistedLogQuad]
  ring

/-! ## Part A.4: Measure-Level `FiberwiseSoundRewrite` Eliminating `β ∈ ℝ^M` -/

private lemma measurable_hsgpPrec_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ)
    (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hs : Measurable s) (hσ : Measurable σ) (i j : Fin M) :
    Measurable (fun θ => hsgpPrec G (s θ) (σ θ) i j) := by
  unfold hsgpPrec
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hdiag : Measurable (fun θ => if i = j then (s θ i ^ 2)⁻¹ else 0) := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]
      exact (((measurable_pi_apply j).comp hs).pow_const 2).inv
    · simp only [h, ↓reduceIte]
      exact measurable_const
  exact hdiag.add (((hσ.pow_const 2).inv).mul measurable_const)

/-- Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`) eliminating `β : Fin M → ℝ`
from the full `N`-observation + `M`-prior HSGP model with dynamic intercept `α θ`, dynamic prior
scales `s θ`, and dynamic noise scale `σ θ`.

The reduced measure on `Θ` is expressed via `marginalLogZPosDef` (using Lean's abstract matrix
inverse/determinant) applied to the `M × M` hoisted sufficient-statistic `LogQuadMv M` built
solely from the static constants `(N, G, g, s_Φ, s_yy, s_y)` and `(α θ, s θ, σ θ)` — matching the
algebraic structure that an imperative `O(M³)` Cholesky implementation realizes without `O(N)`
loops — while the explicit Markov kernel reconstructs `β | θ` from the exact conditional Gaussian
`N(Q(θ)⁻¹ b(θ), Q(θ)⁻¹)`. -/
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
  intro G g sΦ syy sy Q b q hQ hb
  have hc : Measurable (fun θ => (q θ).c) := by
    unfold q hsgpHoistedLogQuad
    have hquad : Measurable (fun θ =>
        -(1 / 2 : ℝ) * (σ θ ^ 2)⁻¹ * (syy - 2 * α θ * sy + (N : ℝ) * (α θ) ^ 2)) :=
      (measurable_const.mul ((hσ.pow_const 2).inv)).mul
        ((measurable_const.sub ((measurable_const.mul hα).mul measurable_const)).add
          (measurable_const.mul (hα.pow_const 2)))
    have hlogS : Measurable (fun θ => ∑ j : Fin M, Real.log (s θ j)) :=
      Finset.measurable_sum _ fun j _ => Real.measurable_log.comp ((measurable_pi_apply j).comp hs)
    exact ((hquad.sub hlogS).sub (measurable_const.mul (Real.measurable_log.comp hσ))).sub
      measurable_const
  have hbase := logQuadMv_posDef_sound μΘ M Q b (fun θ => (q θ).c) hQ hb hc
    (fun θ => hsgpPrec_posDef Φ (s θ) (σ θ) (hs_pos θ) (hσ_pos θ))
  have hμ_eq :
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / (2 * (s p.1 j) ^ 2) -
              Real.log (s p.1 j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N, (-(y i - (α p.1 + (Φ.mulVec p.2) i)) ^ 2 / (2 * (σ p.1) ^ 2) -
              Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)))))) =
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp ((LogQuadMv.mk (Q p.1) (b p.1) (q p.1).c).eval p.2))) := by
    congr 1
    funext p
    congr 2
    exact hsgp_hoisted_joint_logQuad_eq Φ y (α p.1) (s p.1) (σ p.1) p.2
  rw [hμ_eq]
  exact hbase

/-- Measure-level `FiberwiseSoundRewrite` eliminating `β : Fin M → ℝ` for the general dynamic
vector-offset HSGP model `y_i ~ N(c(θ)_i + (Φ β)_i, σ(θ)²)` with hoisted Gram precision `Q(θ)`. -/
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
  intro Q b q hQ hb
  have hconst : Measurable (fun θ => (q θ).c) := by
    unfold q hsgpOffsetLogQuad
    have hr : Measurable (fun θ => y - c θ) := measurable_const.sub hc_meas
    have hrr := measurable_dot_pair hr hr
    have hlogS : Measurable (fun θ => ∑ j : Fin M, Real.log (s θ j)) :=
      Finset.measurable_sum _ fun j _ => Real.measurable_log.comp ((measurable_pi_apply j).comp hs)
    exact ((((measurable_const.mul ((hσ.pow_const 2).inv)).mul hrr).sub hlogS).sub
      (measurable_const.mul (Real.measurable_log.comp hσ))).sub measurable_const
  have hbase := logQuadMv_posDef_sound μΘ M Q b (fun θ => (q θ).c) hQ hb hconst
    (fun θ => hsgpPrec_posDef Φ (s θ) (σ θ) (hs_pos θ) (hσ_pos θ))
  have hμ_eq :
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / (2 * (s p.1 j) ^ 2) -
              Real.log (s p.1 j) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N, (-(y i - (c p.1 i + (Φ.mulVec p.2) i)) ^ 2 / (2 * (σ p.1) ^ 2) -
              Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)))))) =
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp ((LogQuadMv.mk (Q p.1) (b p.1) (q p.1).c).eval p.2))) := by
    congr 1
    funext p
    congr 2
    exact hsgp_offset_joint_logQuad_eq Φ y (c p.1) (s p.1) (σ p.1) p.2
  rw [hμ_eq]
  exact hbase

private lemma measurable_hsgpNonCenteredPrec_entry {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℝ)
    (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hs : Measurable s) (hσ : Measurable σ) (i j : Fin M) :
    Measurable (fun θ => hsgpNonCenteredPrec G (s θ) (σ θ) i j) := by
  unfold hsgpNonCenteredPrec
  have hquad : Measurable (fun θ => (Matrix.diagonal (s θ) * G * Matrix.diagonal (s θ)) i j) := by
    have heq : (fun θ => (Matrix.diagonal (s θ) * G * Matrix.diagonal (s θ)) i j) =
        fun θ => s θ i * G i j * s θ j := by
      funext θ
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [heq]
    exact (((measurable_pi_apply i).comp hs).mul measurable_const).mul
      ((measurable_pi_apply j).comp hs)
  have hinv : Measurable (fun θ => (σ θ ^ 2)⁻¹) := (hσ.pow_const 2).inv
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.add (hinv.mul hquad)

private lemma measurable_hsgpNonCentered_b {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (g sΦ : Fin M → ℝ) (α : Θ → ℝ) (s : Θ → Fin M → ℝ) (σ : Θ → ℝ)
    (hα : Measurable α) (hs : Measurable s) (hσ : Measurable σ) :
    Measurable (fun θ => (σ θ ^ 2)⁻¹ • (Matrix.diagonal (s θ)).mulVec (g - α θ • sΦ)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have heq :
      (fun θ => ((σ θ ^ 2)⁻¹ • (Matrix.diagonal (s θ)).mulVec (g - α θ • sΦ)) j) =
        fun θ => (σ θ ^ 2)⁻¹ * (s θ j * (g j - α θ * sΦ j)) := by
    funext θ
    simp [Matrix.mulVec_diagonal]
  rw [heq]
  have hinv : Measurable (fun θ => (σ θ ^ 2)⁻¹) := (hσ.pow_const 2).inv
  exact hinv.mul
    (((measurable_pi_apply j).comp hs).mul (measurable_const.sub (hα.mul measurable_const)))

/-- Singularity-free measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`) in the
whitened primal coordinates `z ~ N(0, I_M)` with `β = diag(s) *ᵥ z` (`Numenomics/numenomics#352`):
eliminates `z : Fin M → ℝ` for ALL real scale vectors `s θ : Fin M → ℝ` (including `s θ j = 0`,
with zero division by `s_j²`) and all `σ θ > 0`. -/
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
  intro G g sΦ syy sy Qw bw qw hQw hbw
  have hc : Measurable (fun θ => (qw θ).c) := by
    unfold qw hsgpNonCenteredLogQuad
    dsimp only
    fun_prop
  have hbase := logQuadMv_posDef_sound μΘ M Qw bw (fun θ => (qw θ).c) hQw hbw hc
    (fun θ => hsgpNonCenteredPrec_posDef Φ (s θ) (σ θ) (hσ_pos θ))
  have hμ_eq :
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((∑ j : Fin M, (-(p.2 j) ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ i : Fin N,
              (-(y i - (α p.1 + (Φ.mulVec ((Matrix.diagonal (s p.1)).mulVec p.2)) i)) ^ 2 /
                (2 * (σ p.1) ^ 2) -
                Real.log (σ p.1) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)))))) =
      ((μΘ.prod (volume : Measure (Fin M → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp ((LogQuadMv.mk (Qw p.1) (bw p.1) (qw p.1).c).eval p.2))) := by
    refine congrArg (Measure.withDensity _) (funext fun p =>
      congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_)
    exact hsgp_nonCentered_joint_logQuad_eq Φ y (α p.1) (s p.1) (σ p.1) p.2
  rw [hμ_eq]
  exact hbase

/-- Exact total-mass and `ENNReal.log` evidence preservation for `hsgp_hoisted_collapse_sound`. -/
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
  intro q μ ν
  have hr := hsgp_hoisted_collapse_sound μΘ Φ y α s σ hα hs hσ hs_pos hσ_pos
  exact ⟨hr.preserves_univ, soundRewrite_logEvidence_ennreal_eq hr.toSoundRewrite, hr.marginal_eq⟩

end NumenomicsPPL
