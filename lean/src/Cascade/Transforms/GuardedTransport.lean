import Cascade.Transforms.Affine
import Cascade.Transforms.Normalization

/-! Conditional changes of variables at a fixed global state. All parameters, including
the scale and the conditional precision, may be recomputed at each state.
Throughout, `A` maps white noise to the field before scaling and shifting.
For a precision factorization `Q = R_root * R_rootᵀ`, use `A = (R_root⁻¹)ᵀ`. -/

noncomputable section
namespace Cascade.Transforms.GuardedTransport
open Matrix MeasureTheory Real Set
open scoped ENNReal

variable {n : ℕ}

private theorem affine_forward (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    (m : Vec n) {f : Vec n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ENNReal.ofReal |A.det| * ∫⁻ z, f (m + A *ᵥ z) := by
  have hg : Measurable (fun z => f (m + A *ᵥ z)) :=
    hf.comp (continuous_const.add A.mulVecLin.continuous_of_finiteDimensional).measurable
  simpa only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), one_mulVec,
    add_sub_cancel] using Normalization.lintegral_comp_affine A ha m hg

/-- The inverse transpose of a precision root is an invertible forward matrix.
Its scaled covariance is `s² Q⁻¹` and its log determinant contributes `-½ log det Q`. -/
theorem precisionRoot_forward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_root Q : Matrix ι ι ℝ) (hQ : R_root * R_rootᵀ = Q) (hr : R_root.det ≠ 0) :
    let A := (R_root⁻¹)ᵀ
    A.det ≠ 0 ∧ A * Aᵀ = Q⁻¹ ∧ log |A.det| = -(1 / 2) * log Q.det ∧
    ∀ s : ℝ, (s • A) * (s • A)ᵀ = s ^ 2 • Q⁻¹ := by
  intro A
  have hdet : A.det = R_root.det⁻¹ := by
    unfold A
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  have hcov : A * Aᵀ = Q⁻¹ := by
    unfold A
    rw [← hQ, Matrix.mul_inv_rev, transpose_transpose, transpose_nonsing_inv]
  refine ⟨by rw [hdet]; exact inv_ne_zero hr, hcov, ?_, fun s => ?_⟩
  · rw [hdet, ← hQ, det_mul, det_transpose, abs_inv, log_inv, log_mul hr hr, log_abs]
    ring
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hcov, smul_smul, sq]

/-- Apply the forward matrix `A` to white noise. For a precision root, pass the
inverse transpose from `precisionRoot_forward`. -/
theorem scaledRoot_pushforward (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (shift : Vec n) (s : ℝ) (hs : 0 < s) {f : Vec n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ENNReal.ofReal (exp (n * log s + log |A.det|)) *
      ∫⁻ z, f (shift + s • (A *ᵥ z)) := by
  have he : exp (n * log s + log |A.det|) = |(s • A).det| := by
    rw [det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hs, exp_add,
      ← log_pow, exp_log (pow_pos hs _), exp_log (abs_pos.mpr hA)]
  have hn : (s • A).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') hA
  rw [he]
  simpa only [smul_mulVec] using affine_forward (s • A) hn shift hf

theorem conditional_pushforward (m d : Vec n) (hd : ∀ i, 0 < d i)
    {f : Vec n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ENNReal.ofReal (exp (-(1 / 2) * ∑ i, log (d i))) *
      ∫⁻ z : Vec n, f (fun i => m i + z i / √(d i)) := by
  let D := diagonal (fun i => (√(d i))⁻¹)
  have hp : 0 < D.det := by
    unfold D
    rw [det_diagonal]
    exact Finset.prod_pos fun i _ => Affine.inv_sqrt_pos (hd i)
  have he : log |D.det| = -(1 / 2) * ∑ i, log (d i) := by
    unfold D
    rw [det_diagonal, Affine.log_abs_prod_of_pos (fun i => Affine.inv_sqrt_pos (hd i)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Affine.log_inv_sqrt (hd i).le, neg_mul]
  rw [← he, exp_log (abs_pos.mpr hp.ne'), affine_forward D hp.ne' m hf]
  have h (z : Vec n) : m + D *ᵥ z = fun i => m i + z i / √(d i) := by
    ext i
    rw [Pi.add_apply, mulVec_diagonal, div_eq_inv_mul]
  simp_rw [h]

/-- Joint triangular substitution for every nonnegative measurable test. The second
shift uses the transported field. Setting the outer scale to one gives plain semi. -/
theorem guardedSemi_pushforward (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (shift w y : Vec n) (s a b β : ℝ) (hs : 0 < s)
    (hd : ∀ i, 0 < 1 + a ^ 2 * w i)
    (f : Vec n × Vec n → ℝ≥0∞) (hf : Measurable f) :
    let d := fun i => 1 + a ^ 2 * w i
    (∫⁻ φ, ∫⁻ θ, f (φ, θ)) =
      ENNReal.ofReal (exp (n * log s + log |A.det| + -(1 / 2) * ∑ i, log (d i))) *
      ∫⁻ z : Vec n, ∫⁻ z' : Vec n,
        let φ := shift + s • (A *ᵥ z)
        f (φ, fun i => a * w i * (y i - β - b * φ i) / d i + z' i / √(d i)) := by
  intro d
  rw [scaledRoot_pushforward A hA shift s hs hf.lintegral_prod_right',
    exp_add (n * log s + log |A.det|), ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  let φ := shift + s • (A *ᵥ z)
  exact conditional_pushforward (fun i => a * w i * (y i - β - b * φ i) / d i) d hd
    (f := fun θ => f (φ, θ)) (hf.comp (measurable_const.prodMk measurable_id))

variable {Γ : Type*} [MeasurableSpace Γ]

/-- Joint law including retained globals. The matrix, shifts, and all scalar
parameters can vary measurably with the globals. -/
theorem map_guardedSemi_joint (μ : Measure Γ)
    (A : Γ → Matrix (Fin n) (Fin n) ℝ) (shift : Γ → Vec n) (w y : Vec n)
    (s a b β : Γ → ℝ) (hA : ∀ g, (A g).det ≠ 0)
    (hs : ∀ g, 0 < s g) (hd : ∀ g i, 0 < 1 + a g ^ 2 * w i)
    (mA : ∀ i j, Measurable fun g => A g i j) (mm : Measurable shift)
    (ms : Measurable s) (ma : Measurable a) (mb : Measurable b) (mβ : Measurable β)
    (p : Γ × Vec n × Vec n → ℝ≥0∞) (hp : Measurable p) :
    let d := fun g i => 1 + a g ^ 2 * w i
    let T := fun q : Γ × Vec n × Vec n =>
      let g := q.1
      let φ := shift g + s g • (A g *ᵥ q.2.1)
      (g, φ, fun i => a g * w i * (y i - β g - b g * φ i) / d g i + q.2.2 i / √(d g i))
    let J := fun g => n * log (s g) + log |(A g).det| + -(1 / 2) * ∑ i, log (d g i)
    let ν := μ.prod (volume.prod volume)
    Measure.map T (ν.withDensity fun q => ENNReal.ofReal (exp (J q.1)) * p (T q)) =
      ν.withDensity p := by
  intro d T J ν
  have mdet : Measurable fun g => (A g).det := by
    have hc : Continuous (fun x : Fin n → Fin n → ℝ => of x) := continuous_id.matrixOf
    exact hc.matrix_det.measurable.comp
      (show Measurable (fun g i j => A g i j) from
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr (mA i))
  let φ := fun q : Γ × Vec n × Vec n => shift q.1 + s q.1 • (A q.1 *ᵥ q.2.1)
  have mφ : Measurable φ := by
    refine (mm.comp measurable_fst).add ((ms.comp measurable_fst).smul ?_)
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun q : Γ × Vec n × Vec n => ∑ j, A q.1 i j * q.2.1 j)
    exact Finset.measurable_sum _ fun j _ =>
      ((mA i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd.fst)
  have md (i : Fin n) : Measurable (fun g => d g i) := by unfold d; fun_prop
  have mT : Measurable T := by
    refine measurable_fst.prodMk (mφ.prodMk (measurable_pi_iff.mpr fun i => ?_))
    change Measurable (fun q : Γ × Vec n × Vec n =>
      a q.1 * w i * (y i - β q.1 - b q.1 * φ q i) / d q.1 i + q.2.2 i / √(d q.1 i))
    have mi : Measurable (fun q => φ q i) := (measurable_pi_apply i).comp mφ
    fun_prop
  have mJ : Measurable J := by unfold J d; fun_prop
  have mw : Measurable fun q => ENNReal.ofReal (exp (J q.1)) * p (T q) :=
    (mJ.comp measurable_fst).exp.ennreal_ofReal.mul (hp.comp mT)
  ext S hS
  unfold ν
  rw [Measure.map_apply mT hS, withDensity_apply _ (mT hS), withDensity_apply _ hS,
    ← lintegral_indicator (mT hS), ← lintegral_indicator hS,
    lintegral_prod _ (mw.indicator (mT hS)).aemeasurable,
    lintegral_prod _ (hp.indicator hS).aemeasurable]
  refine lintegral_congr fun g => ?_
  have hleft := (mw.indicator (mT hS)).comp (measurable_prodMk_left (x := g))
  have hright := (hp.indicator hS).comp (measurable_prodMk_left (x := g))
  simp only [Function.comp_def] at hleft hright
  rw [lintegral_prod _ hleft.aemeasurable, lintegral_prod _ hright.aemeasurable,
    guardedSemi_pushforward (A g) (hA g) (shift g) w y (s g) (a g) (b g) (β g)
      (hs g) (hd g) _ hright, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z' => ?_
  change (T ⁻¹' S).indicator (fun q => ENNReal.ofReal (exp (J q.1)) * p (T q)) (g, z, z') =
    ENNReal.ofReal (exp (J g)) * S.indicator p (T (g, z, z'))
  by_cases h : T (g, z, z') ∈ S
  · rw [indicator_of_mem (mem_preimage.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt mem_preimage.mp h), indicator_of_notMem h, mul_zero]

end Cascade.Transforms.GuardedTransport
