import Cascade.Transforms.GroupWhitening
import Mathlib.Analysis.Matrix.Order

/-! # Triangular Gaussian transports and stationary SV precision -/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace Cascade.Transforms.SparseGaussian

open GroupWhitening

variable {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)

private def parents (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n with i < j, L j i * x j

/-- Only already solved coordinates enter the location. -/
def row (i : Fin n) : Edge (Fin n) where
  child := i
  loc x := (v i - parents L i x) / L i i
  logTau _ := -Real.log (L i i)
  info := 0
  center := 0
  measurable_loc := by unfold parents; fun_prop
  measurable_logTau := measurable_const
  loc_ignores := by
    intro x y
    have h : parents L i (Function.update x i y) = parents L i x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_filter.mp hj).2.ne']
    rw [h]
  logTau_ignores := by intros; rfl

def edges : List (Edge (Fin n)) :=
  (Finset.univ.sort (· ≥ ·)).map (row L v)

private lemma untouched (is : List (Fin n)) (x : Fin n → ℝ) (j : Fin n) (h : j ∉ is) :
    run (is.map (row L v)) x j = x j := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, run, ih _ h.2]
    exact Function.update_of_ne h.1 _ _

private lemma solved (hd : ∀ i, 0 < L i i) (is : List (Fin n))
    (hs : is.Pairwise (· > ·)) (x : Fin n → ℝ) (i : Fin n) (hi : i ∈ is) :
    let y := run (is.map (row L v)) x
    L i i * y i + parents L i y = v i + x i := by
  induction is generalizing x with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hs
    simp only [List.map_cons, run]
    rcases List.mem_cons.mp hi with rfl | hi
    · let z := (row L v i).fwd x
      have hu (j : Fin n) (hj : i ≤ j) : run (ks.map (row L v)) z j = z j :=
        untouched L v ks z j (fun h => (hl j h).not_ge hj)
      have hp : parents L i (run (ks.map (row L v)) z) = parents L i x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_filter.mp hj).2
        rw [hu j h.le]
        simp [z, Edge.fwd, row, h.ne']
      rw [hp, hu i le_rfl]
      simp [z, Edge.fwd, Edge.mid, Edge.ls, row, center, weight, logScale,
        Real.exp_neg, Real.exp_log (hd i)]
      field_simp [(hd i).ne']
      ring
    · rw [ih ht _ hi]
      simp [Edge.fwd, row, (hl i hi).ne]

/-- The list computes exactly the affine back solve Lᵀ x = v + u. -/
theorem run_edges (ht : L.IsLowerTriangular) (hd : ∀ i, 0 < L i i) (u : Fin n → ℝ) :
    Lᵀ *ᵥ run (edges L v) u = v + u := by
  funext i
  have h := solved L v hd _ (Finset.sortedGT_sort Finset.univ).pairwise u i (by simp)
  let y := run (edges L v) u
  change ∑ j, L j i * y j = v i + u i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
  refine Eq.trans ?_ h
  congr 1
  unfold parents
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_filter, sub_eq_iff_eq_add,
    ← Finset.sum_ite_eq' Finset.univ i (fun j => L j i * y j) |>.trans (ite_eq_left (Finset.mem_univ i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [ht hj, hj.ne, hj.not_gt]
  · simp [y, edges]
  · simp [hj, hj.ne', y, edges]

/-- At v = 0 this is the centered noise draw L⁻ᵀ u. -/
theorem run_edges_eq (ht : L.IsLowerTriangular) (hd : ∀ i, 0 < L i i) (u : Fin n → ℝ) :
    run (edges L v) u = (L⁻¹)ᵀ *ᵥ (v + u) := by
  have hu : IsUnit Lᵀ.det := by
    rw [det_transpose, det_of_isLowerTriangular L ht]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_pos fun i _ => hd i).ne'
  rw [← run_edges L v ht hd u, transpose_nonsing_inv, mulVec_mulVec,
    nonsing_inv_mul _ hu, one_mulVec]

theorem logDet_edges (u : Fin n → ℝ) :
    logDet (edges L v) u = -∑ i, Real.log (L i i) := by
  have h (is : List (Fin n)) (x : Fin n → ℝ) :
      logDet (is.map (row L v)) x = -(is.map fun i => Real.log (L i i)).sum := by
    induction is generalizing x with
    | nil => simp [logDet]
    | cons i is ih =>
      simp [logDet, ih, Edge.ls, row, logScale, add_comm]
  rw [edges, h, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem map_edges (p : (Fin n → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (run (edges L v)) (volume.withDensity fun u =>
      p (run (edges L v) u) * ENNReal.ofReal (Real.exp (-∑ i, Real.log (L i i)))) =
      volume.withDensity p := by
  simpa only [logDet_edges] using map_run (edges L v) p hp

/-- Pushforward for the matrix solve as implemented, including its Jacobian. -/
theorem map_backSolve (ht : L.IsLowerTriangular) (hd : ∀ i, 0 < L i i)
    (p : (Fin n → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    let solve := fun u => (L⁻¹)ᵀ *ᵥ (v + u)
    Measure.map solve (volume.withDensity fun u =>
      p (solve u) * ENNReal.ofReal (Real.exp (-∑ i, Real.log (L i i)))) =
      volume.withDensity p := by
  rw [← show run (edges L v) = (fun u => (L⁻¹)ᵀ *ᵥ (v + u)) from
    funext (run_edges_eq L v ht hd)]
  exact map_edges L v p hp

private lemma measurable_inv_entry {Θ : Type*} [MeasurableSpace Θ]
    {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (i j : Fin n) :
    Measurable (fun θ => (A θ)⁻¹ i j) := by
  have ha : Measurable (fun θ i j => A θ i j) :=
    measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr (hA k)
  have hc : Continuous (fun x : Fin n → Fin n → ℝ => of x) := continuous_id.matrixOf
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hc.matrix_det.measurable.comp ha).inv.mul
    ((hc.matrix_adjugate.matrix_elem i j).measurable.comp ha)

/-- Change variables jointly with the retained parameters. Each slice uses its own
factor and shift. The solve preserves θ, so only the triangular Jacobian enters. -/
theorem map_backSolve_joint {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L : Θ → Matrix (Fin n) (Fin n) ℝ) (v : Θ → Fin n → ℝ)
    (hL : ∀ i j, Measurable (fun θ => L θ i j)) (hv : Measurable v)
    (ht : ∀ θ, (L θ).IsLowerTriangular) (hd : ∀ θ i, 0 < L θ i i)
    (p : Θ × (Fin n → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    let T := fun q : Θ × (Fin n → ℝ) => (q.1, ((L q.1)⁻¹)ᵀ *ᵥ (v q.1 + q.2))
    Measure.map T ((μ.prod volume).withDensity fun q =>
      p (T q) * ENNReal.ofReal (Real.exp (-∑ i, Real.log (L q.1 i i)))) =
      (μ.prod volume).withDensity p := by
  intro T
  have hT : Measurable T := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
    change Measurable (fun q : Θ × (Fin n → ℝ) => ∑ j, (L q.1)⁻¹ j i * (v q.1 + q.2) j)
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_inv_entry hL j i).comp measurable_fst).mul
        ((measurable_pi_apply j).comp ((hv.comp measurable_fst).add measurable_snd))
  have hJ : Measurable fun q : Θ × (Fin n → ℝ) =>
      ENNReal.ofReal (Real.exp (-∑ i, Real.log (L q.1 i i))) :=
    (Finset.measurable_sum _ fun i _ => ((hL i i).comp measurable_fst).log).neg.exp.ennreal_ofReal
  have hw : Measurable fun q => p (T q) * ENNReal.ofReal (Real.exp (-∑ i, Real.log (L q.1 i i))) :=
    (hp.comp hT).mul hJ
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs,
    lintegral_prod _ (hw.indicator (hT hs)).aemeasurable,
    lintegral_prod _ (hp.indicator hs).aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hsθ := measurable_prodMk_left (x := θ) hs
  have hTθ : Measurable fun u => ((L θ)⁻¹)ᵀ *ᵥ (v θ + u) := (hT.comp measurable_prodMk_left).snd
  have h := congrArg (fun ν => ν (Prod.mk θ ⁻¹' s))
    (map_backSolve (L θ) (v θ) (ht θ) (hd θ) (fun x => p (θ, x)) (hp.comp measurable_prodMk_left))
  simp only at h
  rw [Measure.map_apply hTθ hsθ, withDensity_apply _ (hTθ hsθ), withDensity_apply _ hsθ,
    ← lintegral_indicator (hTθ hsθ), ← lintegral_indicator hsθ] at h
  exact h

/-- Stationary first innovation, then unit diagonal and lag coefficient -φ. -/
def innovations (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if i = j then (if i.val = 0 then √(1 - φ ^ 2) else 1)
    else if j.val + 1 = i.val then -φ else 0

theorem svPrecision_posDef {φ : ℝ} (hφ : |φ| < 1) (σ : ℝ) (D : Fin n → ℝ) (hD : 0 ≤ D) :
    let B := innovations n φ
    (Bᵀ * B + σ ^ 2 • diagonal D).PosDef := by
  intro B
  have ht : B.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [B, innovations, hij.ne, show j.val + 1 ≠ i.val by omega]
  have hd : 0 < B.det := by
    rw [det_of_isLowerTriangular B ht]
    refine Finset.prod_pos fun i _ => ?_
    have h : 0 < 1 - φ ^ 2 := by nlinarith [sq_abs φ, abs_nonneg φ]
    simp only [B, innovations, of_apply, ite_true]
    split <;> positivity
  have hu := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hd.ne')
  have hp := PosDef.conjTranspose_mul_self B (mulVec_injective_of_isUnit hu)
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  exact hp.add_posSemidef ((PosSemidef.diagonal hD).smul (sq_nonneg σ))

end Cascade.Transforms.SparseGaussian
