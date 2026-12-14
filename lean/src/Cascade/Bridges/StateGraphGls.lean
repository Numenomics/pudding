import Cascade.Specs.EnginePhase2Spec

/-!
# State-graph generalized least squares

The incidence equations characterize the optimal potentials with fixed gauges.
The resulting estimator satisfies Gauss–Markov, and conservative ratios have
zero residual and zero circulation on closed walks.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Gls

variable {V Ed : Type*}

private theorem sum_inc_mul [Fintype V] [DecidableEq V]
    (src dst : Ed → V) (x : V → ℝ) (e : Ed) :
    ∑ v, inc src dst e v * x v = x (dst e) - x (src e) := by
  simp only [inc, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem residual_dot_eq_normal [Fintype V] [Fintype Ed] [DecidableEq V]
    (src dst : Ed → V) (r var : Ed → ℝ) (phi delta : V → ℝ) :
    ∑ e, residual src dst r phi e / var e * (delta (dst e) - delta (src e)) =
      ∑ v, normalAt src dst r var phi v * delta v := by
  calc
    _ = ∑ e, ∑ v, residual src dst r phi e / var e * (inc src dst e v * delta v) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← sum_inc_mul src dst delta e, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [normalAt, Finset.sum_mul, mul_assoc]

private theorem chi2_add_potential [Fintype Ed] (src dst : Ed → V) (r var : Ed → ℝ)
    (phi delta : V → ℝ) :
    chi2 src dst r var (fun v => phi v + delta v) =
      chi2 src dst r var phi
        - 2 * (∑ e, residual src dst r phi e / var e * (delta (dst e) - delta (src e)))
        + ∑ e, (delta (dst e) - delta (src e)) ^ 2 / var e := by
  simp only [chi2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [residual, div_eq_mul_inv]
  ring

private theorem normal_eq_zero_of_quadratic_nonneg (normal curvature : ℝ)
    (h : ∀ t : ℝ, 0 ≤ -(2 * t * normal) + t ^ 2 * curvature) : normal = 0 := by
  by_contra hn
  let scale := |curvature| + 1
  have hscale : 0 < scale := by
    dsimp [scale]
    positivity
  let t := normal / scale
  have ht : t ≠ 0 := div_ne_zero hn (ne_of_gt hscale)
  have htn : t * scale = normal := div_mul_cancel₀ _ (ne_of_gt hscale)
  have hcurvature : curvature - 2 * scale < 0 := by
    dsimp [scale]
    linarith [le_abs_self curvature, abs_nonneg curvature]
  have hnegative : -(2 * t * normal) + t ^ 2 * curvature < 0 := by
    calc
      _ = t ^ 2 * (curvature - 2 * scale) := by
        rw [← htn]
        ring
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) hcurvature
  exact (not_lt_of_ge (h t)) hnegative

end Gls

open Gls

theorem gls_laplacian_eq_normal : Spec2.gls_laplacian_eq_normal := by
  intro V Ed _ _ _ src dst r var phi v
  have hlap :
      ∑ u, lap src dst var v u * phi u =
        ∑ e, inc src dst e v / var e * (phi (dst e) - phi (src e)) := by
    calc
      _ = ∑ u, ∑ e, (inc src dst e v * inc src dst e u / var e) * phi u := by
        simp only [lap, Finset.sum_mul]
      _ = ∑ e, ∑ u, (inc src dst e v * inc src dst e u / var e) * phi u :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Gls.sum_inc_mul src dst phi e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        simp only [div_eq_mul_inv]
        ring
  rw [hlap, rhs, normalAt, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Gls.residual, div_eq_mul_inv]
  ring

theorem gls_residual_orthogonal : Spec2.gls_residual_orthogonal := by
  intro V Ed _ _ _ src dst r var phi F hn delta hd
  rw [Gls.residual_dot_eq_normal]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v ∈ F
  · rw [hn v hv, zero_mul]
  · rw [hd v hv, mul_zero]

theorem gls_pythagoras : Spec2.gls_pythagoras := by
  intro V Ed _ _ _ src dst r var phi F hn phi' hg
  let delta := fun v => phi' v - phi v
  have horth := gls_residual_orthogonal src dst r var phi F hn delta
    (fun v hv => sub_eq_zero.mpr (hg v hv))
  have hshift : (fun v => phi v + delta v) = phi' := by
    funext v
    dsimp [delta]
    ring
  have hexpand := Gls.chi2_add_potential src dst r var phi delta
  rw [hshift, horth, mul_zero, sub_zero] at hexpand
  exact hexpand

theorem gls_normal_equations_optimal : Spec2.gls_normal_equations_optimal := by
  intro V Ed _ _ _ src dst r var phi F hvar hn phi' hg
  rw [gls_pythagoras src dst r var phi F hn phi' hg]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun e _ =>
    div_nonneg (sq_nonneg _) (hvar e).le

theorem gls_minimizer_normal : Spec2.gls_minimizer_normal := by
  intro V Ed _ _ _ src dst r var phi F hmin v hv
  let curvature := ∑ e, inc src dst e v ^ 2 / var e
  apply Gls.normal_eq_zero_of_quadratic_nonneg _ curvature
  intro t
  let delta : V → ℝ := fun u => if u = v then t else 0
  have hg (u : V) (hu : u ∉ F) : phi u + delta u = phi u := by
    have hne : u ≠ v := fun h => hu (h.symm ▸ hv)
    simp [delta, hne]
  have hdiff (e : Ed) : delta (dst e) - delta (src e) = t * inc src dst e v := by
    simp only [delta, inc]
    split_ifs <;> ring
  have hcross : ∑ u, normalAt src dst r var phi u * delta u =
      normalAt src dst r var phi v * t := by
    simp only [delta, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsquare :
      ∑ e, (delta (dst e) - delta (src e)) ^ 2 / var e = t ^ 2 * curvature := by
    simp only [curvature, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [hdiff]
    simp only [div_eq_mul_inv]
    ring
  have h := hmin (fun u => phi u + delta u) hg
  rw [Gls.chi2_add_potential, Gls.residual_dot_eq_normal, hcross, hsquare] at h
  nlinarith only [h]

theorem gls_gauss_markov : Spec2.gls_gauss_markov := by
  intro F Ed _ _ _ _ B var A hvar hN hA
  let W := Matrix.diagonal fun e => (var e)⁻¹
  let D := Matrix.diagonal var
  let N := Bᵀ * W * B
  let A₀ := N⁻¹ * Bᵀ * W
  change IsUnit N.det at hN
  change A₀ * B = 1 ∧ A₀ * D * A₀ᵀ = N⁻¹ ∧ (A * D * Aᵀ - N⁻¹).PosSemidef
  have hWt : Wᵀ = W := Matrix.diagonal_transpose _
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hNt : Nᵀ = N := by
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hWt, Matrix.mul_assoc]
  have hInvt : (N⁻¹)ᵀ = N⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hNt]
  have hDW : D * W = 1 := by
    have hne (e : Ed) : var e ≠ 0 := (hvar e).ne'
    simp [D, W, Matrix.diagonal_mul_diagonal, hne]
  have hleft : A₀ * B = 1 := by
    calc
      _ = N⁻¹ * N := by simp only [A₀, N, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ hN
  have hright : D * A₀ᵀ = B * N⁻¹ := by
    simp only [A₀, Matrix.transpose_mul, hWt, hInvt, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, hDW, Matrix.one_mul]
  have hcross (X : Matrix F Ed ℝ) (hX : X * B = 1) : X * D * A₀ᵀ = N⁻¹ := by
    rw [Matrix.mul_assoc, hright, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  have hcov := hcross A₀ hleft
  have hmixed := hcross A hA
  have hmixed' : A₀ * D * Aᵀ = N⁻¹ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt, hInvt,
      Matrix.mul_assoc] using congrArg Matrix.transpose hmixed
  refine ⟨hleft, hcov, ?_⟩
  have hdiff :
      (A - A₀) * D * (A - A₀)ᵀ = A * D * Aᵀ - N⁻¹ := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hmixed, hmixed', hcov]
    abel
  rw [← hdiff]
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun e => (hvar e).le
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (A - A₀)

theorem gls_zero_residual_iff : Spec2.gls_zero_residual_iff := by
  intro V Ed _ _ _ src dst r var phi F hvar hn
  constructor
  · intro hz
    exact ⟨phi, fun _ _ => rfl, fun e => sub_eq_zero.mp (hz e)⟩
  · rintro ⟨psi, hg, hr⟩
    have hpsi : chi2 src dst r var psi = 0 := by simp [chi2, Gls.residual, hr]
    have hle := gls_normal_equations_optimal src dst r var phi F hvar hn psi hg
    rw [hpsi] at hle
    have hnonneg (e : Ed) : 0 ≤ Gls.residual src dst r phi e ^ 2 / var e :=
      div_nonneg (sq_nonneg _) (hvar e).le
    have hchi : chi2 src dst r var phi = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun e _ => hnonneg e)
    intro e
    have hz : Gls.residual src dst r phi e ^ 2 / var e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hchi e (Finset.mem_univ e)
    have hsq := congrArg (fun x : ℝ => x * var e) hz
    rwa [div_mul_cancel₀ _ (hvar e).ne', zero_mul, pow_two, mul_self_eq_zero] at hsq

theorem gls_conservative_zero_holonomy : Spec2.gls_conservative_zero_holonomy := by
  intro V Ed src dst r psi n walk e s hr hs hclosed
  calc
    _ = ∑ i ∈ Finset.range n, (psi (walk (i + 1)) - psi (walk i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hr]
      rcases hs i (Finset.mem_range.mp hi) with ⟨hsgn, hsrc, hdst⟩ | ⟨hsgn, hdst, hsrc⟩
      · rw [hsgn, hsrc, hdst, one_mul]
      · rw [hsgn, hsrc, hdst]
        ring
    _ = psi (walk n) - psi (walk 0) := Finset.sum_range_sub (fun i => psi (walk i)) n
    _ = 0 := by rw [hclosed, sub_self]

theorem gls_triangle_witness : Spec2.gls_triangle_witness := by
  refine ⟨![0, 1, 0], ![1, 2, 2], ![0, 2 / 3, 4 / 3], ?_, ?_, ?_⟩
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;>
      norm_num [normalAt, Gls.residual, inc, Fin.sum_univ_three, Fin.ext_iff]
  · rfl
  · norm_num [chi2, Gls.residual, Fin.sum_univ_three]

end CascadeVNext
