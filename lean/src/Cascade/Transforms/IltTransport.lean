import Cascade.Specs.EnginePhase2Spec
import Cascade.Transforms.OrdinalAndWalls

/-!
# Interior Laplace Transport and wall charts

Proofs of the §4 ILT and wall-chart targets of `Phase2Spec.lean`
(`numenomics-vnext/src/ilt_csir.rs`): positivity and the exact prior-dominated form of the
anchor scales, the affine anchor map `x = m(phi) + S(phi) B eps` and its inverse, the
bijectivity and block-triangular Jacobian of the joint map, the exact log-determinant and
change of variables, the `scales_grad` derivative, the one-sided exponential wall chart, and
the composition of the Phase 1 sigmoid wall chart with the anchor map.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Ilt

variable {d p : ℕ}

/-- The anchor scales are strictly positive. -/
lemma scale_pos (a : Anchor d p) (phi : Fin p → ℝ) (k : Fin d) (hk : 0 < a.hDiag k) :
    0 < a.scale phi k := by
  unfold Anchor.scale
  split_ifs with h
  · exact one_pos
  · have hA : 0 < a.hAt phi k := by
      by_contra h'
      exact h (Or.inr h')
    exact Real.sqrt_pos.mpr (div_pos hk hA)

lemma scale_ne_zero (a : Anchor d p) (phi : Fin p → ℝ) (hv : a.Valid) (k : Fin d) :
    a.scale phi k ≠ 0 :=
  (scale_pos a phi k (hv.1 k)).ne'

/-- The anchor map is affine with linear part `S(phi) B`. -/
lemma xOf_eq (a : Anchor d p) (phi : Fin p → ℝ) (eps : Fin d → ℝ) :
    a.xOf phi eps
      = fun k => a.predict phi k + ((Matrix.diagonal (a.scale phi) * a.cholCov) *ᵥ eps) k := by
  funext k
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rfl

/-- `eps_of` and `x_of` are mutually inverse. -/
lemma epsOf_xOf (a : Anchor d p) (phi : Fin p → ℝ) (hv : a.Valid) (eps : Fin d → ℝ) :
    a.epsOf phi (a.xOf phi eps) = eps := by
  have h : (fun k => (a.xOf phi eps k - a.predict phi k) / a.scale phi k)
      = a.cholCov *ᵥ eps := by
    funext k
    simp only [Anchor.xOf, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (scale_ne_zero a phi hv k)
  unfold Anchor.epsOf
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hv.2, Matrix.one_mulVec]

lemma xOf_epsOf (a : Anchor d p) (phi : Fin p → ℝ) (hv : a.Valid) (x : Fin d → ℝ) :
    a.xOf phi (a.epsOf phi x) = x := by
  funext k
  simp only [Anchor.xOf, Anchor.epsOf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv.2,
    Matrix.one_mulVec]
  rw [mul_div_cancel₀ _ (scale_ne_zero a phi hv k)]
  ring

/-- `ln |det(diag(s) B)| = Σ ln s_k + ln |det B|` for positive `s` and invertible `B`. -/
lemma log_abs_det_diagonal_mul {n : ℕ} (s : Fin n → ℝ) (hs : ∀ k, 0 < s k)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    Real.log |(Matrix.diagonal s * B).det| = ∑ k, Real.log (s k) + Real.log |B.det| := by
  have hprod : 0 < ∏ k, s k := Finset.prod_pos fun k _ => hs k
  rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_of_pos hprod,
    Real.log_mul hprod.ne' (abs_pos.mpr hB).ne', Real.log_prod fun k _ => (hs k).ne']

/-- Splitting off the `j` term of `h_k(update phi j t)`. -/
lemma hAt_update (a : Anchor d p) (phi : Fin p → ℝ) (k : Fin d) (j : Fin p) (t : ℝ) :
    a.hAt (Function.update phi j t) k
      = (max (a.hDiag k - ∑ j', a.scalePrec k j') 0
          + ∑ j' ∈ Finset.univ \ {j},
              a.scalePrec k j' * Real.exp (-2 * (phi j' - a.phiBar j')))
        + a.scalePrec k j * Real.exp (-2 * (t - a.phiBar j)) := by
  have hfun : (fun j' => a.scalePrec k j'
        * Real.exp (-2 * (Function.update phi j t j' - a.phiBar j')))
      = Function.update (fun j' => a.scalePrec k j' * Real.exp (-2 * (phi j' - a.phiBar j')))
          j (a.scalePrec k j * Real.exp (-2 * (t - a.phiBar j))) := by
    funext j'
    by_cases h : j' = j
    · subst h
      simp
    · simp [Function.update_of_ne h]
  unfold Anchor.hAt
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j)]
  ring

/-- With non-negative `b_kj`, one of them positive, `h_k(phi) > 0` everywhere. -/
lemma hAt_pos (a : Anchor d p) (psi : Fin p → ℝ) (k : Fin d)
    (hb : ∀ j', 0 ≤ a.scalePrec k j') (j0 : Fin p) (hj0 : 0 < a.scalePrec k j0) :
    0 < a.hAt psi k := by
  unfold Anchor.hAt
  have hsum : 0 < ∑ j, a.scalePrec k j * Real.exp (-2 * (psi j - a.phiBar j)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hb j) (Real.exp_pos _).le)
      ⟨j0, Finset.mem_univ _, mul_pos hj0 (Real.exp_pos _)⟩
  exact add_pos_of_nonneg_of_pos (le_max_right _ _) hsum

end Ilt

/-! ## The anchor map -/

theorem ilt_scale_pos : Spec2.ilt_scale_pos := by
  intro d p a phi k hk
  exact Ilt.scale_pos a phi k hk

theorem ilt_scale_prior_dominated : Spec2.ilt_scale_prior_dominated := by
  intro d p a phi k j hk hkj hz
  have hsum : ∑ j', a.scalePrec k j' = a.hDiag k := by
    rw [Finset.sum_eq_single j (fun j' _ hj' => hz j' hj')
      (fun h => absurd (Finset.mem_univ j) h), hkj]
  have hsum2 : ∑ j', a.scalePrec k j' * Real.exp (-2 * (phi j' - a.phiBar j'))
      = a.hDiag k * Real.exp (-2 * (phi j - a.phiBar j)) := by
    rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [hz j' hj', zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), hkj]
  have hA : a.hAt phi k = a.hDiag k * Real.exp (-2 * (phi j - a.phiBar j)) := by
    unfold Ilt.Anchor.hAt
    rw [hsum, hsum2, sub_self, max_self, zero_add]
  have hApos : 0 < a.hAt phi k := hA ▸ mul_pos hk (Real.exp_pos _)
  have hsq : (Real.exp (-2 * (phi j - a.phiBar j)))⁻¹
      = Real.exp (phi j - a.phiBar j) ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold Ilt.Anchor.scale
  rw [ite_eq_right, hA, div_mul_cancel_left₀ hk.ne', hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rintro (h | h)
  · exact absurd (hkj ▸ h j) (not_le.mpr hk)
  · exact h hApos

theorem ilt_x_affine : Spec2.ilt_x_affine := by
  intro d p a phi eps
  exact Ilt.xOf_eq a phi eps

theorem ilt_eps_x_inverse : Spec2.ilt_eps_x_inverse := by
  intro d p a phi hv
  exact ⟨Ilt.epsOf_xOf a phi hv, Ilt.xOf_epsOf a phi hv⟩

theorem ilt_joint_bijective : Spec2.ilt_joint_bijective := by
  intro d p a hv
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun z => (z.1, a.epsOf z.1 z.2), fun z => ?_, fun z => ?_⟩
  · exact Prod.ext rfl (Ilt.epsOf_xOf a z.1 hv z.2)
  · exact Prod.ext rfl (Ilt.xOf_epsOf a z.1 hv z.2)

theorem ilt_block_jacobian_det : Spec2.ilt_block_jacobian_det := by
  intro d p s B C
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_mul,
    Matrix.det_diagonal]

theorem ilt_log_det : Spec2.ilt_log_det := by
  intro d p a phi hv
  exact Ilt.log_abs_det_diagonal_mul _ (fun k => Ilt.scale_pos a phi k (hv.1 k)) _
    hv.2.ne_zero

theorem ilt_pullback_integral : Spec2.ilt_pullback_integral := by
  intro d p a phi hv f
  set M := Matrix.diagonal (a.scale phi) * a.cholCov with hM
  have hdetM : M.det = (∏ k, a.scale phi k) * a.cholCov.det := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hx : a.xOf phi = fun eps => a.predict phi + L eps := by
    funext eps k
    rw [Ilt.xOf_eq]
    simp [L, hM]
  have hderiv : ∀ x ∈ (Set.univ : Set (Fin d → ℝ)),
      HasFDerivWithinAt (a.xOf phi) L Set.univ x := by
    intro x _
    rw [hx]
    exact (L.hasFDerivAt.const_add _).hasFDerivWithinAt
  have hinj : Set.InjOn (a.xOf phi) Set.univ := fun x _ y _ h => by
    rw [← Ilt.epsOf_xOf a phi hv x, h, Ilt.epsOf_xOf a phi hv y]
  have himg : a.xOf phi '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun x => ⟨_, Ilt.xOf_epsOf a phi hv x⟩
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hderiv
    hinj f
  rw [himg, Measure.restrict_univ] at key
  have hL : L.det = M.det := by
    simp [L, LinearMap.det_toLin']
  rw [key, ← hdetM, hL]
  simp only [smul_eq_mul]
  exact integral_const_mul _ _

theorem ilt_dln_scale : Spec2.ilt_dln_scale := by
  intro d p a phi k j hk hb
  by_cases hall : ∀ j', a.scalePrec k j' ≤ 0
  · have hfun : (fun t => Real.log (a.scale (Function.update phi j t) k)) = fun _ => 0 := by
      funext t
      simp only [Ilt.Anchor.scale, ite_eq_left (Or.inl hall), Real.log_one]
    rw [hfun]
    simp only [Ilt.Anchor.dlnScale, ite_eq_left (Or.inl hall)]
    exact hasDerivAt_const _ _
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have hpos : ∀ psi, 0 < a.hAt psi k := fun psi => Ilt.hAt_pos a psi k hb j0 hj0
    have hnot : ∀ psi, ¬((∀ j', a.scalePrec k j' ≤ 0) ∨ ¬ 0 < a.hAt psi k) := by
      rintro psi (h | h)
      · exact absurd (h j0) (not_le.mpr hj0)
      · exact h (hpos psi)
    set C := max (a.hDiag k - ∑ j', a.scalePrec k j') 0
      + ∑ j' ∈ Finset.univ \ {j}, a.scalePrec k j' * Real.exp (-2 * (phi j' - a.phiBar j'))
    have hg : (fun t => a.hAt (Function.update phi j t) k)
        = fun t => C + a.scalePrec k j * Real.exp (-2 * (t - a.phiBar j)) := by
      funext t
      exact Ilt.hAt_update a phi k j t
    have hgd : HasDerivAt (fun t => a.hAt (Function.update phi j t) k)
        (a.scalePrec k j * (Real.exp (-2 * (phi j - a.phiBar j)) * (-2 * 1))) (phi j) := by
      rw [hg]
      exact ((((hasDerivAt_id (phi j)).sub_const (a.phiBar j)).const_mul (-2)).exp.const_mul
        (a.scalePrec k j)).const_add C
    have hval : a.hAt (Function.update phi j (phi j)) k = a.hAt phi k := by
      rw [Function.update_eq_self]
    have hlog := hgd.log (hval ▸ (hpos phi).ne')
    have hfin := ((hasDerivAt_const (phi j) (Real.log (a.hDiag k))).sub hlog).div_const 2
    have hfun : (fun t => Real.log (a.scale (Function.update phi j t) k))
        = fun t => (Real.log (a.hDiag k) - Real.log (a.hAt (Function.update phi j t) k)) / 2 := by
      funext t
      rw [Ilt.Anchor.scale, ite_eq_right (hnot _), Real.log_sqrt (div_pos hk (hpos _)).le,
        Real.log_div hk.ne' (hpos _).ne']
    rw [hfun]
    convert hfin using 1
    rw [Ilt.Anchor.dlnScale, ite_eq_right (hnot phi), hval]
    field_simp
    ring

theorem ilt_anchor_valid_witness : Spec2.ilt_anchor_valid_witness := by
  refine ⟨⟨0, 0, 0, !![1, 0; 1, 1], fun _ => 1, !![1; 0]⟩, ⟨fun _ => one_pos, ?_⟩, ?_, ?_⟩
  · simp [Matrix.det_fin_two_of]
  · simp
  · have hA : Ilt.Anchor.hAt ⟨0, 0, 0, !![1, 0; 1, 1], fun _ => 1, !![1; 0]⟩
        (fun _ => 1) 0 = Real.exp (-2) := by
      simp [Ilt.Anchor.hAt]
    have hb : ¬ ∀ j, (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) 0 j ≤ 0 := by
      intro h
      have := h 0
      norm_num at this
    unfold Ilt.Anchor.scale
    rw [ite_eq_right (by
      rintro (h | h)
      · exact hb h
      · exact h (hA ▸ Real.exp_pos _)), hA]
    intro h
    rw [Real.sqrt_eq_one, one_div, inv_eq_one, Real.exp_eq_one_iff] at h
    norm_num at h

/-! ## The exponential wall chart -/

theorem exp_wall_bijection : Spec2.exp_wall_bijection := by
  intro m
  refine ⟨fun u _ => ?_, fun u _ v _ h => ?_, fun y hy => ?_⟩
  · show m - Real.exp u < m
    linarith [Real.exp_pos u]
  · exact Real.exp_injective (sub_right_injective h)
  · refine ⟨Real.log (m - y), Set.mem_univ _, ?_⟩
    show m - Real.exp (Real.log (m - y)) = y
    rw [Real.exp_log (sub_pos.mpr hy)]
    ring

theorem exp_wall_deriv : Spec2.exp_wall_deriv := by
  intro m u
  refine ⟨(Real.hasDerivAt_exp u).const_sub m, ?_⟩
  rw [abs_neg, abs_of_pos (Real.exp_pos u), Real.log_exp]

theorem exp_wall_pullback : Spec2.exp_wall_pullback := by
  intro m f
  have hbij := exp_wall_bijection m
  have key := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    (f := Walls.ndtExp m) (f' := fun u => -Real.exp u) MeasurableSet.univ
    (fun x _ => (exp_wall_deriv m x).1.hasDerivWithinAt) hbij.injOn f
  rw [hbij.image_eq, Measure.restrict_univ] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos x)]

/-! ## Wall chart after the anchor map -/

theorem wall_ilt_composite_bijective : Spec2.wall_ilt_composite_bijective := by
  intro d p a phi m hv hm
  have hx : Set.BijOn (a.xOf phi) Set.univ Set.univ := by
    rw [Set.bijOn_univ, Function.bijective_iff_has_inverse]
    exact ⟨a.epsOf phi, Ilt.epsOf_xOf a phi hv, Ilt.xOf_epsOf a phi hv⟩
  have hw : ∀ k, Set.BijOn (Walls.ndt (m k)) Set.univ (Set.Ioo 0 (m k)) := fun k =>
    OrdinalAndWalls.wall_chart_bijection (m k) (hm k)
  have hpi : Set.BijOn (fun (x : Fin d → ℝ) (k : Fin d) => Walls.ndt (m k) (x k)) Set.univ
      (Set.univ.pi fun k => Set.Ioo 0 (m k)) := by
    refine ⟨fun x _ k _ => (hw k).mapsTo (Set.mem_univ (x k)), fun x _ y _ h => ?_,
      fun y hy => ?_⟩
    · funext k
      exact (hw k).injOn (Set.mem_univ _) (Set.mem_univ _) (congrFun h k)
    · choose x _ hx using fun k => (hw k).surjOn (hy k (Set.mem_univ k))
      exact ⟨x, Set.mem_univ _, funext hx⟩
  exact hpi.comp hx

theorem wall_ilt_log_jacobian : Spec2.wall_ilt_log_jacobian := by
  intro d p a phi m h hv hm
  have hw : ∀ k, 0 < m k * Real.sigmoid (h k) * Real.sigmoid (-h k) := fun k =>
    mul_pos (mul_pos (hm k) (Real.sigmoid_pos _)) (Real.sigmoid_pos _)
  have hs : ∀ k, 0 < a.scale phi k := fun k => Ilt.scale_pos a phi k (hv.1 k)
  have hdet : (Matrix.diagonal (a.scale phi) * a.cholCov).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_pos fun k _ => hs k).ne' hv.2.ne_zero
  rw [Ilt.log_abs_det_diagonal_mul _ hw _ hdet,
    Ilt.log_abs_det_diagonal_mul _ hs _ hv.2.ne_zero, ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_mul (mul_pos (hm k) (Real.sigmoid_pos _)).ne' (Real.sigmoid_pos _).ne',
    Real.log_mul (hm k).ne' (Real.sigmoid_pos _).ne']

end CascadeVNext
