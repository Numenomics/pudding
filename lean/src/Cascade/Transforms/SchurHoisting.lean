import Cascade.Specs.EnginePhase1Spec

/-!
# Constant-basis hoisting and Gaussian elimination

The hoisted statistics recover the row-wise quadratic. Cholesky coordinates
factor its Gaussian integral, and the Woodbury and determinant identities give
the corresponding dense marginal.
-/

noncomputable section

namespace CascadeVNext.SchurHoisting

open CascadeVNext Schur Matrix MeasureTheory
open scoped BigOperators ENNReal

theorem hoist_stats : Spec.hoist_stats := by
  unfold Spec.hoist_stats
  intro n p A y
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · ext i j
    simp only [hoist, Matrix.mul_apply, Matrix.transpose_apply]
    split
    · rfl
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · funext i
    simp [hoist, Matrix.mulVec, dotProduct]

private theorem sum_mask {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℝ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem sum_comm_three {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (f : ι → κ → ρ → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem hoisted_eq_per_row : Spec.hoisted_eq_per_row := by
  unfold Spec.hoisted_eq_per_row
  intro n p d A y o sigma cols x
  let tau := (sigma ^ 2)⁻¹
  let u (r : Fin n) := y r - o
  let f (r : Fin n) (j : Fin p) := if cols j = none then A r j * x j else 0
  let G (j k : Fin p) := ∑ r, A r j * A r k
  let g (j : Fin p) := (hoist A y).aty j - o * (hoist A y).at1 j
  have hG j k : (hoist A y).gram j k = G j k :=
    congrFun (congrFun (hoist_stats n p A y).1 j) k
  have hg j : g j = ∑ r, A r j * u r := by
    change (∑ r, A r j * y r) - o * (∑ r, A r j) = _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [u]
    ring
  have hfree j : (∑ m, if cols m = none then G j m * x m else 0) =
      ∑ r, A r j * (∑ m, f r m) := by
    simp only [G, Finset.sum_mul, ← sum_mask]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : cols m = none
    · simp [f, hm, mul_assoc]
    · simp [f, hm]
  have hbase : (hoist A y).yty - o * (2 * (hoist A y).sumY) + o ^ 2 * n =
      ∑ r, u r ^ 2 := by
    change (∑ r, y r * y r) - o * (2 * (∑ r, y r)) + o ^ 2 * n = _
    rw [show o ^ 2 * (n : ℝ) = ∑ _ : Fin n, o ^ 2 by simp [mul_comm]]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [u]
    ring
  have hcross : (∑ j, if cols j = none then 2 * (x j * g j) else 0) =
      ∑ r, 2 * u r * (∑ j, f r j) := by
    simp only [hg, Finset.mul_sum, ← sum_mask]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : cols j = none
    · simp only [f, hj, ite_true]
      ring
    · simp [f, hj]
  have hsq : (∑ j, ∑ k, if cols j = none ∧ cols k = none then G j k * (x j * x k) else 0) =
      ∑ r, (∑ j, f r j) ^ 2 := by
    simp only [G, Finset.sum_mul, ← sum_mask]
    rw [sum_comm_three]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_two, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hj : cols j = none <;> by_cases hk : cols k = none
    · simp only [hj, hk, and_self, ite_true, f]
      ring
    all_goals simp [f, hj, hk]
  have hrest :
      (hoist A y).yty - o * (2 * (hoist A y).sumY) + o ^ 2 * n -
        (∑ j, if cols j = none then 2 * (x j * g j) else 0) +
        (∑ j, ∑ k, if cols j = none ∧ cols k = none then G j k * (x j * x k) else 0) =
        ∑ r, (rowR0 A y (fun _ => o) cols x r) ^ 2 := by
    rw [hbase, hcross, hsq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    change u r ^ 2 - 2 * u r * (∑ j, f r j) + (∑ j, f r j) ^ 2 =
      (u r - ∑ j, f r j) ^ 2
    ring
  suffices (hoisted (hoist A y) n o sigma cols x).P =
      (perRow A y (fun _ => o) (.sharedSigma sigma) cols x).P ∧
      (hoisted (hoist A y) n o sigma cols x).b =
      (perRow A y (fun _ => o) (.sharedSigma sigma) cols x).b ∧
      (hoisted (hoist A y) n o sigma cols x).c =
      (perRow A y (fun _ => o) (.sharedSigma sigma) cols x).c by
    generalize hoisted (hoist A y) n o sigma cols x = lhs at *
    generalize perRow A y (fun _ => o) (.sharedSigma sigma) cols x = rhs at *
    obtain ⟨hl, hm, hr⟩ := this
    cases lhs
    cases rhs
    congr
  refine ⟨?_, ?_, ?_⟩
  · ext k l
    change (∑ j, ∑ m, if cols j = some k ∧ cols m = some l
        then tau * (hoist A y).gram j m else 0) =
      ∑ r, ∑ j, ∑ m, if cols j = some k ∧ cols m = some l
        then tau * (-(A r j)) * (-(A r m)) else 0
    simp only [hG, G, Finset.mul_sum, ← sum_mask]
    rw [sum_comm_three]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  · funext k
    change (∑ j, if cols j = some k then
      tau * (g j - ∑ m, if cols m = none then (hoist A y).gram j m * x m else 0) else 0) =
      ∑ r, ∑ j, if cols j = some k then
        (0 - tau * rowR0 A y (fun _ => o) cols x r) * (-(A r j)) else 0
    simp only [hG, hg, hfree, ← Finset.sum_sub_distrib, Finset.mul_sum, ← sum_mask]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    split
    · rw [← Finset.mul_sum]
      change tau * (A r j * u r - A r j * (∑ m, f r m)) =
        (0 - tau * (u r - ∑ m, f r m)) * (-(A r j))
      ring
    · rfl
  · change -(n * Real.log sigma) - n * halfLn2Pi - 0.5 * (tau * _) =
      ∑ r, (-Real.log sigma - halfLn2Pi + 0 * rowR0 A y (fun _ => o) cols x r -
        0.5 * (tau * rowR0 A y (fun _ => o) cols x r ^ 2))
    simp only [hG]
    change -(n * Real.log sigma) - n * halfLn2Pi - 0.5 * (tau *
      ((hoist A y).yty - o * (2 * (hoist A y).sumY) + o ^ 2 * n -
        (∑ j, if cols j = none then 2 * (x j * g j) else 0) +
        (∑ j, ∑ k, if cols j = none ∧ cols k = none then G j k * (x j * x k) else 0))) = _
    rw [hrest]
    simp only [zero_mul, add_zero, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    ring

private theorem sum_columns {p d : ℕ} (a : Fin p → ℝ)
    (cols : Fin p → Option (Fin d)) (w : Fin d → ℝ) :
    (∑ k, (∑ j, if cols j = some k then a j else 0) * w k) =
      ∑ j, if cols j = none then 0 else a j * theta cols (fun _ => 0) w j := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases h : cols j with
  | none => simp
  | some k =>
    simp [theta, h, eq_comm, ite_mul]

theorem per_row_eq_loglik : Spec.per_row_eq_loglik := by
  unfold Spec.per_row_eq_loglik
  intro n p d A y off noise cols x w
  let q := perRow A y off noise cols x
  let r0 := rowR0 A y off cols x
  let a (r : Fin n) (k : Fin d) := ∑ j, if cols j = some k then A r j else 0
  let t (r : Fin n) := ∑ k, a r k * w k
  have hres r : y r - off r - ∑ j, A r j * theta cols x w j = r0 r - t r := by
    dsimp only [r0, rowR0, t, a]
    rw [sum_columns]
    have hsplit : (∑ j, A r j * theta cols x w j) =
        (∑ j, if cols j = none then A r j * x j else 0) +
        (∑ j, if cols j = none then 0 else A r j * theta cols (fun _ => 0) w j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by cases h : cols j <;> simp [theta, h]
    rw [hsplit]
    ring
  have hb k : q.b k = ∑ r, noise.gamma r * r0 r * a r k := by
    change (∑ r, ∑ j, if cols j = some k then
      (0 - noise.gamma r * r0 r) * (-(A r j)) else 0) = _
    apply Finset.sum_congr rfl
    intro r _
    simp only [a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : cols j = some k <;> simp [hj]
  have hp k l : q.P k l = ∑ r, noise.gamma r * (a r k * a r l) := by
    change (∑ r, ∑ j, ∑ m, if cols j = some k ∧ cols m = some l
      then noise.gamma r * (-(A r j)) * (-(A r m)) else 0) = _
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [a]
    rw [Fintype.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro m _
    by_cases hj : cols j = some k <;> by_cases hm : cols m = some l <;>
      simp [hj, hm, mul_assoc]
  have hlinear : q.b ⬝ᵥ w = ∑ r, noise.gamma r * r0 r * t r := by
    simp only [dotProduct, hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    simp only [t, Finset.mul_sum, mul_assoc]
  have hquad : w ⬝ᵥ q.P *ᵥ w = ∑ r, noise.gamma r * (t r) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, hp, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_three]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_two]
    dsimp only [t]
    rw [Fintype.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change q.eval w = _
  rw [Quadratic.eval, hlinear, hquad]
  simp only [hres]
  change (∑ r, (noise.alpha r + 0 * r0 r - 0.5 * (noise.gamma r * r0 r ^ 2))) +
    (∑ r, noise.gamma r * r0 r * t r) -
    0.5 * (∑ r, noise.gamma r * t r ^ 2) = _
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem hoisted_eq_full_likelihood : Spec.hoisted_eq_full_likelihood := by
  unfold Spec.hoisted_eq_full_likelihood
  intro n p d A y o sigma cols x w
  rw [hoisted_eq_per_row, per_row_eq_loglik]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Noise.alpha, Noise.gamma, normalLpdf, div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem gaussian_conditional_mean : Spec.gaussian_conditional_mean := by
  unfold Spec.gaussian_conditional_mean
  intro d q L yv mu hL hy hmu
  rw [hL.2.2, ← Matrix.mulVec_mulVec, hmu, hy]

private theorem cholesky_linear {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → ℝ) : (L *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Lᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem cholesky_quad {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) : w ⬝ᵥ (L * Lᵀ) *ᵥ w = (Lᵀ *ᵥ w) ⬝ᵥ (Lᵀ *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem dot_self_sub {d : ℕ} (u v : Fin d → ℝ) :
    (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (v ⬝ᵥ u) + v ⬝ᵥ v := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm u v]
  ring

theorem gaussian_conditional_density : Spec.gaussian_conditional_density := by
  unfold Spec.gaussian_conditional_density
  intro d q L yv mu hL hy hmu w
  rw [← Real.exp_sub]
  congr 1
  unfold Quadratic.eval marginalLogDensity condLogDensity
  rw [hL.2.2, ← hy, cholesky_linear, cholesky_quad, cholesky_quad,
    Matrix.mulVec_sub, hmu, dot_self_sub]
  simp only [dotProduct, pow_two]
  ring

private theorem integral_gaussian_tilt (a : ℝ) :
    ∫ t : ℝ, Real.exp (a * t - t ^ 2 / 2) = Real.exp (halfLn2Pi + a ^ 2 / 2) := by
  have hcomplete (t : ℝ) :
      a * t - t ^ 2 / 2 = a ^ 2 / 2 + (-(1 / 2 : ℝ)) * (t - a) ^ 2 := by ring
  simp_rw [hcomplete, Real.exp_add]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) a,
    integral_gaussian]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hscale : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [hscale, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi, ← Real.exp_add, halfLn2Pi, ← Real.exp_add]
  congr 1
  ring

theorem gaussian_marginal : Spec.gaussian_marginal := by
  unfold Spec.gaussian_marginal
  intro d q L yv hL hy
  let f (u : Fin d → ℝ) := Real.exp (q.c + ∑ i, (yv i * u i - u i ^ 2 / 2))
  have hdet : Lᵀ.det = ∏ i, L i i := by
    rw [Matrix.det_transpose, Matrix.det_of_isLowerTriangular L hL.1]
  have hpos : 0 < Lᵀ.det := hdet ▸ Finset.prod_pos (fun i _ => hL.2.1 i)
  have heval (w : Fin d → ℝ) : Real.exp (q.eval w) = f (Matrix.toLin' Lᵀ w) := by
    unfold Quadratic.eval
    rw [← hy, hL.2.2, cholesky_linear, cholesky_quad]
    change Real.exp (q.c + yv ⬝ᵥ (Lᵀ *ᵥ w) -
      0.5 * ((Lᵀ *ᵥ w) ⬝ᵥ (Lᵀ *ᵥ w))) = f (Lᵀ *ᵥ w)
    dsimp only [f]
    congr 1
    simp only [dotProduct, pow_two, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hmf : Continuous f := by dsimp only [f]; fun_prop
  have hlin : Measurable (Matrix.toLin' Lᵀ : (Fin d → ℝ) → Fin d → ℝ) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  simp_rw [heval]
  rw [← integral_map hlin.aemeasurable hmf.measurable.aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hpos.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hpos), smul_eq_mul]
  have hfactor (u : Fin d → ℝ) :
      f u = Real.exp q.c * ∏ i, Real.exp (yv i * u i - u i ^ 2 / 2) := by
    dsimp only [f]
    rw [Real.exp_add, Real.exp_sum]
  simp_rw [hfactor]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i (t : ℝ) => Real.exp (yv i * t - t ^ 2 / 2))]
  simp_rw [integral_gaussian_tilt]
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_log hpos, ← Real.exp_neg, ← Real.exp_add]
  have hlog : Real.log Lᵀ.det = ∑ i, Real.log (L i i) := by
    rw [hdet, Real.log_prod (fun i _ => (hL.2.1 i).ne')]
  rw [hlog]
  congr 1
  simp only [marginalLogDensity, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  ring

theorem gaussian_conditional_normalized : Spec.gaussian_conditional_normalized := by
  unfold Spec.gaussian_conditional_normalized
  intro d L mu htri hdiag
  let yv := Lᵀ *ᵥ mu
  let c := -(0.5 * (∑ i, yv i ^ 2)) - d * halfLn2Pi + ∑ i, Real.log (L i i)
  let q : Quadratic d := ⟨L * Lᵀ, L *ᵥ yv, c⟩
  have hL : IsCholesky L q.P := ⟨htri, hdiag, rfl⟩
  have hm : marginalLogDensity q.c yv L = 0 := by
    dsimp [marginalLogDensity, q, c]
    ring
  have hcond (w : Fin d → ℝ) : Real.exp (condLogDensity L mu w) = Real.exp (q.eval w) := by
    simpa only [hm, Real.exp_zero, div_one] using
      (gaussian_conditional_density d q L yv mu hL rfl rfl w).symm
  simp_rw [hcond]
  rw [gaussian_marginal d q L yv hL rfl, hm, Real.exp_zero]

theorem woodbury_inverse : Spec.woodbury_inverse := by
  unfold Spec.woodbury_inverse
  intro n p Phi N Gam Q hNG hQ hP
  let P := Q + Phiᵀ * Gam * Phi
  let S := N + Phi * Q⁻¹ * Phiᵀ
  change S * (Gam - Gam * Phi * P⁻¹ * Phiᵀ * Gam) = 1
  have hQP : Phi * Q⁻¹ * P = Phi + Phi * Q⁻¹ * (Phiᵀ * Gam * Phi) := by
    rw [show P = Q + Phiᵀ * Gam * Phi from rfl, Matrix.mul_add,
      Matrix.mul_assoc Phi, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
  have hSP : S * (Gam * Phi) = Phi * Q⁻¹ * P := by
    calc
      S * (Gam * Phi) = (N * Gam) * Phi + Phi * Q⁻¹ * (Phiᵀ * Gam * Phi) := by
        dsimp only [S]
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      _ = Phi * Q⁻¹ * P := by rw [hNG, Matrix.one_mul, hQP]
  calc
    S * (Gam - Gam * Phi * P⁻¹ * Phiᵀ * Gam)
        = S * Gam - ((S * (Gam * Phi)) * P⁻¹) * Phiᵀ * Gam := by
      rw [mul_sub]
      simp only [Matrix.mul_assoc]
    _ = S * Gam - (Phi * Q⁻¹) * Phiᵀ * Gam := by
      rw [hSP, Matrix.mul_assoc (Phi * Q⁻¹) P, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = 1 := by dsimp only [S]; rw [add_mul, hNG, add_sub_cancel_right]

theorem woodbury_quadform : Spec.woodbury_quadform := by
  unfold Spec.woodbury_quadform
  intro n p Phi N Gam Q y hNG hGam hQ hP
  have hinv := Matrix.inv_eq_right_inv (woodbury_inverse n p Phi N Gam Q hNG hQ hP)
  rw [hinv, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec y, ← Matrix.mulVec_transpose, hGam,
    Matrix.dotProduct_mulVec (Gam *ᵥ y) Phi, ← Matrix.mulVec_transpose]

theorem woodbury_det : Spec.woodbury_det := by
  unfold Spec.woodbury_det
  intro n p Phi N Gam Q hNG hQ
  let A := Gam * Phi
  let B := Q⁻¹ * Phiᵀ
  have hleft : N + Phi * Q⁻¹ * Phiᵀ = N * (1 + A * B) := by
    rw [mul_add, mul_one]
    dsimp only [A, B]
    congr 1
    rw [← Matrix.mul_assoc N, ← Matrix.mul_assoc N Gam, hNG, Matrix.one_mul, Matrix.mul_assoc]
  have hright : 1 + B * A = Q⁻¹ * (Q + Phiᵀ * Gam * Phi) := by
    dsimp only [A, B]
    rw [mul_add, Matrix.nonsing_inv_mul _ hQ]
    simp only [Matrix.mul_assoc]
  rw [hleft, Matrix.det_mul, Matrix.det_one_add_mul_comm, hright, Matrix.det_mul]
  have hdet := congrArg Matrix.det (Matrix.nonsing_inv_mul Q hQ)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  calc
    N.det * (Q⁻¹.det * (Q + Phiᵀ * Gam * Phi).det) * Q.det
        = N.det * (Q + Phiᵀ * Gam * Phi).det * (Q⁻¹.det * Q.det) := by ring
    _ = N.det * (Q + Phiᵀ * Gam * Phi).det := by rw [hdet, mul_one]

theorem gp_f_collapse : Spec.gp_f_collapse := by
  unfold Spec.gp_f_collapse
  intro n K N Gam y hNG hGam hK hP
  have h := woodbury_quadform n n (1 : Matrix (Fin n) (Fin n) ℝ) N Gam K⁻¹ y
    hNG hGam (Matrix.isUnit_nonsing_inv_det _ hK) (by simpa using hP)
  simpa [Matrix.nonsing_inv_nonsing_inv K hK] using h

theorem hoisted_schur_eq_dense_marginal : Spec.hoisted_schur_eq_dense_marginal := by
  unfold Spec.hoisted_schur_eq_dense_marginal
  intro n p Phi y sigma Q hsigma hQ hP
  obtain ⟨hgram, haty, _, hyty, _⟩ := hoist_stats n p Phi y
  rw [hgram] at hP
  rw [hgram, haty, hyty]
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let N := sigma ^ 2 • I
  let Gam := (sigma ^ 2)⁻¹ • I
  let S := N + Phi * Q⁻¹ * Phiᵀ
  let P := Q + (sigma ^ 2)⁻¹ • (Phiᵀ * Phi)
  have hvar : 0 < sigma ^ 2 := pow_pos hsigma _
  have hNG : N * Gam = 1 := by
    simp [N, Gam, I, smul_smul, hvar.ne']
  have hGam : Gamᵀ = Gam := by simp [Gam, I]
  have hgram' : Phiᵀ * Gam * Phi = (sigma ^ 2)⁻¹ • (Phiᵀ * Phi) := by
    simp [Gam, I, Matrix.smul_mul, Matrix.mul_smul]
  have hy' : Phiᵀ *ᵥ (Gam *ᵥ y) = (sigma ^ 2)⁻¹ • (Phiᵀ *ᵥ y) := by
    simp [Gam, I, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.ne'
  have hquad := woodbury_quadform n p Phi N Gam Q y hNG hGam hQunit
    (by rw [hgram']; exact isUnit_iff_ne_zero.mpr hP.ne')
  rw [hy', hgram'] at hquad
  have hyGam : y ⬝ᵥ Gam *ᵥ y = (sigma ^ 2)⁻¹ * (y ⬝ᵥ y) := by
    simp [Gam, I, Matrix.smul_mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [hyGam] at hquad
  have hdet := woodbury_det n p Phi N Gam Q hNG hQunit
  rw [hgram'] at hdet
  change S.det * Q.det = N.det * P.det at hdet
  have hdetN : N.det = (sigma ^ 2) ^ n := by simp [N, I]
  have hlog : Real.log S.det = 2 * n * Real.log sigma + Real.log P.det - Real.log Q.det := by
    rw [show S.det = N.det * P.det / Q.det from (eq_div_iff hQ.ne').2 hdet,
      hdetN, Real.log_div (mul_ne_zero (pow_ne_zero n hvar.ne') hP.ne') hQ.ne',
      Real.log_mul (pow_ne_zero _ hvar.ne') hP.ne', Real.log_pow, Real.log_pow]
    ring
  change -(n * Real.log sigma) - n * halfLn2Pi - 0.5 * ((sigma ^ 2)⁻¹ * (y ⬝ᵥ y)) +
      0.5 * (((sigma ^ 2)⁻¹ • (Phiᵀ *ᵥ y)) ⬝ᵥ P⁻¹ *ᵥ ((sigma ^ 2)⁻¹ • (Phiᵀ *ᵥ y))) -
      0.5 * Real.log P.det + 0.5 * Real.log Q.det =
      -(n * halfLn2Pi) - 0.5 * (y ⬝ᵥ S⁻¹ *ᵥ y) - 0.5 * Real.log S.det
  rw [hlog, ← hquad]
  ring

end CascadeVNext.SchurHoisting
