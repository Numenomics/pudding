import Cascade.Specs.PilotSpec

/-!
# `T_qtm`: the quadratic shear

Proofs of the `T_qtm` targets of `Cascade.Spec`:
`tqtm_origin`, `tqtm_inverse`, `tqtm_volume_preserving`, `tqtm_square_form`.

Plan:
* the `foldl` of `Function.update` in `delta` is the list sum `dsum`, so coordinate `c` of
  `δ(v)` only reads `v p` for `p < c` (`delta_congr`) and `δ(t • v) = t² • δ(v)`;
* `solveV y` is the unique `v` with `v + δ(v) = y` (forward substitution);
* `D T_qtm(z) = I + Q · Dδ(Qᵀ z) · Qᵀ` with `Dδ` strictly lower-triangular, so
  `det = det (I + Dδ) = 1` by `det (1 + A B) = det (1 + B A)` and `QᵀQ = 1`.
-/

noncomputable section

open Matrix

namespace Cascade.Shear

/-! ### Folds as list sums -/

/-- A fold that adds `f e` into coordinate `key e` at each step is a list sum. -/
theorem foldl_update_add {α ι : Type*} [DecidableEq ι] (key : α → ι) (f : α → ℝ)
    (l : List α) (δ₀ : ι → ℝ) :
    l.foldl (fun δ e => Function.update δ (key e) (δ (key e) + f e)) δ₀ =
      fun c => δ₀ c + (l.map fun e => if key e = c then f e else 0).sum := by
  induction l generalizing δ₀ with
  | nil => funext c; simp
  | cons e l ih =>
    funext c
    rw [List.foldl_cons, ih]
    by_cases h : key e = c
    · subst h; simp [add_assoc]
    · simp [Function.update_of_ne (Ne.symm h), h]

/-- A fold that adds `f e` to the accumulator when `key e = c` is a list sum. -/
theorem foldl_ite_add {α ι : Type*} [DecidableEq ι] (key : α → ι) (f : α → ℝ) (c : ι)
    (l : List α) (s₀ : ℝ) :
    l.foldl (fun s e => if key e = c then s + f e else s) s₀ =
      s₀ + (l.map fun e => if key e = c then f e else 0).sum := by
  induction l generalizing s₀ with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : key e = c <;> simp [h, add_assoc]

/-- `ContDiff` of `x ↦ update (f x) i (g x)`. -/
theorem contDiff_update_fun {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [DecidableEq ι] {n : WithTop ℕ∞} {f : E → ι → ℝ} {g : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (i : ι) : ContDiff ℝ n fun x => Function.update (f x) i (g x) := by
  rw [contDiff_pi]
  intro j
  by_cases h : j = i
  · subst h; simpa using hg
  · simpa [Function.update_of_ne h] using contDiff_pi.1 hf j

/-- A matrix as a continuous linear map `x ↦ A *ᵥ x`. -/
def mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

@[simp] theorem mulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    mulVecCLM A x = A *ᵥ x := rfl

theorem toMatrix'_mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.toMatrix' (mulVecCLM A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = A := by
  rw [mulVecCLM, LinearMap.coe_toContinuousLinearMap, ← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin']

/-! ### The quadratic map `δ` -/

/-- Coordinate `c` of `δ(v)`: `Σ_{(c', p, q) ∈ l, c' = c} q v_p²`. -/
def dsum {r : ℕ} (l : List (Fin r × Fin r × ℝ)) (v : Fin r → ℝ) (c : Fin r) : ℝ :=
  (l.map fun e => if e.1 = c then e.2.2 * v e.2.1 * v e.2.1 else 0).sum

theorem dsum_congr {r : ℕ} {l : List (Fin r × Fin r × ℝ)} (hl : ∀ e ∈ l, e.2.1 < e.1)
    {v w : Fin r → ℝ} {c : Fin r} (h : ∀ p < c, v p = w p) : dsum l v c = dsum l w c := by
  unfold dsum
  congr 1
  apply List.map_congr_left
  intro e he
  split_ifs with hc
  · rw [h _ (hc ▸ hl e he)]
  · rfl

theorem dsum_smul {r : ℕ} (l : List (Fin r × Fin r × ℝ)) (t : ℝ) (v : Fin r → ℝ) (c : Fin r) :
    dsum l (t • v) c = t ^ 2 * dsum l v c := by
  induction l with
  | nil => simp [dsum]
  | cons e l ih =>
    simp only [dsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring

theorem contDiff_dsum {r : ℕ} {n : WithTop ℕ∞} (l : List (Fin r × Fin r × ℝ)) (c : Fin r) :
    ContDiff ℝ n fun v : Fin r → ℝ => dsum l v c := by
  induction l with
  | nil => simpa [dsum] using contDiff_const
  | cons e l ih =>
    simp only [dsum, List.map_cons, List.sum_cons] at ih ⊢
    refine ContDiff.add ?_ ih
    by_cases h : e.1 = c
    · simp only [h, ite_true]
      exact (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) e.2.1)).mul
        (contDiff_apply ℝ (fun _ => ℝ) e.2.1)
    · simpa only [h, ite_false] using contDiff_const

section Shear

variable {d : ℕ} (sh : QuadraticShear d)

theorem delta_apply (v : Fin sh.r → ℝ) (c : Fin sh.r) : sh.delta v c = dsum sh.coeffs v c := by
  unfold QuadraticShear.delta
  rw [foldl_update_add (fun e : Fin sh.r × Fin sh.r × ℝ => e.1)
    (fun e => e.2.2 * v e.2.1 * v e.2.1)]
  simp [dsum]

theorem delta_eq : sh.delta = fun v c => dsum sh.coeffs v c :=
  funext fun v => funext fun c => delta_apply sh v c

/-- `δ(v)_c` only reads `v_p` for `p < c`. -/
theorem delta_congr (hv : sh.Valid) {v w : Fin sh.r → ℝ} {c : Fin sh.r}
    (h : ∀ p < c, v p = w p) : sh.delta v c = sh.delta w c := by
  rw [delta_apply, delta_apply]
  exact dsum_congr hv.strictly_lower h

theorem delta_smul (t : ℝ) (v : Fin sh.r → ℝ) : sh.delta (t • v) = t ^ 2 • sh.delta v := by
  funext c
  simp [delta_apply, dsum_smul]

theorem delta_zero : sh.delta 0 = 0 := by
  simpa using delta_smul sh 0 0

theorem contDiff_delta {n : WithTop ℕ∞} : ContDiff ℝ n sh.delta := by
  rw [delta_eq]
  exact contDiff_pi.2 fun c => contDiff_dsum _ c

theorem differentiable_delta : Differentiable ℝ sh.delta :=
  (contDiff_delta sh (n := 1)).differentiable one_ne_zero

/-! ### Forward substitution -/

theorem solveV_eq (y : Fin sh.r → ℝ) : sh.solveV y =
    (List.finRange sh.r).foldl (fun v c => Function.update v c (y c - sh.delta v c)) y := by
  unfold QuadraticShear.solveV
  congr 1
  funext v c
  rw [foldl_ite_add (fun e : Fin sh.r × Fin sh.r × ℝ => e.1)
    (fun e => e.2.2 * v e.2.1 * v e.2.1), zero_add, delta_apply, dsum]

/-- `solveV y` solves `v + δ(v) = y`. -/
theorem solveV_add_delta (hv : sh.Valid) (y : Fin sh.r → ℝ) :
    sh.solveV y + sh.delta (sh.solveV y) = y := by
  rw [solveV_eq]
  have key : ∀ k ≤ sh.r,
      (∀ c : Fin sh.r, c.val < k →
        ((List.finRange sh.r).take k).foldl
            (fun v c => Function.update v c (y c - sh.delta v c)) y c +
          sh.delta (((List.finRange sh.r).take k).foldl
            (fun v c => Function.update v c (y c - sh.delta v c)) y) c = y c) ∧
      (∀ c : Fin sh.r, k ≤ c.val →
        ((List.finRange sh.r).take k).foldl
          (fun v c => Function.update v c (y c - sh.delta v c)) y c = y c) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk' : k < (List.finRange sh.r).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk', List.getElem_finRange,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize ((List.finRange sh.r).take k).foldl
        (fun v c => Function.update v c (y c - sh.delta v c)) y = v at ih1 ih2
      set c₀ : Fin sh.r := Fin.cast List.length_finRange ⟨k, hk'⟩ with hc₀
      have hc₀v : c₀.val = k := rfl
      have hagree : ∀ p : Fin sh.r, p.val < k →
          Function.update v c₀ (y c₀ - sh.delta v c₀) p = v p := fun p hp =>
        Function.update_of_ne (fun h => by rw [h] at hp; omega) _ _
      have hδ : ∀ c : Fin sh.r, c.val ≤ k →
          sh.delta (Function.update v c₀ (y c₀ - sh.delta v c₀)) c = sh.delta v c :=
        fun c hc => delta_congr sh hv fun p hp => hagree p (lt_of_lt_of_le hp hc)
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [hδ c (by omega)]
        by_cases hck : c.val < k
        · rw [hagree c hck, ih1 c hck]
        · have : c = c₀ := Fin.ext (by omega)
          subst this
          rw [Function.update_self, sub_add_cancel]
      · rw [Function.update_of_ne (fun h => by rw [h] at hc; omega), ih2 c (by omega)]
  have h := (key sh.r le_rfl).1
  rw [List.take_of_length_le (by simp)] at h
  funext c
  exact h c c.isLt

/-- `v ↦ v + δ(v)` is injective. -/
theorem eq_of_add_delta_eq (hv : sh.Valid) {v w : Fin sh.r → ℝ}
    (h : v + sh.delta v = w + sh.delta w) : v = w := by
  suffices H : ∀ k, ∀ c : Fin sh.r, c.val < k → v c = w c from
    funext fun c => H _ c (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro c hc; omega
  | succ k ih =>
    intro c hc
    have h1 := congrFun h c
    simp only [Pi.add_apply] at h1
    rw [delta_congr sh hv (w := w) fun p hp => ih p (by have := Fin.lt_def.1 hp; omega)] at h1
    linarith

/-! ### Inverse -/

theorem Qt_Q (hv : sh.Valid) (x : Fin sh.r → ℝ) : sh.Qᵀ *ᵥ (sh.Q *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hv.orthonormal, Matrix.one_mulVec]

theorem Qt_apply (hv : sh.Valid) (z : Vec d) :
    sh.Qᵀ *ᵥ sh.apply z = sh.Qᵀ *ᵥ z + sh.delta (sh.Qᵀ *ᵥ z) := by
  rw [QuadraticShear.apply, Matrix.mulVec_add, Qt_Q sh hv]

theorem inverse_apply (hv : sh.Valid) (z : Vec d) : sh.inverse (sh.apply z) = z := by
  have hs : sh.solveV (sh.Qᵀ *ᵥ sh.apply z) = sh.Qᵀ *ᵥ z := by
    apply eq_of_add_delta_eq sh hv
    rw [solveV_add_delta sh hv, Qt_apply sh hv]
  rw [QuadraticShear.inverse, hs, Qt_apply sh hv,
    show sh.Qᵀ *ᵥ z - (sh.Qᵀ *ᵥ z + sh.delta (sh.Qᵀ *ᵥ z)) = -sh.delta (sh.Qᵀ *ᵥ z) by abel,
    Matrix.mulVec_neg, QuadraticShear.apply]
  abel

theorem apply_inverse (hv : sh.Valid) (w : Vec d) : sh.apply (sh.inverse w) = w := by
  have hQt : sh.Qᵀ *ᵥ sh.inverse w = sh.solveV (sh.Qᵀ *ᵥ w) := by
    rw [QuadraticShear.inverse, Matrix.mulVec_add, Qt_Q sh hv]
    abel
  rw [QuadraticShear.apply, hQt, QuadraticShear.inverse, add_assoc, ← Matrix.mulVec_add,
    sub_add_eq_add_sub, solveV_add_delta sh hv, sub_self, Matrix.mulVec_zero, add_zero]

/-! ### Smoothness -/

theorem apply_eq_clm :
    sh.apply = fun x => x + mulVecCLM sh.Q (sh.delta (mulVecCLM sh.Qᵀ x)) := by
  funext x; simp [QuadraticShear.apply]

theorem contDiff_shear {n : WithTop ℕ∞} : ContDiff ℝ n sh.apply := by
  rw [apply_eq_clm]
  exact contDiff_id.add
    ((mulVecCLM sh.Q).contDiff.comp ((contDiff_delta sh).comp (mulVecCLM sh.Qᵀ).contDiff))

theorem contDiff_foldl_step {n : WithTop ℕ∞} (l : List (Fin sh.r))
    (V : (Fin sh.r → ℝ) → Fin sh.r → ℝ) (hV : ContDiff ℝ n V) :
    ContDiff ℝ n fun y =>
      l.foldl (fun v c => Function.update v c (y c - sh.delta v c)) (V y) := by
  induction l generalizing V with
  | nil => simpa using hV
  | cons c l ih =>
    simp only [List.foldl_cons]
    exact ih _ (contDiff_update_fun hV ((contDiff_apply ℝ (fun _ => ℝ) c).sub
      ((contDiff_pi.1 (contDiff_delta sh) c).comp hV)) c)

theorem contDiff_solveV {n : WithTop ℕ∞} : ContDiff ℝ n sh.solveV := by
  have : sh.solveV = fun y => (List.finRange sh.r).foldl
      (fun v c => Function.update v c (y c - sh.delta v c)) (id y) :=
    funext fun y => solveV_eq sh y
  rw [this]
  exact contDiff_foldl_step sh _ id contDiff_id

theorem contDiff_shearInverse {n : WithTop ℕ∞} : ContDiff ℝ n sh.inverse := by
  have : sh.inverse = fun w => w + mulVecCLM sh.Q
      (sh.solveV (mulVecCLM sh.Qᵀ w) - mulVecCLM sh.Qᵀ w) := by
    funext w; simp [QuadraticShear.inverse]
  rw [this]
  exact contDiff_id.add ((mulVecCLM sh.Q).contDiff.comp
    (((contDiff_solveV sh).comp (mulVecCLM sh.Qᵀ).contDiff).sub (mulVecCLM sh.Qᵀ).contDiff))

/-! ### Derivative -/

theorem hasFDerivAt_shear (z : Vec d) :
    HasFDerivAt sh.apply (ContinuousLinearMap.id ℝ (Vec d) +
      (mulVecCLM sh.Q).comp ((fderiv ℝ sh.delta (sh.Qᵀ *ᵥ z)).comp (mulVecCLM sh.Qᵀ))) z := by
  rw [apply_eq_clm]
  have h2 : HasFDerivAt sh.delta (fderiv ℝ sh.delta (sh.Qᵀ *ᵥ z)) (mulVecCLM sh.Qᵀ z) := by
    rw [mulVecCLM_apply]; exact (differentiable_delta sh _).hasFDerivAt
  exact (hasFDerivAt_id z).add
    ((mulVecCLM sh.Q).hasFDerivAt.comp z (h2.comp z (mulVecCLM sh.Qᵀ).hasFDerivAt))

/-- `Dδ(v)` is strictly lower-triangular: `∂δ_c/∂v_p = 0` unless `p < c`. -/
theorem fderiv_delta_single (hv : sh.Valid) (v : Fin sh.r → ℝ) {c p : Fin sh.r}
    (hpc : ¬ p < c) : fderiv ℝ sh.delta v (Pi.single p 1) c = 0 := by
  have hℓ : HasDerivAt (fun t : ℝ => v + t • (Pi.single p 1 : Fin sh.r → ℝ))
      (Pi.single p 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single p 1 : Fin sh.r → ℝ)).const_add v
  have h := (differentiable_delta sh v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hc := hasDerivAt_pi.1 h c
  have hconst : (fun t : ℝ =>
      (sh.delta ∘ fun t : ℝ => v + t • (Pi.single p 1 : Fin sh.r → ℝ)) t c) =
      fun _ => sh.delta v c := by
    funext t
    simp only [Function.comp]
    apply delta_congr sh hv
    intro q hq
    have : q ≠ p := by rintro rfl; exact hpc hq
    simp [this]
  rw [hconst] at hc
  exact hc.unique (hasDerivAt_const _ _)

/-- `Dδ(0) = 0`, since `δ` is homogeneous of degree 2. -/
theorem fderiv_delta_zero : fderiv ℝ sh.delta 0 = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hℓ : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have h := (differentiable_delta sh 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have e : (sh.delta ∘ fun t : ℝ => t • w) = fun t => t ^ 2 • sh.delta w := by
    funext t; simp [Function.comp, delta_smul]
  rw [e] at h
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 • sh.delta w) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (sh.delta w)
  simpa using h.unique h2

theorem det_fderiv_shear (hv : sh.Valid) (z : Vec d) : (fderiv ℝ sh.apply z).det = 1 := by
  rw [(hasFDerivAt_shear sh z).fderiv]
  set D := fderiv ℝ sh.delta (sh.Qᵀ *ᵥ z) with hD
  set N := LinearMap.toMatrix' (D : (Fin sh.r → ℝ) →ₗ[ℝ] (Fin sh.r → ℝ)) with hN
  have hmat : LinearMap.toMatrix' (((ContinuousLinearMap.id ℝ (Vec d) +
      (mulVecCLM sh.Q).comp (D.comp (mulVecCLM sh.Qᵀ))) : Vec d →L[ℝ] Vec d) :
        Vec d →ₗ[ℝ] Vec d) = 1 + sh.Q * (N * sh.Qᵀ) := by
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.coe_id,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, map_add,
      LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      toMatrix'_mulVecCLM, toMatrix'_mulVecCLM]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hmat, Matrix.det_one_add_mul_comm,
    Matrix.mul_assoc, hv.orthonormal, Matrix.mul_one,
    Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [Matrix.add_apply, Matrix.one_apply_eq, hN, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, fderiv_delta_single sh hv _ (lt_irrefl i), add_zero]
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij'), zero_add, hN,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact fderiv_delta_single sh hv _ (not_lt.2 hij'.le)

end Shear

/-! ### Targets -/

theorem tqtm_origin : Cascade.Spec.tqtm_origin := by
  intro d sh _
  refine ⟨?_, ?_⟩
  · simp [QuadraticShear.apply, delta_zero]
  · have h := hasFDerivAt_shear sh 0
    rwa [Matrix.mulVec_zero, fderiv_delta_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero] at h

theorem tqtm_inverse : Cascade.Spec.tqtm_inverse :=
  fun _ sh hv => ⟨inverse_apply sh hv, apply_inverse sh hv⟩

theorem tqtm_volume_preserving : Cascade.Spec.tqtm_volume_preserving :=
  fun _ sh hv => ⟨contDiff_shear sh, contDiff_shearInverse sh, det_fderiv_shear sh hv⟩

theorem tqtm_square_form : Cascade.Spec.tqtm_square_form := by
  intro d Q coeffs z hQ
  show z + Q *ᵥ _ = _
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

end Cascade.Shear
