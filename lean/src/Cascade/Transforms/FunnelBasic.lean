import Cascade.Specs.PilotSpec

/-!
# `T_nc` basics: scalar kernels, explicit inverse, smoothness

Proofs of the `Cascade.Spec` targets `logAddExp_eq`, `sigmoid_eq`,
`logSigma_closed_form`, `logSigma_hasDerivAt`, `tnc_left_inverse`,
`tnc_right_inverse` and `tnc_contDiff`.

The inverse theorems go through one characterisation: `F.apply u = θ` iff `θ`
satisfies the pointwise equations `F.Solves u θ` (`apply_eq_iff`). The inverse has
a closed pointwise form (`inverse_apply`) that needs no validity hypothesis.
-/

noncomputable section

open Real

namespace Cascade.FunnelBasic

open Cascade FunnelTransform

variable {d : ℕ}

/-! ### Scalars -/

/-- `logAddExp a b = log (e^a + e^b)`. -/
theorem logAddExp_eq_log (a b : ℝ) : logAddExp a b = Real.log (Real.exp a + Real.exp b) := by
  have key : ∀ a b : ℝ, b + Real.log (1 + Real.exp (a - b)) =
      Real.log (Real.exp a + Real.exp b) := by
    intro a b
    have h1 : Real.exp a + Real.exp b = Real.exp b * (1 + Real.exp (a - b)) := by
      rw [Real.exp_sub]; field_simp; ring
    rw [h1, Real.log_mul (Real.exp_pos b).ne' (by positivity), Real.log_exp]
  unfold logAddExp
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h), neg_neg]; exact key a b
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h), neg_sub, add_comm (Real.exp a)]
    exact key b a

theorem logAddExp_eq : Spec.logAddExp_eq := logAddExp_eq_log

/-- The two-branch `sigmoid` is the logistic function. -/
theorem sigmoid_eq_logistic (x : ℝ) : sigmoid x = 1 / (1 + Real.exp (-x)) := by
  unfold sigmoid
  split_ifs with h
  · rfl
  · rw [Real.exp_neg]; field_simp; ring

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  rw [sigmoid_eq_logistic]; positivity

theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_eq_logistic, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-x)]

theorem sigmoid_eq : Spec.sigmoid_eq := fun x =>
  ⟨sigmoid_eq_logistic x, sigmoid_pos x, sigmoid_lt_one x⟩

/-! ### `logSigma` -/

/-- `logSigma` in the `B = 0` branch is affine. -/
theorem logSigma_none (ch : FunnelChild d) (hb : ch.logB = none) :
    ch.logSigma = fun t => ch.alpha * (t - ch.anchorC) := by
  funext t; simp [FunnelChild.logSigma, hb]

/-- `logSigma` in the `B > 0` branch, as an explicit `log` of a positive function. -/
theorem logSigma_some (ch : FunnelChild d) {lb : ℝ} (hb : ch.logB = some lb) :
    ch.logSigma = fun t =>
      0.5 * (Real.log (Real.exp (ch.logA - 2 * ch.alpha * ch.anchorC) + Real.exp lb) -
        Real.log (Real.exp (ch.logA - 2 * ch.alpha * t) + Real.exp lb)) := by
  funext t; simp only [FunnelChild.logSigma, hb, logAddExp_eq_log]

theorem logSigma_closed_form : Spec.logSigma_closed_form := by
  intro d ch θk
  have e : ∀ x, Real.exp ch.logA * Real.exp (-2 * ch.alpha * x) =
      Real.exp (ch.logA - 2 * ch.alpha * x) := by
    intro x; rw [← Real.exp_add]; ring_nf
  rcases hb : ch.logB with _ | lb
  · rw [logSigma_none ch hb]
    simp only [FunnelChild.precisionModel, hb, add_zero, e, ← Real.exp_sub, Real.log_exp]
    ring
  · rw [logSigma_some ch hb]
    simp only [FunnelChild.precisionModel, hb, e]
    rw [Real.log_div (by positivity) (by positivity)]

theorem logSigma_hasDerivAt : Spec.logSigma_hasDerivAt := by
  intro d ch θk
  rcases hb : ch.logB with _ | lb
  · have hd : ch.dLogSigma θk = ch.alpha := by simp [FunnelChild.dLogSigma, hb]
    refine ⟨?_, by simp, fun _ => hd, by rw [hd]⟩
    rw [logSigma_none ch hb, hd]
    simpa using ((hasDerivAt_id' θk).sub_const ch.anchorC).const_mul ch.alpha
  · have hd : ch.dLogSigma θk = ch.alpha * sigmoid (ch.logA - lb - 2 * ch.alpha * θk) := by
      simp [FunnelChild.dLogSigma, hb]
    refine ⟨?_, ?_, by simp, ?_⟩
    · rw [logSigma_some ch hb, hd, sigmoid_eq_logistic]
      have hE : HasDerivAt (fun t => Real.exp (ch.logA - 2 * ch.alpha * t) + Real.exp lb)
          (Real.exp (ch.logA - 2 * ch.alpha * θk) * -(2 * ch.alpha * 1)) θk :=
        ((((hasDerivAt_id' θk).const_mul (2 * ch.alpha)).const_sub ch.logA).exp).add_const _
      have hL := ((hE.log (by positivity)).const_sub
        (Real.log (Real.exp (ch.logA - 2 * ch.alpha * ch.anchorC) + Real.exp lb))).const_mul 0.5
      convert hL using 1
      have hx : Real.exp (-(ch.logA - lb - 2 * ch.alpha * θk)) =
          Real.exp lb / Real.exp (ch.logA - 2 * ch.alpha * θk) := by
        rw [← Real.exp_sub]; ring_nf
      rw [hx]
      field_simp
      ring
    · intro lb' hlb'
      obtain rfl : lb = lb' := by simp_all
      rw [hd, sigmoid_eq_logistic]
    · rw [hd, abs_mul, abs_of_pos (sigmoid_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (sigmoid_lt_one _).le

/-! ### Smoothness of the building blocks -/

theorem contDiff_logSigma {n : WithTop ℕ∞} (ch : FunnelChild d) : ContDiff ℝ n ch.logSigma := by
  rcases hb : ch.logB with _ | lb
  · rw [logSigma_none ch hb]; fun_prop
  · rw [logSigma_some ch hb]
    exact contDiff_const.mul (contDiff_const.sub
      (((contDiff_const.sub (contDiff_const.mul contDiff_id)).exp.add contDiff_const).log
        fun t => by positivity))

theorem contDiff_muHat_foldl {n : WithTop ℕ∞} (l : List (Fin d × ℝ × ℝ)) :
    ∀ A : Vec d → ℝ, ContDiff ℝ n A →
      ContDiff ℝ n (fun θ : Vec d => l.foldl (fun acc e => acc + e.2.1 * (θ e.1 - e.2.2)) (A θ)) := by
  induction l with
  | nil => intro A hA; simpa using hA
  | cons e l ih =>
    intro A hA
    simp only [List.foldl_cons]
    exact ih _ (hA.add (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d => ℝ) e.1).sub contDiff_const)))

/-- `muHat` is affine, hence smooth. -/
theorem contDiff_muHat {n : WithTop ℕ∞} (ch : FunnelChild d) : ContDiff ℝ n ch.muHat :=
  contDiff_muHat_foldl ch.locParents _ contDiff_const

theorem muHat_foldl_congr (l : List (Fin d × ℝ × ℝ)) (θ θ' : Vec d)
    (h : ∀ e ∈ l, θ e.1 = θ' e.1) (c : ℝ) :
    l.foldl (fun acc e => acc + e.2.1 * (θ e.1 - e.2.2)) c =
      l.foldl (fun acc e => acc + e.2.1 * (θ' e.1 - e.2.2)) c := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldl_cons]
    rw [h e (by simp), ih (fun e he => h e (by simp [he]))]

/-- Frame lemma: `muHat ch θ` depends only on `θ` at the location parents. -/
theorem muHat_congr (ch : FunnelChild d) {θ θ' : Vec d}
    (h : ∀ e ∈ ch.locParents, θ e.1 = θ' e.1) : ch.muHat θ = ch.muHat θ' :=
  muHat_foldl_congr _ _ _ h _

/-- `Function.update` of smooth maps is smooth. -/
theorem contDiff_update_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → Vec d} (hf : ContDiff ℝ n f) (i : Fin d) {g : E → ℝ}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun x => Function.update (f x) i (g x)) := by
  rw [contDiff_pi]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simp only [Function.update_of_ne hj]
    exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).comp hf

/-! ### `childSlot` -/

theorem childSlot_spec (F : FunnelTransform d) {i : Fin d} {ch : FunnelChild d}
    (h : F.childSlot i = some ch) : ch ∈ F.children ∧ ch.childIdx = i := by
  have := List.mem_of_getLast? h
  simpa [List.mem_filter] using this

theorem childSlot_eq_none_iff (F : FunnelTransform d) {i : Fin d} :
    F.childSlot i = none ↔ i ∉ F.childIdxs := by
  simp [FunnelTransform.childSlot, FunnelTransform.childIdxs]

/-! ### Explicit inverse: closed pointwise form -/

/-- A fold of `Function.update`s: the last write to `i` wins. -/
theorem foldl_update_apply {ι β γ : Type*} [DecidableEq ι] (key : β → ι) (g : β → γ)
    (θ : ι → γ) (l : List β) (i : ι) :
    l.foldl (fun u x => Function.update u (key x) (g x)) θ i =
      (((l.filter (fun x => key x = i)).getLast?).map g).getD (θ i) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append]
    by_cases hx : key x = i
    · subst hx; simp
    · rw [Function.update_of_ne (Ne.symm hx), ih]
      simp [hx]

/-- `T_nc⁻¹` pointwise; no validity hypothesis needed. -/
theorem inverse_apply (F : FunnelTransform d) (θ : Vec d) (i : Fin d) :
    F.inverse θ i = ((F.childSlot i).map fun ch =>
      (θ ch.childIdx - ch.muHat θ) * Real.exp (-(ch.logSigma (θ ch.parentIdx)))).getD (θ i) :=
  foldl_update_apply _ _ _ _ _

/-! ### `T_nc` forward: characterisation by pointwise equations -/

/-- `θ` solves the triangular system of `T_nc` driven by `u`. -/
structure Solves (F : FunnelTransform d) (u θ : Vec d) : Prop where
  free : ∀ i, F.childSlot i = none → θ i = u i
  child : ∀ i ch, F.childSlot i = some ch →
    θ i = ch.muHat θ + Real.exp (ch.logSigma (θ ch.parentIdx)) * u i

theorem idxOf_lt_of_prefix {α : Type*} [DecidableEq α] {pre post : List α} {i j : α}
    (hj : j ∈ pre) (hi : i ∉ pre) : (pre ++ i :: post).idxOf j < (pre ++ i :: post).idxOf i := by
  rw [List.idxOf_append_of_mem hj, List.idxOf_append_of_notMem hi, List.idxOf_cons_self]
  simpa using List.idxOf_lt_length_of_mem hj

/-- Fold invariant of `forward` along any prefix of `order`. -/
theorem forward_prefix (F : FunnelTransform d) (hV : F.Valid) (u : Vec d) :
    ∀ pre post : List (Fin d), F.order = pre ++ post →
      (∀ j, (j ∉ pre ∨ F.childSlot j = none) → (pre.foldl (F.fwdStep u) (u, 0)).1 j = u j) ∧
      (∀ j ∈ pre, ∀ ch, F.childSlot j = some ch →
        (pre.foldl (F.fwdStep u) (u, 0)).1 j =
          ch.muHat (pre.foldl (F.fwdStep u) (u, 0)).1 +
            Real.exp (ch.logSigma ((pre.foldl (F.fwdStep u) (u, 0)).1 ch.parentIdx)) * u j) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _; simp
  | append_singleton pre i ih =>
    intro post hord
    rw [List.append_assoc, List.singleton_append] at hord
    obtain ⟨ih1, ih2⟩ := ih _ hord
    have hnd := hV.order_nodup
    rw [hord] at hnd
    have hi : i ∉ pre := by
      intro h
      rw [List.nodup_append] at hnd
      exact hnd.2.2 i h i (by simp) rfl
    -- Positions of earlier entries are strictly smaller.
    have hlt : ∀ j ∈ pre, F.order.idxOf j < F.order.idxOf i := by
      intro j hj; rw [hord]; exact idxOf_lt_of_prefix hj hi
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := pre.foldl (F.fwdStep u) (u, 0) with hst
    rcases hs : F.childSlot i with _ | ch
    · have hstep : F.fwdStep u st i = st := by simp [FunnelTransform.fwdStep, hs]
      rw [hstep]
      refine ⟨fun j hj => ih1 j ?_, fun j hj ch' hch' => ?_⟩
      · rcases hj with hj | hj
        · exact Or.inl fun h => hj (List.mem_append_left _ h)
        · exact Or.inr hj
      · rcases List.mem_append.1 hj with hj | hj
        · exact ih2 j hj ch' hch'
        · rw [List.mem_singleton] at hj; subst hj; rw [hs] at hch'; cases hch'
    · obtain ⟨hmem, hci⟩ := childSlot_spec F hs
      have hstep : F.fwdStep u st i =
          (Function.update st.1 i (ch.muHat st.1 +
            Real.exp (ch.logSigma (st.1 ch.parentIdx)) * u i),
            st.2 + ch.logSigma (st.1 ch.parentIdx)) := by
        simp [FunnelTransform.fwdStep, hs]
      rw [hstep]
      dsimp only
      have hiC : i ∈ F.childIdxs := by
        rw [← hci]; exact List.mem_map_of_mem hmem
      -- Writing at `i` never touches a location parent.
      have hmu : ∀ ch' ∈ F.children, ∀ v,
          ch'.muHat (Function.update st.1 i v) = ch'.muHat st.1 := by
        intro ch' hch' v
        refine muHat_congr ch' fun e he => ?_
        have hne : e.1 ≠ i := fun h => (hV.loc_in_R ch' hch' e he).1 (h ▸ hiC)
        exact Function.update_of_ne hne _ _
      refine ⟨fun j hj => ?_, fun j hj ch' hch' => ?_⟩
      · have hji : j ≠ i := by
          rintro rfl
          rcases hj with hj | hj
          · exact hj (by simp)
          · rw [hs] at hj; cases hj
        rw [Function.update_of_ne hji]
        refine ih1 j ?_
        rcases hj with hj | hj
        · exact Or.inl fun h => hj (List.mem_append_left _ h)
        · exact Or.inr hj
      · obtain ⟨hmem', hci'⟩ := childSlot_spec F hch'
        have hp' : F.order.idxOf ch'.parentIdx < F.order.idxOf j := by
          rw [← hci']; exact hV.parent_before ch' hmem'
        rw [hmu ch' hmem']
        rcases List.mem_append.1 hj with hj | hj
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          have hpi : ch'.parentIdx ≠ i := fun h => by
            have := hlt j hj; rw [← h] at this; omega
          rw [Function.update_of_ne hji, Function.update_of_ne hpi]
          exact ih2 j hj ch' hch'
        · rw [List.mem_singleton] at hj
          subst hj
          rw [hs, Option.some.injEq] at hch'
          subst hch'
          have hpi : ch.parentIdx ≠ j := fun h => by rw [h] at hp'; omega
          rw [Function.update_self, Function.update_of_ne hpi]

/-- `T_nc(u)` solves the triangular system driven by `u`. -/
theorem apply_solves (F : FunnelTransform d) (hV : F.Valid) (u : Vec d) :
    Solves F u (F.apply u) := by
  obtain ⟨h1, h2⟩ := forward_prefix F hV u F.order [] (by simp)
  exact ⟨fun i hi => h1 i (Or.inr hi), fun i ch hch => h2 i (hV.order_complete i) ch hch⟩

/-- The triangular system has at most one solution. -/
theorem solves_unique (F : FunnelTransform d) (hV : F.Valid) {u θ θ' : Vec d}
    (h : Solves F u θ) (h' : Solves F u θ') : θ = θ' := by
  have key : ∀ n, ∀ i, F.order.idxOf i = n → θ i = θ' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rcases hs : F.childSlot i with _ | ch
      · rw [h.free i hs, h'.free i hs]
      · obtain ⟨hmem, hci⟩ := childSlot_spec F hs
        have hp : θ ch.parentIdx = θ' ch.parentIdx :=
          ih _ (by rw [← hi, ← hci]; exact hV.parent_before ch hmem) _ rfl
        have hm : ch.muHat θ = ch.muHat θ' := muHat_congr ch fun e he => by
          have hn : F.childSlot e.1 = none :=
            (childSlot_eq_none_iff F).2 (hV.loc_in_R ch hmem e he).1
          rw [h.free _ hn, h'.free _ hn]
        rw [h.child i ch hs, h'.child i ch hs, hp, hm]
  funext i; exact key _ i rfl

/-- Characterisation of `T_nc`: `T_nc(u) = θ` iff `θ` solves the system driven by `u`. -/
theorem apply_eq_iff (F : FunnelTransform d) (hV : F.Valid) (u θ : Vec d) :
    F.apply u = θ ↔ Solves F u θ :=
  ⟨fun h => h ▸ apply_solves F hV u, fun h => solves_unique F hV (apply_solves F hV u) h⟩

theorem tnc_left_inverse : Spec.tnc_left_inverse := by
  intro d F hV u
  have h := apply_solves F hV u
  funext i
  rw [inverse_apply]
  rcases hs : F.childSlot i with _ | ch
  · simpa using h.free i hs
  · obtain ⟨-, hci⟩ := childSlot_spec F hs
    simp only [Option.map_some, Option.getD_some, hci]
    rw [h.child i ch hs, add_sub_cancel_left, mul_right_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]

theorem tnc_right_inverse : Spec.tnc_right_inverse := by
  intro d F hV θ
  rw [apply_eq_iff F hV]
  refine ⟨fun i hs => ?_, fun i ch hs => ?_⟩
  · rw [inverse_apply, hs]; rfl
  · obtain ⟨-, hci⟩ := childSlot_spec F hs
    rw [inverse_apply, hs]
    simp only [Option.map_some, Option.getD_some, hci]
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      add_sub_cancel]

/-! ### Smoothness -/

theorem contDiff_forward_foldl {n : WithTop ℕ∞} (F : FunnelTransform d) (l : List (Fin d)) :
    ∀ G : Vec d → Vec d × ℝ, ContDiff ℝ n G →
      ContDiff ℝ n (fun u => l.foldl (F.fwdStep u) (G u)) := by
  induction l with
  | nil => intro G hG; simpa using hG
  | cons i l ih =>
    intro G hG
    simp only [List.foldl_cons]
    apply ih
    rcases hs : F.childSlot i with _ | ch
    · simpa [FunnelTransform.fwdStep, hs] using hG
    · simp only [FunnelTransform.fwdStep, hs]
      have h1 : ContDiff ℝ n (fun u => (G u).1) := contDiff_fst.comp hG
      have hls : ContDiff ℝ n (fun u => ch.logSigma ((G u).1 ch.parentIdx)) :=
        (contDiff_logSigma ch).comp ((contDiff_apply ℝ (fun _ : Fin d => ℝ) ch.parentIdx).comp h1)
      have hmu : ContDiff ℝ n (fun u => ch.muHat (G u).1) := (contDiff_muHat ch).comp h1
      exact (contDiff_update_of h1 i (hmu.add (hls.exp.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)))).prodMk
        ((contDiff_snd.comp hG).add hls)

theorem contDiff_inverse_foldl {n : WithTop ℕ∞} (l : List (FunnelChild d)) :
    ∀ G : Vec d → Vec d, ContDiff ℝ n G →
      ContDiff ℝ n (fun θ : Vec d => l.foldl (fun u ch => Function.update u ch.childIdx
        ((θ ch.childIdx - ch.muHat θ) * Real.exp (-(ch.logSigma (θ ch.parentIdx))))) (G θ)) := by
  induction l with
  | nil => intro G hG; simpa using hG
  | cons ch l ih =>
    intro G hG
    simp only [List.foldl_cons]
    refine ih _ (contDiff_update_of hG _ ?_)
    exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) _).sub (contDiff_muHat ch)).mul
      ((contDiff_logSigma ch).comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) _)).neg.exp

theorem contDiff_apply_top {n : WithTop ℕ∞} (F : FunnelTransform d) : ContDiff ℝ n F.apply :=
  contDiff_fst.comp (contDiff_forward_foldl F F.order _ (contDiff_id.prodMk contDiff_const))

theorem contDiff_inverse {n : WithTop ℕ∞} (F : FunnelTransform d) : ContDiff ℝ n F.inverse :=
  contDiff_inverse_foldl F.children _ contDiff_id

theorem tnc_contDiff : Spec.tnc_contDiff :=
  fun _ F _ => ⟨contDiff_apply_top F, contDiff_inverse F⟩


end Cascade.FunnelBasic
