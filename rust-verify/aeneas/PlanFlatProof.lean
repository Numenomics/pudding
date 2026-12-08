import PlanFlat
open Aeneas Aeneas.Std Result
open plan_flat

namespace PlanFlatProof

/-- Every scale parent strictly precedes its child in the topological order. -/
def ParentsBefore (pos : List Usize) (child_idx parent_idx : Slice Usize) (n : ℕ) : Prop :=
  ∀ j < n, j < child_idx.length → j < parent_idx.length →
    pos[parent_idx.val[j]!.val]!.val < pos[child_idx.val[j]!.val]!.val

theorem check_children_loop_spec (dim : Usize) (pos child_idx parent_idx : Slice Usize)
    (is_child : alloc.vec.Vec Bool) (j : Usize)
    (hlen : is_child.length = dim.val) (hinv : ParentsBefore pos.val child_idx parent_idx j.val) :
    check_children_loop dim pos child_idx parent_idx is_child j ⦃ r =>
      ∀ ic, r = .Ok ic → ParentsBefore pos.val child_idx parent_idx child_idx.length ⦄ := by
  unfold check_children_loop
  apply loop.spec_decr_nat (fun st => child_idx.length - st.2.val)
    (fun st => st.1.length = dim.val ∧ ParentsBefore pos.val child_idx parent_idx st.2.val)
  · rintro ⟨ic, j⟩ ⟨hl, hi⟩
    dsimp only at hl hi ⊢
    unfold check_children_loop.body
    step*
    · refine ⟨by simp_all, ?_, by scalar_tac⟩
      intro j' hj' hc hp
      by_cases h : j' < j.val
      · exact hi j' h hc hp
      · have e : j' = j.val := by scalar_tac
        subst e
        rename_i hlt _ _ _ _ _ _ _ _
        have hc' : child_idx.val[j.val]! = c := by simp_all [getElem!_pos]
        have hp' : parent_idx.val[j.val]! = p := by simp_all [getElem!_pos]
        rw [hc', hp']
        have hpl : p.val < pos.length := by scalar_tac
        have hcl : c.val < pos.length := by scalar_tac
        rw [getElem!_pos pos.val p.val hpl, getElem!_pos pos.val c.val hcl]
        scalar_tac
    · intro _ _ j' hj' hc hp
      exact hi j' (by scalar_tac) hc hp
    · intro _ _ j' hj' hc hp
      exact hi j' (by scalar_tac) hc hp
  · exact ⟨hlen, hinv⟩

theorem set_getElem!_ne {α} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

theorem set_getElem!_self {α} [Inhabited α] (l : List α) (i : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

/-- `pos` inverts the first `n` entries of `order`, which all lie in `0..dim`. -/
def Inverts (dim : ℕ) (order : Slice Usize) (pos : List Usize) (n : ℕ) : Prop :=
  ∀ q < n, (order.val[q]!).val < dim ∧ (pos[(order.val[q]!).val]!).val = q

theorem order_positions_loop_spec (dim : Usize) (order : Slice Usize) (pos : alloc.vec.Vec Usize)
    (p : Usize) (hlen : pos.length = dim.val) (hp : p.val ≤ order.length)
    (hinv : Inverts dim.val order pos.val p.val) :
    order_positions_loop dim order pos p ⦃ r =>
      ∀ ps, r = .Ok ps → ps.length = dim.val ∧ Inverts dim.val order ps.val order.length ⦄ := by
  unfold order_positions_loop
  apply loop.spec_decr_nat (fun st => order.length - st.2.val)
    (fun st => st.1.length = dim.val ∧ st.2.val ≤ order.length ∧ Inverts dim.val order st.1.val st.2.val)
  · rintro ⟨ps, p⟩ ⟨hl, hp, hi⟩
    dsimp only at hl hp hi ⊢
    unfold order_positions_loop.body
    step*
    rename_i hlt hge hne
    refine ⟨by simp_all, by scalar_tac, ?_, by scalar_tac⟩
    have hmax : i2.val = core.num.Usize.MAX.val := by simp_all
    have hil : i1.val < ps.length := by scalar_tac
    have hps : ps.val[i1.val]! = i2 := by rw [i2_post, getElem!_pos ps.val i1.val hil]
    intro q hq
    subst index_mut_back_post
    by_cases hq' : q < p.val
    · obtain ⟨h1, h2⟩ := hi q hq'
      have hne' : (order.val[q]!).val ≠ i1.val := by
        intro heq
        rw [heq, hps] at h2
        scalar_tac
      refine ⟨h1, ?_⟩
      simp only [alloc.vec.Vec.set_val_eq]
      rw [set_getElem!_ne _ _ _ _ (Ne.symm hne')]
      exact h2
    · have e : q = p.val := by scalar_tac
      subst e
      have hol : p.val < order.length := by scalar_tac
      have ho : order.val[p.val]! = i1 := by rw [i1_post, getElem!_pos order.val p.val hol]
      rw [ho]
      refine ⟨by scalar_tac, ?_⟩
      simp only [alloc.vec.Vec.set_val_eq]
      rw [set_getElem!_self _ _ _ hil]
  · exact ⟨hlen, hp, hinv⟩

/-- `Inverts` makes `order` injective on its first `n` entries (with `order.length = dim` and
all entries `< dim`, this is exactly "`order` is a permutation of `0..dim`"). -/
theorem Inverts.injective {dim n : ℕ} {order : Slice Usize} {pos : List Usize}
    (h : Inverts dim order pos n) {q₁ q₂ : ℕ} (h₁ : q₁ < n) (h₂ : q₂ < n)
    (e : order.val[q₁]! = order.val[q₂]!) : q₁ = q₂ := by
  have a := (h q₁ h₁).2
  have b := (h q₂ h₂).2
  rw [e] at a
  omega

@[step]
theorem order_positions_spec (dim : Usize) (order : Slice Usize) :
    order_positions dim order ⦃ r =>
      ∀ ps, r = .Ok ps → order.length = dim.val ∧ ps.length = dim.val ∧
        Inverts dim.val order ps.val order.length ⦄ := by
  unfold order_positions
  step*
  · have h := order_positions_loop_spec dim order pos 0#usize (by simp_all) (by simp)
      (fun q hq => absurd hq (by simp))
    refine WP.spec_mono h ?_
    intro r hr ps hps
    obtain ⟨h1, h2⟩ := hr ps hps
    exact ⟨by scalar_tac, h1, h2⟩

@[step]
theorem check_children_spec (dim : Usize) (pos child_idx parent_idx : Slice Usize) :
    check_children dim pos child_idx parent_idx ⦃ r =>
      ∀ ic, r = .Ok ic → ParentsBefore pos.val child_idx parent_idx child_idx.length ⦄ := by
  unfold check_children
  step*
  exact check_children_loop_spec dim pos child_idx parent_idx is_child 0#usize (by simp_all)
    (fun j hj => absurd hj (by simp))

@[step]
theorem check_loc_parents_spec (dim : Usize) (is_child : Slice Bool)
    (parent_idx loc_owner loc_parent : Slice Usize) :
    check_loc_parents dim is_child parent_idx loc_owner loc_parent ⦃ _ => True ⦄ := by
  unfold check_loc_parents check_loc_parents_loop
  apply loop.spec_decr_nat (fun e => loc_owner.length - e.val) (fun _ => True)
  · intro e _
    unfold check_loc_parents_loop.body
    step*
  · trivial

@[step]
theorem check_r_before_c_spec (order : Slice Usize) (is_child : Slice Bool) :
    check_r_before_c order is_child ⦃ _ => True ⦄ := by
  unfold check_r_before_c check_r_before_c_loop
  apply loop.spec_decr_nat (fun st => order.length - st.2.val) (fun _ => True)
  · rintro ⟨seen, p⟩ _
    unfold check_r_before_c_loop.body
    step*
  · trivial

/-- **Main theorem.** The extracted `validate_structure_flat` never panics, and when it
returns `Ok(())`: `order` has length `dim`, there is a `pos` table with
`order[q] < dim` and `pos[order[q]] = q` for every `q < dim` (so `order` is injective,
hence a permutation of `0..dim`, and `pos` is its inverse), and every scale parent strictly
precedes its child in that order (the scale DAG is acyclic). -/
theorem validate_structure_flat_spec (dim : Usize)
    (order child_idx parent_idx loc_owner loc_parent : Slice Usize) :
    validate_structure_flat dim order child_idx parent_idx loc_owner loc_parent ⦃ r =>
      r = .Ok () → order.length = dim.val ∧
        ∃ pos : List Usize, pos.length = dim.val ∧ Inverts dim.val order pos order.length ∧
          ParentsBefore pos child_idx parent_idx child_idx.length ⦄ := by
  unfold validate_structure_flat
  step*
  rename_i r0 _ r0_post _ hcf _ _ hcf1 _ _ _ _
  have hps : r0 = core.result.Result.Ok val := by
    cases r0 with
    | Ok v => simp only at cf_post; rw [cf_post] at hcf; cases hcf; rfl
    | Err e => simp only at cf_post; rw [cf_post] at hcf; cases hcf
  have hic : r1 = core.result.Result.Ok val1 := by
    cases r1 with
    | Ok v => simp only at cf1_post; rw [cf1_post] at hcf1; cases hcf1; rfl
    | Err e => simp only at cf1_post; rw [cf1_post] at hcf1; cases hcf1
  obtain ⟨h1, h2, h3⟩ := r0_post val hps
  have hd : val.deref.val = val.val := by simp [alloc.vec.Vec.deref]
  have hpb := r1_post val1 hic
  rw [hd] at hpb
  exact ⟨h1, val.val, h2, h3, hpb⟩


end PlanFlatProof
