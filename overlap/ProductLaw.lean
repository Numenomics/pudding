import EventDefinitions

/- Finite iid laws, restriction to coordinates, and disjointness.
   The projection is characterized by its integrals against one-coordinate tests. -/
noncomputable section
namespace ProductEvents
open Finset
open scoped Classical

variable {α I J K : Type*}

def mass [Fintype I] (q : α → ℝ) (x : I → α) : ℝ := ∏ i, q (x i)
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
def avg [Fintype I] [Fintype α] (q : α → ℝ) (f : (I → α) → ℝ) : ℝ :=
  ∑ x, mass q x * f x

omit [DecidableEq I] in
theorem massNonneg [Fintype I] {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (x : I → α) :
    0 ≤ mass q x := prod_nonneg fun _ _ => hq _

theorem massOne [Fintype I] [Fintype α] {q : α → ℝ} (hu : ∑ a, q a = 1) :
    (∑ x : I → α, mass q x) = 1 := by
  classical
  have h := Fintype.prod_sum (κ:=fun _ : I => α) (fun (_ : I) a => q a)
  simp only [hu,prod_const_one] at h
  exact h.symm

theorem sumSplit [Fintype I] [Fintype J] [Fintype α] (q : α → ℝ)
    (f : (I → α) → ℝ) (g : (J → α) → ℝ) :
    avg q (fun x : I ⊕ J → α => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
      avg q f * avg q g := by
  let e := Equiv.sumArrowEquivProdArrow I J α
  unfold avg
  rw [sum_mul_sum,← Fintype.sum_prod_type' (fun x y => mass q x * f x * (mass q y * g y))]
  refine Fintype.sum_equiv (M:=ℝ) e _ _ fun x => ?_
  change mass q x * (f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
         mass q (x ∘ Sum.inl) * f (x ∘ Sum.inl) * (mass q (x ∘ Sum.inr) * g (x ∘ Sum.inr))
  unfold mass
  rw [Fintype.prod_sum_type]
  simp only [Function.comp_apply]
  ring

theorem relabel [Fintype I] [Fintype J] [Fintype α] (q : α → ℝ)
    (e : I ≃ J) (f : (I → α) → ℝ) : avg q (fun x => f (x ∘ e)) = avg q f := by
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl α)) _ _ fun x => ?_
  change mass q x * f (x ∘ e) = mass q (x ∘ e) * f (x ∘ e)
  rw [show mass q (x ∘ e) = mass q x from e.prod_comp (fun j => q (x j))]

theorem restrictLaw [Fintype I] [Fintype J] [Fintype α] {q : α → ℝ}
    (hu : ∑ a, q a = 1) (e : I ↪ J) (f : (I → α) → ℝ) :
    avg q (fun x => f (x ∘ e)) = avg q f := by
  classical
  let B := {j : J // j ∉ Set.range e}
  let l : I ⊕ B ≃ J := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl B)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range e))
  let h := fun x : I ⊕ B → α => f (x ∘ Sum.inl) * (1:ℝ)
  have he : avg q (fun x => f (x ∘ e)) = avg q (fun z => h (z ∘ l)) := by
    unfold h
    simp only [mul_one]
    rfl
  rw [he,relabel]
  have hb : avg q (fun _ : B → α => (1:ℝ)) = 1 := by
    simp only [avg,mul_one,massOne hu]
  exact (sumSplit q f (fun _ : B → α => (1:ℝ))).trans (by rw [hb,mul_one])

theorem disjointLaw [Fintype I] [Fintype J] [Fintype K] [Fintype α] {q : α → ℝ}
    (hu : ∑ a, q a = 1) (e : I ↪ K) (l : J ↪ K) (hd : ∀ i j, e i ≠ l j)
    (f : (I → α) → ℝ) (g : (J → α) → ℝ) :
    avg q (fun x => f (x ∘ e) * g (x ∘ l)) = avg q f * avg q g := by
  let a : I ⊕ J ↪ K := ⟨Sum.elim e l, by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (e.injective h)
      | inr j => exact (hd i j h).elim
    | inr i =>
      cases j with
      | inl j => exact (hd j i h.symm).elim
      | inr j => exact congrArg Sum.inr (l.injective h)⟩
  let t (x : I ⊕ J → α) := f (x ∘ Sum.inl) * g (x ∘ Sum.inr)
  exact (restrictLaw hu a t).trans (sumSplit q f g)

theorem oneCoordinate [Fintype I] [Fintype α] {q : α → ℝ}
    (hu : ∑ a, q a = 1) (h : α → ℝ) (j : I) :
    avg q (fun x : I → α => h (x j)) = ∑ a, q a * h a := by
  classical
  let g (i : I) (a : α) := q a * (if j=i then h a else 1)
  have hg (i : I) : ∑ a, g i a = if j=i then ∑ a, q a * h a else 1 := by
    by_cases h : j=i <;> simp [g,h,hu]
  calc
    _ = ∑ x : I → α, ∏ i, g i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      unfold g mass
      rw [prod_mul_distrib,prod_ite_eq _ j (fun i => h (x i))]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ : I => α) g]
      simp_rw [hg]
      simp

variable [Fintype α] [Fintype I]

def isBit (f : (I → α) → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

def symmetric (f : (I → α) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm I) x, f (x ∘ e) = f x

def conditional (q : α → ℝ) (f : (I → α) → ℝ) (i : I) (a : α) : ℝ :=
  (∑ x, if x i = a then mass q x * f x else 0) / q a

theorem conditionalMass (q : α → ℝ) (f : (I → α) → ℝ) (i : I) (a : α) :
    q a * conditional q f i a = ∑ x, if x i = a then mass q x * f x else 0 := by
  by_cases ha : q a = 0
  · rw [ha,zero_mul]
    symm
    refine sum_eq_zero fun x _ => ?_
    split
    · next he =>
        have hz : mass q x = 0 :=
          prod_eq_zero (mem_univ i) (by change q (x i) = 0; rw [he,ha])
        rw [hz,zero_mul]
    · rfl
  · exact mul_div_cancel₀ _ ha

theorem conditionalTest (q : α → ℝ) (f : (I → α) → ℝ) (i : I) (h : α → ℝ) :
    avg q (fun x => f x * h (x i)) = ∑ a, q a * conditional q f i a * h a := by
  simp_rw [conditionalMass, sum_mul]
  rw [sum_comm]
  unfold avg
  exact sum_congr rfl fun x _ => by simp [ite_mul, mul_assoc]

theorem conditionalMean (q : α → ℝ) (f : (I → α) → ℝ) (i : I) :
    ∑ a, q a * conditional q f i a = avg q f := by
  have h := conditionalTest q f i (fun _ => 1)
  simp only [mul_one] at h
  exact h.symm

def m2 (q g : α → ℝ) : ℝ := ∑ a, q a * g a ^ 2

theorem projectionMoment (q : α → ℝ) {f : (I → α) → ℝ} (hf : symmetric f) (i j : I) :
    avg q (fun x => f x * conditional q f i (x j)) = m2 q (conditional q f i) := by
  have h := relabel q (Equiv.swap i j) (fun x => f x * conditional q f i (x i))
  simp only [hf (Equiv.swap i j),Function.comp_apply,Equiv.swap_apply_left] at h
  rw [h,conditionalTest]
  unfold m2
  exact sum_congr rfl fun _ _ => by ring

theorem bitRange {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    {f : (I → α) → ℝ} (hf : isBit f) : avg q f ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (massNonneg hq x) ?_),?_⟩
  · rcases hf x with h|h <;> simp [h]
  · rw [← massOne (I:=I) hu]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (massNonneg hq x) ?_
    rcases hf x with h|h <;> simp [h]

end ProductEvents
