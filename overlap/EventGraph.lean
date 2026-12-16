import ProductLaw
import Overlap.Counting

/- The labels need not be distinct. The edges are sets of distinct INDICES,
   evaluated by reading the observations in increasing order of their indices. -/
noncomputable section
namespace ProductEvents
open Finset Overlap
open scoped Classical
variable {n k : ℕ} {E F : Finset ℕ} {α : Type*}

def positions (he : E ∈ complete n k) : Fin k ↪ Fin n where
  toFun i := ⟨E.orderEmbOfFin (mem_powersetCard.mp he).2 i, mem_range.mp
    ((mem_powersetCard.mp he).1 (E.orderEmbOfFin_mem _ _))⟩
  inj' _ _ h := (E.orderEmbOfFin (mem_powersetCard.mp he).2).injective (congrArg Fin.val h)

theorem positionMem (he : E ∈ complete n k) (i : Fin k) : (positions he i).val ∈ E :=
  E.orderEmbOfFin_mem (mem_powersetCard.mp he).2 _

theorem hitPosition (he : E ∈ complete n k) {j : Fin n} (hj : j.val ∈ E) :
    ∃ i, positions he i = j := by
  let hc := (mem_powersetCard.mp he).2
  have h : j.val ∈ Set.range (E.orderEmbOfFin hc) := by
    rw [range_orderEmbOfFin]
    exact hj
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Fin.ext hi⟩

def mark (f : (Fin k → α) → ℝ) (x : Fin n → α) (E : Finset ℕ) : ℝ :=
  if h : E ∈ complete n k then f (x ∘ positions h) else 0

def graph (f : (Fin k → α) → ℝ) (x : Fin n → α) : Family :=
  (complete n k).filter (fun E => mark f x E = 1)

theorem uniformGraph (f : (Fin k → α) → ℝ) (x : Fin n → α) : uniform (graph f x) n k :=
  filter_subset _ _

theorem markBit {f : (Fin k → α) → ℝ} (hf : isBit f) (x : Fin n → α) (E : Finset ℕ) :
    mark f x E = 0 ∨ mark f x E = 1 := by
  unfold mark
  split
  · exact hf _
  · exact Or.inl rfl

theorem graphCount {f : (Fin k → α) → ℝ} (hf : isBit f) (x : Fin n → α) :
    ((graph f x).card:ℝ) = ∑ E ∈ complete n k, mark f x E := by
  unfold graph
  rw [card_filter,Nat.cast_sum]
  exact sum_congr rfl fun E _ => by rcases markBit hf x E with h|h <;> simp [h]

theorem graphDegree {f : (Fin k → α) → ℝ} (hf : isBit f) (x : Fin n → α) (j : ℕ) :
    (degree (graph f x) j : ℝ) =
     ∑ E ∈ (complete n k).filter (fun E => j ∈ E), mark f x E := by
  unfold degree graph
  rw [filter_filter,card_filter,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun E _ => ?_
  rcases markBit hf x E with h|h <;> by_cases hj : j ∈ E <;> simp [h,hj]

theorem intersectBound (hk : 1 ≤ k) (he : E ∈ complete n k) :
    ((complete n k).filter (fun F => ¬ Disjoint E F)).card ≤ k*((n-1).choose (k-1)) := by
  let star (j : ℕ) := (complete n k).filter (fun F => j ∈ F)
  have hc : ((complete n k).filter (fun F => ¬ Disjoint E F)) ⊆ E.biUnion star := by
    intro F hF
    obtain ⟨hv,hm⟩ := mem_filter.mp hF
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hm
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,hj⟩⟩
  refine le_trans (card_le_card hc) (le_trans card_biUnion_le ?_)
  have hs : ∑ i ∈ E, (star i).card = E.card * ((n-1).choose (k-1)) :=
    sum_const_nat (fun i hi => degree_complete ((mem_powersetCard.mp he).1 hi) hk)
  exact (hs.trans (by rw [(mem_powersetCard.mp he).2])).le

variable [Fintype α] {q : α → ℝ} {f : (Fin k → α) → ℝ}

theorem meanMark (hu : ∑ a, q a = 1) (he : E ∈ complete n k) :
    avg q (fun x : Fin n → α => mark f x E) = avg q f := by
  simp only [mark,dif_pos he]
  exact restrictLaw hu (positions he) f

theorem independentMark (hu : ∑ a, q a = 1)
    (he : E ∈ complete n k) (hf' : F ∈ complete n k) (hd : Disjoint E F) :
    avg q (fun x : Fin n → α => mark f x E*mark f x F) = avg q f * avg q f := by
  simp only [mark,dif_pos he,dif_pos hf']
  refine disjointLaw hu (positions he) (positions hf') (fun i j ht => ?_) f f
  have hi := positionMem he i
  rw [ht] at hi
  exact disjoint_left.mp hd hi (positionMem hf' j)

theorem crossMark (hu : ∑ a, q a = 1) (hf : symmetric f) (i : Fin k)
    (he : E ∈ complete n k) {j : Fin n} (hj : j.val ∈ E) :
    avg q (fun x : Fin n → α => mark f x E * conditional q f i (x j)) =
      m2 q (conditional q f i) := by
  obtain ⟨u,hu'⟩ := hitPosition he hj
  simp only [mark,dif_pos he,← hu']
  exact (restrictLaw hu (positions he) (fun x => f x * conditional q f i (x u))).trans
    (projectionMoment q hf i u)

section Linearity
variable {I B : Type*} [Fintype I] [DecidableEq I]

theorem avgSum (q : α → ℝ) (s : Finset B) (g : B → (I → α) → ℝ) :
    avg q (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg q (g i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avgScale (q : α → ℝ) (c : ℝ) (g : (I → α) → ℝ) :
    avg q (fun x => c*g x) = c*avg q g := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avgDiv (q : α → ℝ) (g : (I → α) → ℝ) (c : ℝ) :
    avg q (fun x => g x/c) = avg q g/c := by
  simp only [avg,mul_div_assoc, sum_div]

theorem avgAdd (q : α → ℝ) (g h : (I → α) → ℝ) :
    avg q (fun x => g x + h x) = avg q g + avg q h := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avgSub (q : α → ℝ) (g h : (I → α) → ℝ) :
    avg q (fun x => g x - h x) = avg q g - avg q h := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avgConst (hu : ∑ a, q a = 1) (c : ℝ) :
    avg q (fun _ : I → α => c) = c := by
  simp only [avg,← sum_mul,massOne hu,one_mul]

theorem avgMono (hq : ∀ a, 0 ≤ q a) {g h : (I → α) → ℝ} (he : ∀ x, g x ≤ h x) :
    avg q g ≤ avg q h := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (massNonneg hq x)

end Linearity

theorem mixedDegree (hk : 1 ≤ k) (hu : ∑ a, q a = 1) (hb : isBit f)
    (hf : symmetric f) (i : Fin k) (j : Fin n) :
    avg q (fun x : Fin n → α => (degree (graph f x) j.val:ℝ) * conditional q f i (x j)) =
      ((n-1).choose (k-1):ℝ) * m2 q (conditional q f i) := by
  simp_rw [graphDegree hb,sum_mul]
  rw [avgSum q _ (fun E x => mark f x E * conditional q f i (x j))]
  have hh : ((complete n k).filter (fun E => j.val ∈ E)).card =
      (n-1).choose (k-1) := degree_complete (mem_range.mpr j.isLt) hk
  rw [sum_eq_card_nsmul (b:=m2 q (conditional q f i)) (fun E h => crossMark hu hf i
    (mem_filter.mp h).1 (mem_filter.mp h).2),hh,nsmul_eq_mul]

theorem lowerDegree (hk : 1 ≤ k) (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hb : isBit f) (hf : symmetric f) (i : Fin k) (j : Fin n) :
    ((n-1).choose (k-1):ℝ)^2 * m2 q (conditional q f i) ≤
      avg q (fun x : Fin n → α => (degree (graph f x) j.val:ℝ)^2) := by
  let d : ℝ := ((n-1).choose (k-1):ℝ)
  let a := fun x : Fin n → α => (degree (graph f x) j.val:ℝ)
  let b := fun x : Fin n → α => conditional q f i (x j)
  have he : avg q (fun x => a x*b x) = d * m2 q (conditional q f i) :=
    mixedDegree hk hu hb hf i j
  have hh : avg q (fun x => b x ^ 2) = m2 q (conditional q f i) :=
    oneCoordinate hu (fun t => (conditional q f i t)^2) j
  have h : avg q (fun x => (2*d)*(a x*b x) - d^2*(b x^2)) ≤ avg q (fun x => a x^2) := by
    refine avgMono hq (fun x => ?_)
    linarith only [sq_nonneg (a x-d*b x)]
  rw [avgSub,avgScale,avgScale,he,hh] at h
  change d^2 * m2 q (conditional q f i) ≤ avg q (fun x => a x^2)
  linarith only [h]

theorem lowerScore (hk : 1 ≤ k) (hn : k ≤ n) (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    m2 q (conditional q f i) ≤
      avg q (fun x : Fin n → α => secondMoment n k (score n (graph f x))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (hk.trans hn)
  have hd : 0 < ((n-1).choose (k-1):ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn 1)
  unfold secondMoment
  rw [avgDiv,le_div_iff₀ (by positivity)]
  have he (x : Fin n → α) : (score n (graph f x) : ℝ) =
      ∑ j : Fin n, (degree (graph f x) j.val:ℝ)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (degree (graph f x) j:ℝ)^2)]
    simp only [score,Nat.cast_sum,Nat.cast_pow]
  simp_rw [he]
  rw [avgSum q _ (fun j x => (degree (graph f x) (j:Fin n).val:ℝ)^2)]
  have hl := sum_le_sum (s:=univ) (fun j _ => lowerDegree hk hq hu hb hf i (j:Fin n))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  exact le_trans (le_of_eq (by ring)) hl

end ProductEvents
