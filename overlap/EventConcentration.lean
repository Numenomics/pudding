import EventGraph

/- A finite variance estimate. The error concerns the auxiliary number n
   of labelled vertices, not the sample size k. -/
noncomputable section
namespace ProductEvents
open Finset Overlap
open scoped Classical
variable {n k : ℕ} {E F : Finset ℕ} {α : Type*} [Fintype α]
  {q : α → ℝ} {f : (Fin k → α) → ℝ}

def centeredMark (q : α → ℝ) (f : (Fin k → α) → ℝ) (E : Finset ℕ) (x : Fin n → α) : ℝ :=
  mark f x E - avg q f

theorem marksUncorrelated (hu : ∑ a, q a = 1)
    (he : E ∈ complete n k) (hf' : F ∈ complete n k) (hd : Disjoint E F) :
    avg q (fun x : Fin n → α => centeredMark q f E x * centeredMark q f F x) = 0 := by
  let p := avg q f
  have heq (x : Fin n → α) : centeredMark q f E x * centeredMark q f F x =
       (mark f x E * mark f x F - p*mark f x E) - p*mark f x F + p^2 := by
    unfold centeredMark p
    ring
  simp_rw [heq]
  rw [avgAdd,avgSub,avgSub,avgScale,avgScale,avgConst hu,independentMark hu he hf' hd,
      meanMark hu he,meanMark hu hf']
  unfold p
  ring

theorem markCovBound (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hb : isBit f) (he : E ∈ complete n k) (hf' : F ∈ complete n k) :
    avg q (fun x : Fin n → α => centeredMark q f E x * centeredMark q f F x) ≤
      if ¬ Disjoint E F then 1 else 0 := by
  by_cases hd : Disjoint E F
  · rw [marksUncorrelated hu he hf' hd,if_neg (not_not.mpr hd)]
  rw [if_pos hd,← avgConst (I:=Fin n) hu 1]
  refine avgMono hq (fun x => ?_)
  have ha (A : Finset ℕ) : |centeredMark q f A x| ≤ 1 := by
    rw [abs_le]
    obtain ⟨hl,hh⟩ := bitRange hq hu hb
    unfold centeredMark
    rcases markBit hb x A with h|h <;> constructor <;> linarith
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_mul (ha E) (ha F) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem oneCovBound (hk : 1 ≤ k) (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hb : isBit f) (he : E ∈ complete n k) :
    (∑ F ∈ complete n k, avg q (fun x : Fin n → α => centeredMark q f E x * centeredMark q f F x))
      ≤ (k:ℝ)*((n-1).choose (k-1):ℝ) := by
  have h := sum_le_sum (s:=complete n k) (fun _ hf' => markCovBound hq hu hb he hf')
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (by exact_mod_cast intersectBound hk he)

theorem centeredCount (hn : k ≤ n) (hb : isBit f) (x : Fin n → α) :
    edgeDensity n k (graph f x).card - avg q f =
      (∑ E ∈ complete n k, centeredMark q f E x)/(n.choose k:ℝ) := by
  have hd : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold edgeDensity centeredMark
  rw [graphCount hb,sum_sub_distrib,sum_const,card_complete,nsmul_eq_mul]
  field_simp

theorem densityVariance (hk : 1 ≤ k) (hn : k ≤ n) (hq : ∀ a, 0 ≤ q a)
    (hu : ∑ a, q a = 1) (hb : isBit f) :
    avg q (fun x : Fin n → α => (edgeDensity n k (graph f x).card - avg q f)^2)
      ≤ (k:ℝ)^2/n := by
  have hd : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hk.trans hn
  have inc : (n:ℝ)*((n-1).choose (k-1):ℝ) = (n.choose k:ℝ)*(k:ℝ) := by
    have h : n*(n-1).choose (k-1) = n.choose k*k := by
      cases n with
      | zero => omega
      | succ n =>
        cases k with
        | zero => omega
        | succ k => exact Nat.succ_mul_choose_eq n k
    exact_mod_cast h
  simp_rw [centeredCount hn hb,div_pow,sq (∑ E ∈ complete n k, centeredMark q f E _),sum_mul_sum]
  let g (E F : Finset ℕ) (x : Fin n → α) := centeredMark q f E x * centeredMark q f F x
  rw [avgDiv,avgSum q _ (fun E x => ∑ F ∈ complete n k, g E F x)]
  simp_rw [avgSum q _ (g _)]
  have he := sum_le_sum (s:=complete n k) (fun E h => oneCovBound hk hq hu hb h)
  rw [sum_const,card_complete,nsmul_eq_mul] at he
  rw [div_le_div_iff₀ (by positivity) hn']
  apply le_trans (mul_le_mul_of_nonneg_right he hn'.le)
  exact le_of_eq (by linear_combination ((n.choose k:ℝ) * (k:ℝ)) * inc)

end ProductEvents
