import SymmetricEvent

/- Sharpness with a binary law, independent of the external upper bound. -/
noncomputable section
namespace ProductEvents
open Finset
variable {k : ℕ}

def binaryLaw (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
def allTrue (x : Fin k → Bool) : ℝ := ∏ j, if x j then (1:ℝ) else 0

theorem binaryUnit (r : ℝ) : ∑ b, binaryLaw r b = 1 := by simp [binaryLaw]
theorem binaryPos {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ binaryLaw r b := by
  cases b
  · exact sub_nonneg.mpr hr.2
  · exact hr.1

theorem allTrueBit (k : ℕ) : isBit (@allTrue k) := by
  intro x
  by_cases h : ∀ i, x i = true
  · right
    simp [allTrue,h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    left
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem allTrueSymmetric (k : ℕ) : symmetric (@allTrue k) :=
  fun e x => Equiv.prod_comp e (fun j => if x j then (1:ℝ) else 0)

theorem allMean (k : ℕ) (r : ℝ) : avg (binaryLaw r) (@allTrue k) = r^k := by
  unfold avg mass allTrue
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => Bool) (fun _ b =>
        binaryLaw r b * (if b then (1:ℝ) else 0))]
  simp [binaryLaw]

theorem allFalseConditional (i : Fin k) (r : ℝ) :
    conditional (binaryLaw r) allTrue i false = 0 := by
  unfold conditional
  have he (x : Fin k → Bool) (h : x i = false) : allTrue x = 0 :=
    prod_eq_zero (mem_univ i) (by simp [h])
  rw [sum_eq_zero,zero_div]
  intro x _
  by_cases h : x i = false <;> simp [h,he]

theorem allTrueConditional (i : Fin k) {r : ℝ} (hr : 0 < r) :
    conditional (binaryLaw r) allTrue i true = r^(k-1) := by
  have h := conditionalMean (binaryLaw r) allTrue i
  rw [Fintype.sum_bool,allFalseConditional,mul_zero,add_zero,allMean] at h
  have hi := i.isLt
  have hk : k - 1 + 1 = k := by omega
  apply mul_left_cancel₀ hr.ne'
  rw [← pow_succ',hk]
  exact h

theorem allTrueVariance (i : Fin k) {r : ℝ} (hr : 0 < r) :
    projectionVariance (binaryLaw r) allTrue i = r^(2*k-1)*(1-r) := by
  rw [centeredIdentity (binaryUnit r),m2,Fintype.sum_bool,allFalseConditional,
      allTrueConditional i hr,allMean]
  simp only [binaryLaw,ite_true,Bool.false_eq_true,ite_false,zero_pow (by decide : 2≠0),
    mul_zero,add_zero,← pow_mul]
  have hi := i.isLt
  have h1 : 2*k-1 = (k-1)*2+1 := by omega
  have h2 : k*2 = (2*k-1)+1 := by omega
  rw [h2,pow_succ r (2*k-1),h1,pow_succ]
  ring

theorem maximumWitness (hk : 1 ≤ k) (i : Fin k) :
    ∃ (q : Bool → ℝ) (f : (Fin k → Bool) → ℝ),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ isBit f ∧ symmetric f ∧
      (k:ℝ) * projectionVariance q f i = (1-1/(2*(k:ℝ)))^(2*k-1)/2 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  let r := 1-1/(2*(k:ℝ))
  have hr : 0 < r := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hl : r ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨binaryLaw r,allTrue,binaryPos ⟨hr.le,hl⟩,binaryUnit r,
      allTrueBit k,allTrueSymmetric k,?_⟩
  rw [allTrueVariance i hr]
  have he : 1-r = 1/(2*(k:ℝ)) := by unfold r; ring
  rw [he]
  change (k:ℝ) * (r^(2*k-1) * (1/(2*k))) = r^(2*k-1)/2
  have hk' : (0:ℝ) < k := by linarith
  field_simp

end ProductEvents
