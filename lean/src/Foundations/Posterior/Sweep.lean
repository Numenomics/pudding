import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace Posterior.OrderedSweeps

/- An abstract scan with the pointwise conditional comparison proved in
   the paper. Each vertex is visited once, in increasing order. -/
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def cost (d r : ℝ) : ℝ := min 1 (max 0 ((d-r)/4))

def good (earlier later : ι → Finset ι) (k : ℝ) : Prop :=
  (∀ i, ∀ j ∈ earlier i, j < i) ∧ (∀ i, ((later i).card : ℝ) ≤ k)

def scan (earlier later : ι → Finset ι) (before after : ι → ℝ) : Prop :=
  ∀ i r, 0 ≤ r →
    (∑ j ∈ earlier i, cost (after j) r) + (∑ j ∈ later i, cost (before j) r) ≤ r →
    after i ≤ r

theorem no_cost (d r : ℝ) (hd : d ≤ r) : cost d r = 0 := by
  unfold cost
  rw [max_eq_left (by linarith),min_eq_right (by norm_num)]

theorem ordered {e l : ι → Finset ι} {b a : ι → ℝ} {k r : ℝ}
    (order : good e l k) (run : scan e l b a) (hr : 0 ≤ r)
    (bound : ∀ i, ∑ j ∈ l i, cost (b j) r ≤ r) : ∀ i, a i ≤ r := by
  let bad := univ.filter (fun i => r < a i)
  by_contra hf
  have hn : bad.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp hf
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hi⟩⟩
  let i := bad.min' hn
  have fail : r < a i := (mem_filter.mp (min'_mem _ hn)).2
  have hs : ∑ j ∈ e i, cost (a j) r = 0 := by
    apply sum_eq_zero
    intro j hj
    apply no_cost
    by_contra h
    have mem : j ∈ bad := mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩
    exact (not_le_of_gt (order.1 i j hj)) (min'_le _ _ mem)
  have hc := bound i
  exact fail.not_ge (run i r hr (by rw [hs,zero_add]; exact hc))

theorem start {e l : ι → Finset ι} {b a : ι → ℝ} {k : ℝ}
    (order : good e l k) (run : scan e l b a) (hk : 0 ≤ k) :
    ∀ i, a i ≤ k := by
  apply ordered order run hk
  intro i
  calc
    _ ≤ ∑ _j ∈ l i, (1:ℝ) := sum_le_sum (fun j _ => min_le_left _ _)
    _ = ((l i).card:ℝ) := by simp
    _ ≤ k := order.2 i

theorem next_bound {e l : ι → Finset ι} {b a : ι → ℝ} {k D : ℝ}
    (order : good e l k) (run : scan e l b a) (hk : 0 ≤ k)
    (hd : 0 ≤ D) (prev : ∀ i, b i ≤ D) : ∀ i, a i ≤ k/(k+4)*D := by
  let r := k/(k+4)*D
  have hp : 0 < k+4 := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r ≤ D := by
    unfold r
    field_simp
    nlinarith
  apply ordered order run hr
  intro i
  calc
    _ ≤ ∑ _j ∈ l i, (D-r)/4 := by
      apply sum_le_sum
      intro j _
      apply (min_le_right _ _).trans
      exact max_le (by linarith) (by linarith only [prev j])
    _ = ((l i).card:ℝ)*((D-r)/4) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ k*((D-r)/4) := mul_le_mul_of_nonneg_right (order.2 i) (by linarith)
    _ = r := by unfold r; field_simp; ring

theorem distance {e l : ι → Finset ι} {k : ℝ}
    (order : good e l k) (gap : ℕ → ι → ℝ)
    (runs : ∀ t, scan e l (gap t) (gap (t+1))) (hk : 0 ≤ k) (t : ℕ) :
    ∀ i, gap (t+1) i ≤ k * (k/(k+4))^t := by
  induction t with
  | zero =>
    rw [pow_zero,mul_one]
    exact start order (runs 0) hk
  | succ t ih =>
    intro i
    have h := next_bound order (runs (t+1)) hk (by positivity) ih i
    rw [pow_succ]
    linarith only [h]

omit [LinearOrder ι] in
theorem edge_sum {k : ℝ} {l : ι → Finset ι} (h : ∀ i, ((l i).card : ℝ) ≤ k) :
    (∑ i, ((l i).card:ℝ)^2) ≤ k * (∑ i, ((l i).card:ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i) (by positivity)

/- The remaining hypotheses are supplied by the KL comparison, midpoint
   quadrature and ticket analysis. This is the final fixed numerical step. -/
theorem forest_calculation (mix hist mass bits stop : ℝ)
    (hm : mix ≤ 8192/(8*5^13))
    (hh : hist ≤ (1/(2:ℝ)^40)*44870/(8*(1-(1/(2:ℝ)^41))))
    (hq : mass ≤ (1/(2:ℝ)^80)*64*15*(1048576+1048576/2))
    (hb : bits ≤ (1/(2:ℝ)^89)*64*15*1048576)
    (hs : stop ≤ 1/(2:ℝ)^180) :
    mix+hist+mass+bits+stop < 844/1000000000 := by
  linarith only [hm,hh,hq,hb,hs]

theorem forest_roots :
    (64:ℝ)*1048576 ≤ 8192^2 ∧ (2:ℝ)*64*15*1048576 ≤ 44870^2 := by
  norm_num

/- The lower bound for disjoint edges uses these elementary inequalities.
   Log convexity is supplied by a positive self-adjoint transition. -/
theorem log_convex_growth (a : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (h0 : 0 < a 0) (h1 : r*a 0 ≤ a 1)
    (hc : ∀ n, (a (n+1))^2 ≤ a n * a (n+2)) (n : ℕ) :
    a 0 * r^n ≤ a n ∧ r*a n ≤ a (n+1) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨le_rfl,h1⟩
  | succ n ih =>
    have hp : 0 < a n := lt_of_lt_of_le (by positivity) ih.1
    have hq : 0 < a (n+1) := lt_of_lt_of_le (mul_pos hr hp) ih.2
    constructor
    · rw [pow_succ]
      nlinarith only [ih.2,mul_le_mul_of_nonneg_left ih.1 hr.le]
    · apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [hc n,mul_le_mul_of_nonneg_right ih.2 hq.le]

theorem mean_shift (L J C V : ℝ) (hl : 0 ≤ L)
    (hv : L^2*(L-J)+3/2*L*(J-L^2)*(J-C) ≤ V)
    (hL : (173434:ℝ)/1000000 ≤ L) (hU : L ≤ 173598/1000000)
    (hj : 64330/1000000 ≤ J) (hk : J ≤ 64494/1000000)
    (hc : C ≤ 31252/1000000) :
    357/100000 < V := by
  have hp : (173434:ℝ)/1000000 ≤ L := hL
  have hn : L^2 ≤ (173598/1000000:ℝ)^2 := pow_le_pow_left₀ hl hU _
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 173434/1000000) hp 2
  have h₁ := mul_le_mul h2
    (show (173434-64494)/1000000 ≤ L-J by linarith)
    (by norm_num) (sq_nonneg L)
  have h₃ := mul_le_mul hp (show 64330/1000000-(173598/1000000:ℝ)^2 ≤ J-L^2 by linarith)
    (by norm_num) hl
  have h₄ := mul_le_mul h₃ (show (64330-31252)/1000000 ≤ J-C by linarith)
    (by norm_num) (by nlinarith)
  linarith only [h₁,h₄,hv]

end Posterior.OrderedSweeps
