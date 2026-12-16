import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Posterior.SequentialReserve
/- Sampling with a fixed number of addresses. All masses in this file are
   in units of one address. The leaf space can include a failure symbol.
   A table may be refined before the ordered split and projected afterwards. -/
variable {ι J : Type*} [Fintype ι] [Fintype J]

/- A finite quadrature version of the slice comparison. The lower
   conditional continuation F and the lower volume V can be unrelated. -/
theorem slices {g w f v : ι → ℝ} {a b F V δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : 0 ≤ V)
    (hg : ∀ i, 0 ≤ g i) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, F ≤ f i) (hv : ∀ i, V ≤ v i)
    (hδ : δ ≤ ∑ i, w i) :
    (a * ∑ i, g i)*F + b*δ*V ≤
        ∑ i, (a*g i*f i + b*w i*v i) := by
  rw [sum_add_distrib]
  apply add_le_add
  · rw [mul_sum,sum_mul]
    exact sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hf i) (mul_nonneg ha (hg i)))
  · calc
      _ ≤ (b * ∑ i, w i) * V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hb) hV
      _ ≤ _ := by
        rw [mul_sum,sum_mul]
        exact sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hv i) (mul_nonneg hb (hw i)))

theorem one_step {R W Z B : ℝ}
    (hw : 0 < W) (h : W ≤ R) (hz : 0 ≤ Z) (hb : B ≤ Z) :
    B ≤ R*(Z/W) := by
  have he : W*(Z/W) = Z := by
    rw [mul_div_cancel₀ _ hw.ne']
  exact (hb.trans he.ge).trans (mul_le_mul_of_nonneg_right h (div_nonneg hz hw.le))

theorem path {R W Z : ℕ → ℝ} {n : ℕ}
    (h0 : W 0 ≤ R 0)
    (hp : ∀ j < n, 0 < W j)
    (hz : ∀ j < n, 0 ≤ Z j)
    (hc : ∀ j < n, W (j+1) ≤ Z j)
    (hk : ∀ j < n, R (j+1) = R j * (Z j / W j)) :
    W n ≤ R n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hz i (Nat.lt_succ_of_lt hi))
      (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    rw [hk n (Nat.lt_succ_self _)]
    exact one_step (hp n (Nat.lt_succ_self _)) h
      (hz n (Nat.lt_succ_self _)) (hc n (Nat.lt_succ_self _))

theorem leaf {R W Z : ℕ → ℝ} {n : ℕ} {p : ℝ}
    (h0 : W 0 ≤ R 0)
    (hp : ∀ j < n, 0 < W j)
    (hz : ∀ j < n, 0 ≤ Z j)
    (hc : ∀ j < n, W (j+1) ≤ Z j)
    (hk : ∀ j < n, R (j+1) = R j * (Z j / W j))
    (hl : W n = p + 1) :
    p + 1 ≤ R n := by
  rw [← hl]
  exact path h0 hp hz hc hk

/- Number of integers in [x,y) is ceil(y)-ceil(x). The resulting leaf
   deficit is at most one even when an endpoint is an integer. -/
theorem interval {x y : ℝ} (hx : 0 ≤ x) :
    (y - x) - ((⌈y⌉₊ - ⌈x⌉₊ : ℕ) : ℝ) ≤ 1 := by
  have hy : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have ht : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have ha : (⌈y⌉₊ : ℝ) ≤ ((⌈y⌉₊ - ⌈x⌉₊ : ℕ) : ℝ) + (⌈x⌉₊ : ℝ) := by
    exact_mod_cast (show ⌈y⌉₊ ≤ (⌈y⌉₊ - ⌈x⌉₊) + ⌈x⌉₊ by omega)
  linarith

def deficit (p q : ι → ℝ) : ℝ := ∑ i, max 0 (p i - q i)

theorem retained {p a t : ℝ} {b : ℕ} (h : p+1 ≤ a)
    (h' : t - (b:ℝ) ≤ 1) :
    max 0 (p-(b:ℝ)) ≤ max 0 (a-t) := by
  exact max_le_max le_rfl (by linarith)

theorem decode {p a t : ι → ℝ} {b : ι → ℕ} {good : ι → Prop}
    [DecidablePred good]
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, good i → p i + 1 ≤ a i)
    (h' : ∀ i, good i → t i - (b i:ℝ) ≤ 1) :
    deficit p (fun i => (b i:ℝ)) ≤
      (∑ i, if good i then 0 else p i) + deficit a t := by
  unfold deficit
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · simpa only [zero_add] using retained (h i hi) (h' i hi)
  · have hh : (0:ℝ) ≤ b i := by positivity
    have hu := le_max_left (0:ℝ) (a i-t i)
    exact max_le (by linarith [hp i]) (by linarith)

/- No injectivity of the reporting map is needed. The estimate charges
   one address per refined leaf before any merging. -/
def project [DecidableEq J] (f : ι → J) (p : ι → ℝ) (j : J) : ℝ :=
  ∑ i, if f i = j then p i else 0

theorem postprocess [DecidableEq J] (f : ι → J) (p q : ι → ℝ) :
    deficit (project f p) (project f q) ≤ deficit p q := by
  let d := fun i => max 0 (p i-q i)
  have he (j : J) : max 0 (project f p j - project f q j) ≤ project f d j := by
    unfold project
    apply max_le
    · exact sum_nonneg (fun i _ => by
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl)
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    split_ifs
    · exact le_max_right _ _
    · simp
  unfold deficit
  apply (sum_le_sum (s:=univ) (fun j _ => he j)).trans
  unfold project
  rw [sum_comm]
  simp [d]

theorem finite_address [DecidableEq J] (f : ι → J)
    {p a x y : ι → ℝ} {good : ι → Prop} [DecidablePred good]
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, good i → p i + 1 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) :
    deficit (project f p)
        (project f (fun i => ((⌈y i⌉₊ - ⌈x i⌉₊ : ℕ) : ℝ))) ≤
      (∑ i, if good i then 0 else p i) + deficit a (fun i => y i - x i) :=
  (postprocess _ _ _).trans (decode hp h (fun i _ => interval (hx i)))

theorem bit_margin {err root volume Q : ℝ}
    (hroot : root ≤ 1 - 99987064 / 10^14)
    (hvol : volume ≤ 95788145 / 10^14)
    (hq : Q ≤ 99987247 / 10^14)
    (he : err ≤ Q + 1/10^19 + 1/2^53 + 1/2^52 + 1/2^50 + 1/2^52) :
    root + volume ≤ 1 ∧ err < 1 / 1000000 := by
  constructor <;> linarith

end Posterior.SequentialReserve
