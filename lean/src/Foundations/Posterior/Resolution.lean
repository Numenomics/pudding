import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Posterior.BitBudget
variable {ι : Type*}

/- Masses are measured in units of one tape atom. A law on N addresses
   has nonnegative integer counts summing to N, and the loss defined below
   is N times its total variation error. -/

def rem (x : ℝ) := x - (⌊x⌋₊ : ℝ)
def price (x t : ℝ) := min (rem x) t - t * rem x

theorem rem_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rem x ∧ rem x < 1 := by
  unfold rem
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le hx)
  · linarith only [Nat.lt_floor_add_one x]

theorem price_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ price x t := by
  have h := rem_bounds hx
  unfold price
  apply sub_nonneg.mpr
  apply le_min
  · exact mul_le_of_le_one_left h.1 ht'
  · exact mul_le_of_le_one_right ht h.2.le

theorem price_upper {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    price x t ≤ (1-t) * min x t := by
  have rx : rem x ≤ x := sub_le_self _ (by positivity)
  have r := (rem_bounds hx).1
  have hs : min (rem x) t ≤ min x t := min_le_min_right _ rx
  have hh := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht')
  have k := mul_le_mul_of_nonneg_left (min_le_left (rem x) t) ht
  unfold price
  linarith only [hh,k]

theorem price_lower {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    min x t - t * min x 1 ≤ price x t := by
  rcases le_or_gt 1 x with h|h
  · rw [min_eq_right h,min_eq_right (ht'.trans h),mul_one,sub_self]
    exact price_nonneg hx ht ht'
  · have hf : ⌊x⌋₊ = 0 := by
      by_contra hn
      have h1 : (1:ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      linarith only [h1,h,Nat.floor_le hx]
    simp [price,rem,hf,min_eq_left h.le]

theorem atom_lower {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (b : ℕ) :
    price x t ≤ max 0 (x - (b:ℝ)) + t * ((b:ℝ) - x) := by
  rcases le_or_gt b ⌊x⌋₊ with h|h
  · have hb : (b:ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
    have h1 := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hb)
    have h2 := min_le_left (rem x) t
    rw [max_eq_right (sub_nonneg.mpr (hb.trans (Nat.floor_le hx)))]
    unfold price rem at *
    linarith only [h1,h2]
  · have hb : (⌊x⌋₊ : ℝ) + 1 ≤ (b:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    have h1 := mul_le_mul_of_nonneg_left hb ht
    have h2 := min_le_right (rem x) t
    have h3 := le_max_left (0:ℝ) (x-b)
    unfold price rem at *
    linarith only [h1,h2,h3]

theorem atom_floor {x t : ℝ} (hx : 0 ≤ x) (h : rem x ≤ t) :
    price x t = max 0 (x - (⌊x⌋₊:ℝ)) + t * ((⌊x⌋₊:ℝ) - x) := by
  unfold price
  rw [min_eq_left h,max_eq_right (sub_nonneg.mpr (Nat.floor_le hx))]
  unfold rem
  ring

theorem atom_up {x t : ℝ} (h : t ≤ rem x) :
    price x t = max 0 (x - ((⌊x⌋₊:ℝ)+1)) + t * (((⌊x⌋₊:ℝ)+1) - x) := by
  unfold price
  rw [min_eq_right h,max_eq_left (sub_nonpos.mpr (Nat.lt_floor_add_one x).le)]
  unfold rem
  ring

theorem top (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) :
    ∃ (T : Finset ι) (t : ℝ), T ⊆ s ∧ T.card = k ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (∀ i ∈ T, t ≤ f i) ∧ (∀ i ∈ s, i ∉ T → f i ≤ t) := by
  classical
  induction k generalizing s with
  | zero =>
    exact ⟨∅,1,empty_subset _,card_empty,zero_le_one,le_rfl,by simp,
      fun i _ _ => (hf i).2⟩
  | succ k ih =>
    obtain ⟨i,hi,imax⟩ := s.exists_max_image f
      (card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) hk))
    have h : k ≤ (s.erase i).card := by
      rw [card_erase_of_mem hi]
      omega
    obtain ⟨U,u,us,uk,hu,hu',h1,h2⟩ := ih (s.erase i) h
    have hn : i ∉ U := fun hmem => notMem_erase i s (us hmem)
    refine ⟨insert i U,min (f i) u,?_,?_,le_min (hf i).1 hu,
      (min_le_right _ _).trans hu',?_,?_⟩
    · exact insert_subset hi (us.trans (erase_subset _ _))
    · rw [card_insert_of_notMem hn,uk]
    · intro j hj
      rcases mem_insert.mp hj with hji|hj'
      · subst j
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (h1 j hj')
    · intro j hj hj'
      have hji : j ≠ i := fun e => hj' (mem_insert.mpr (Or.inl e))
      have hjU : j ∉ U := fun he => hj' (mem_insert.mpr (Or.inr he))
      exact le_min (imax j hj) (h2 j (mem_erase.mpr ⟨hji,hj⟩) hjU)

variable [Fintype ι]

def loss (a : ι → ℝ) (b : ι → ℕ) := ∑ i, max 0 (a i - (b i:ℝ))
def clip (a : ι → ℝ) (u : ℝ) := ∑ i, min (a i) u
def dual (a : ι → ℝ) (t : ℝ) := ∑ i, price (a i) t

theorem weak_dual {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {N : ℕ}
    (hs : ∑ i, a i = (N:ℝ)) {b : ι → ℕ} (hb : ∑ i, b i = N)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dual a t ≤ loss a b := by
  have hh := sum_le_sum (s:=univ) (fun i _ => atom_lower (ha i) ht ht' (b i))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← Nat.cast_sum,hb,hs,
      sub_self,mul_zero,add_zero] at hh
  exact hh

theorem attain {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {N : ℕ}
    (hs : ∑ i, a i = (N:ℝ)) :
    ∃ (b : ι → ℕ) (t : ℝ), (∑ i, b i) = N ∧ 0 ≤ t ∧ t ≤ 1 ∧
        dual a t = loss a b := by
  classical
  let d : ι → ℕ := fun i => ⌊a i⌋₊
  let M := ∑ i, d i
  have hm : M ≤ N := by
    have hh := sum_le_sum (s:=univ) (fun i _ => Nat.floor_le (ha i))
    rw [← Nat.cast_sum,hs] at hh
    exact_mod_cast hh
  have hre : ∑ i, rem (a i) = ((N-M:ℕ):ℝ) := by
    unfold rem
    rw [sum_sub_distrib,hs,← Nat.cast_sum,Nat.cast_sub hm]
  have hk : N-M ≤ (univ:Finset ι).card := by
    have hh := sum_le_sum (s:=univ) (fun i _ => (rem_bounds (ha i)).2.le)
    rw [hre,sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  obtain ⟨T,t,_,hT,ht,ht',hyes,hno⟩ :=
    top (fun i => rem (a i)) (fun i => ⟨(rem_bounds (ha i)).1,(rem_bounds (ha i)).2.le⟩)
       univ (N-M) hk
  let b : ι → ℕ := fun i => d i + if i ∈ T then 1 else 0
  have hb : ∑ i, b i = N := by
    have hh : ∑ i, (if i ∈ T then (1:ℕ) else 0) = T.card := by simp
    unfold b
    rw [sum_add_distrib,hh,hT]
    exact Nat.add_sub_of_le hm
  refine ⟨b,t,hb,ht,ht',?_⟩
  have he (i : ι) : price (a i) t =
       max 0 (a i - (b i:ℝ)) + t * ((b i:ℝ) - a i) := by
    by_cases h : i ∈ T
    · simpa [b,d,h] using atom_up (hyes i h)
    · simpa [b,d,h] using atom_floor (ha i) (hno i (mem_univ _) h)
  unfold dual loss
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← Nat.cast_sum,hb,hs,
      sub_self,mul_zero,add_zero]

theorem exact_threshold {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {N : ℕ}
    (hs : ∑ i, a i = (N:ℝ)) :
    ∃ (b : ι → ℕ) (t : ℝ), (∑ i, b i) = N ∧ 0 ≤ t ∧ t ≤ 1 ∧
      dual a t = loss a b ∧
      (∀ r : ι → ℕ, ∑ i, r i = N → loss a b ≤ loss a r) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → dual a u ≤ dual a t := by
  obtain ⟨b,t,hb,ht,ht',h⟩ := attain ha hs
  refine ⟨b,t,hb,ht,ht',h,?_,?_⟩
  · intro r hr
    rw [←h]
    exact weak_dual ha hs hr ht ht'
  · intro u hu hu'
    rw [h]
    exact weak_dual ha hs hb hu hu'

theorem clipped_lower {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {N : ℕ}
    (hs : ∑ i, a i = (N:ℝ)) {b : ι → ℕ} (hb : ∑ i, b i = N)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    clip a t - t * clip a 1 ≤ loss a b := by
  refine le_trans ?_ (weak_dual ha hs hb ht ht')
  unfold clip dual
  rw [mul_sum,←sum_sub_distrib]
  exact sum_le_sum (fun i _ => price_lower (ha i) ht ht')

theorem clipped_upper {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {N : ℕ}
    (hs : ∑ i, a i = (N:ℝ)) :
    ∃ (b : ι → ℕ) (t : ℝ), (∑ i, b i) = N ∧ 0 ≤ t ∧ t ≤ 1 ∧
      loss a b ≤ (1-t) * clip a t := by
  obtain ⟨b,t,hb,ht,ht',he⟩ := attain ha hs
  refine ⟨b,t,hb,ht,ht',?_⟩
  rw [←he]
  unfold clip dual
  rw [mul_sum]
  exact sum_le_sum (fun i _ => price_upper (ha i) ht ht')

/- The deterministic finite-prefix decoder loses at most one address per
   output interval. Charging the clipped mass of the target directly
   saves one copy of the transition discrepancy. -/
theorem address_charge {p q : ℝ} (b : ℕ) (hp : 0 ≤ p) (hq : q - (b:ℝ) ≤ 1) :
    max 0 (p - (b:ℝ)) ≤ min p 1 + max 0 (p - q) := by
  have h0 := le_max_left (0:ℝ) (p-q)
  have h1 := le_max_right (0:ℝ) (p-q)
  have hn : (0:ℝ) ≤ b := by positivity
  rcases le_total p 1 with h|h
  · rw [min_eq_left h]
    exact max_le (by linarith) (by linarith)
  · rw [min_eq_right h]
    exact max_le (by linarith) (by linarith)

theorem padded_decoder {p q : ι → ℝ} {b : ι → ℕ}
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, q i - (b i:ℝ) ≤ 1) :
    loss p b ≤ clip p 1 + ∑ i, max 0 (p i - q i) := by
  unfold loss clip
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => address_charge _ (hp i) (h i))

theorem mass_table {R U W : ℝ}
    (hR : R ≤ 99960520/100000000000000) (hU : U ≤ 1/2^50)
    (hW : W ≤ R + U) : W < 1 / 1000000 := by
  linarith

/- Finite positive comparison measures. The reference weights need not be
   counting measure. This is the conditioning step in the clipped-mass proof. -/
variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

def wclip (w a : α → ℝ) (u : ℝ) := ∑ j, w j * min (a j) u

theorem scalars {p : ι → ℝ} {w a : α → ℝ} {δ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → clip p t ≤ wclip w a t + δ)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    (∑ i, min (c*p i) u) ≤ (∑ j, w j * min (c*a j) u) + c*δ := by
  rcases eq_or_lt_of_le hc with hz|hh
  · subst c
    simp [min_eq_left hu]
  have hv := mul_le_mul_of_nonneg_left (h (u/c) (div_nonneg hu hc)) hc
  unfold clip wclip at hv
  rw [mul_add,mul_sum,mul_sum] at hv
  have eq (x : ℝ) : c * min x (u/c) = min (c*x) u := by
    rcases le_total (c*x) u with hx|hx
    · have h1 : x ≤ u/c := (le_div_iff₀ hh).mpr (by rwa [mul_comm])
      rw [min_eq_left hx,min_eq_left h1]
    · have h1 : u/c ≤ x := (div_le_iff₀ hh).mpr (by rwa [mul_comm])
      rw [min_eq_right hx,min_eq_right h1,mul_div_cancel₀ _ hh.ne']
  have eq' (j : α) : c*(w j*min (a j) (u/c)) = w j * min (c * a j) u := by
    rw [mul_left_comm,eq]
  simp_rw [eq',eq] at hv
  exact hv

theorem combine {p : ι → ℝ} {s : ι → κ → ℝ}
    {w a : α → ℝ} {v b : β → ℝ} {δ ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ps : ∑ i, p i = 1)
    (hv : ∀ j, 0 ≤ v j) (hb : ∀ j, 0 ≤ b j) (bs : ∑ j, v j*b j = 1)
    (h : ∀ t : ℝ, 0 ≤ t → clip p t ≤ wclip w a t + δ)
    (g : ∀ i, ∀ t : ℝ, 0 ≤ t → clip (s i) t ≤ wclip v b t + ε)
    {u : ℝ} (hu : 0 ≤ u) :
    (∑ i, ∑ k, min (p i*s i k) u) ≤
          (∑ j, v j * ∑ l, w l * min (b j * a l) u) + δ + ε := by
  have h1 := sum_le_sum (s:=univ) (fun i _ => scalars (g i) (hp i) hu)
  rw [sum_add_distrib,←sum_mul,ps,one_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun i j => v j * min (p i*b j) u)] at h1
  apply h1.trans
  apply add_le_add_left
  have h2 := sum_le_sum (s:=univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (scalars h (hb j) hu) (hv j))
  simp_rw [mul_add,←mul_assoc (v _) (b _) δ] at h2
  rw [sum_add_distrib,←sum_mul,bs,one_mul] at h2
  calc
    _ = ∑ j, v j * ∑ i, min (b j*p i) u := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_comm (p i)]
    _ ≤ _ := h2

end Posterior.BitBudget
