import EventConcentration
import EventProfile
import DegreeLimit

/- Transfer from Overlap.MainClaim to the first-order projection of
   any symmetric event on a finite iid alphabet. -/
noncomputable section
namespace ProductEvents
open Finset Filter Overlap
open scoped Classical
variable {n k : ℕ} {α : Type*} [Fintype α]
  {q : α → ℝ} {f : (Fin k → α) → ℝ}

omit [Fintype α] in
theorem densityRange (hn : k ≤ n) (x : Fin n → α) :
    edgeDensity n k (graph f x).card ∈ Set.Icc (0:ℝ) 1 := by
  have hh : (graph f x).card ≤ n.choose k :=
    (card_le_card (uniformGraph f x)).trans_eq (card_complete n k)
  have hd : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold edgeDensity
  exact ⟨by positivity, (div_le_one hd).mpr (by exact_mod_cast hh)⟩

theorem profileError (hk : 1 ≤ k) {p u e : ℝ} (he : 0 < e)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    profile k u ≤ profile k p + e + (4/e)*(u-p)^2 := by
  have hl := le_trans (le_abs_self _) (profileLipschitz hk hu hp)
  have hs := sq_nonneg (2*|u-p|-e)
  have hs' : 4*|u-p| ≤ e + (4/e)*(u-p)^2 := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_add,← mul_assoc e (4/e),mul_div_cancel₀ _ he.ne']
    linarith only [hs,sq_abs (u-p)]
  linarith only [hl,hs']

theorem transfer (h : DegreeControl k) (hk : 1 ≤ k) (hq : ∀ a, 0 ≤ q a)
    (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    m2 q (conditional q f i) ≤ profile k (avg q f) := by
  by_contra! hfalse
  let e := (m2 q (conditional q f i) - profile k (avg q f))/4
  have he : 0 < e := by unfold e; linarith only [hfalse]
  obtain ⟨M,hM⟩ := exists_nat_gt ((4/e)*(k:ℝ)^2/e)
  obtain ⟨n,hc,hn,hm⟩ :=
    ((h e he).and ((eventually_ge_atTop k).and (eventually_ge_atTop M))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hk.trans hn
  have hc' (x : Fin n → α) : secondMoment n k (score n (graph f x)) ≤
      profile k (avg q f) + 2*e + (4/e)*(edgeDensity n k (graph f x).card - avg q f)^2 := by
    have hg := hc (graph f x) (uniformGraph f x)
    have hl := profileError hk he (bitRange hq hu hb) (densityRange (f:=f) hn x)
    linarith only [hg,hl]
  have hx := (lowerScore hk hn hq hu hb hf i).trans (avgMono hq hc')
  rw [avgAdd,avgConst hu,avgScale] at hx
  have he' : (4/e)*((k:ℝ)^2/n) ≤ e := by
    have ho := hM.le.trans (Nat.cast_le.mpr hm)
    rw [div_le_iff₀ he] at ho
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith only [ho]
  have hw := (mul_le_mul_of_nonneg_left (densityVariance hk hn hq hu hb)
    (show 0 ≤ 4/e by positivity)).trans he'
  have hg : m2 q (conditional q f i) ≤ profile k (avg q f) + 3*e :=
    by linarith only [hx,hw]
  unfold e at hg
  linarith only [hg,hfalse]

def projectionVariance (q : α → ℝ) (f : (Fin k → α) → ℝ) (i : Fin k) : ℝ :=
  ∑ a, q a * (conditional q f i a - avg q f)^2

theorem centeredIdentity (hu : ∑ a, q a = 1) (i : Fin k) :
    projectionVariance q f i = m2 q (conditional q f i) - (avg q f)^2 := by
  let p := avg q f
  let g := conditional q f i
  have hh (a) : q a * (g a - p)^2 =
       q a * g a ^ 2 - 2*p*(q a*g a) + p^2*q a := by ring
  change (∑ a, q a * (g a-p)^2) = _
  simp_rw [hh]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hu]
  unfold g p m2
  rw [conditionalMean]
  ring

/-- All positive ranks, all finite laws (zero-probability symbols are
    permitted), arbitrary ties and any choice of distinguished coordinate. -/
theorem symmetricProjection (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    projectionVariance q f i ≤ bound k (avg q f) := by
  rw [centeredIdentity hu, ← profileVariance hk (bitRange hq hu hb)]
  exact sub_le_sub (transfer (degreeControl hex hk) hk hq hu hb hf i) le_rfl

theorem conditionalVarianceSharp (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    let b := max (avg q f) (1 - avg q f)
    projectionVariance q f i ≤ b^2 * (b^((-1:ℝ)/k)-1) := by
  have h := symmetricProjection hex hk hq hu hb hf i
  rw [boundRpow] at h
  exact h

theorem conditionalVarianceUniform (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    (k:ℝ) * projectionVariance q f i ≤ (1-1/(2*(k:ℝ)))^(2*k-1)/2 :=
  (mul_le_mul_of_nonneg_left (symmetricProjection hex hk hq hu hb hf i)
    (Nat.cast_nonneg k)).trans (scaledBoundLe hk (avg q f))

end ProductEvents
