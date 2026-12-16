import Overlap.TailVerified

/- The asymptotic rounding argument needs the defect multiplied by rank.
   The final main theorem states a different consequence. We use the
   stronger component lemmas of the same proof at their original scales. -/
noncomputable section
namespace ProductEvents
open Finset Overlap Overlap.Scalar

variable {k : ℕ} {S : Finset ℕ} {w Y : ℕ → ℝ} {q : ℝ}

def labelError (S : Finset ℕ) (w Y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, w i * min ((Y i)^2) ((Y i-1)^2)

theorem errorFormula (S : Finset ℕ) (w Y : ℕ → ℝ) :
    labelError S w Y = Near.mean S w (fun i => (Near.dev Y i)^2) := by
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Near.dev,Near.bit,Near.tag]
  split
  · next h =>
      rw [min_eq_right (by linarith only [h] : (Y i-1)^2 ≤ (Y i)^2)]
      simp
  · next h =>
      rw [min_eq_left (by linarith only [h] : (Y i)^2 ≤ (Y i-1)^2)]
      simp

theorem upperThird (hk : 5 ≤ k) (hq : 0 < q) (hl : q ≤ 1/3)
    (he : (1-q)^k=1/2) (hd : Input S w Y q)
    (hu : 19*q ≤ 20 * (∑ i ∈ S, w i * Y i^3)) :
    cost S w Y k (1/2) + k * labelError S w Y / 4000 ≤ k*q :=
  Edge.third_slope hk hq hl he hd (errorFormula S w Y).symm hu

theorem lowerThird (hk : 2 ≤ k) (ht : Damping.Test k) (hq : 0 < q) (hl : q ≤ 1/3)
    (he : (1-q)^k=1/2) (hd : Input S w Y q)
    (hu : 20 * (∑ i ∈ S, w i * Y i^3) ≤ 19*q) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ cost S w Y k a ≤ k*q-1/100000 := by
  have third := (mul_div_cancel₀ (∑ i ∈ S, w i * Y i^3) hq.ne').symm
  have fourth := (mul_div_cancel₀ (∑ i ∈ S, w i * Y i^4) hq.ne').symm
  obtain ⟨a,b,c,B,D,U,s,t,ha,ha',hb,hU,hg⟩ :=
    ht q _ _ hq hl he (Damping.range hd hq hl third fourth hu)
  refine ⟨a,ha,ha',Projected.cost_of_gap hd hq hk (by decide : 0 < 10) hb rfl rfl ?_ hg⟩
  intro i hi
  obtain ⟨v,u,hvu,hle⟩ := Damping.damped hk hq (hU i hi)
  exact (Damping.upper hk hd third fourth hvu).trans hle

theorem alternative (hk : 5 ≤ k) (ht : Damping.Test k)
    (hq : 0 < q) (hl : q ≤ 1/3) (he : (1-q)^k=1/2) (hd : Input S w Y q) :
    (cost S w Y k (1/2) + k * labelError S w Y / 4000 ≤ k*q) ∨
    (∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ cost S w Y k a ≤ k*q-1/100000) := by
  rcases le_total (19*q) (20 * (∑ i ∈ S, w i * Y i^3)) with h|h
  · exact Or.inl (upperThird hk hq hl he hd h)
  · exact Or.inr (lowerThird (by omega) ht hq hl he hd h)

theorem tailRounding (hk : 32 ≤ k) (hq : 0 < q) (hl : q ≤ 1/3)
    (he : (1-q)^k=1/2) (hd : Input S w Y q) {δ : ℝ} (hδ : δ < 1/100000)
    (ha : ∀ a ∈ Set.Icc (0:ℝ) 1, (k:ℝ)*q-δ ≤ cost S w Y k a) :
    k * labelError S w Y ≤ 4000*δ := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hx : (1:ℝ)/k ∈ Set.Icc (0:ℝ) (1/32) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hk'⟩
  have hg := Reciprocal.tail_grid NatRow.tail_verified.sound (by omega : 2 ≤ k)
    le_rfl (by norm_num) hx
  have ht := Quadrilateral.grid_test (by omega) hg
  rcases alternative (by omega) ht hq hl he hd with hc|⟨a,l,u,hh⟩
  · linarith only [hc,ha (1/2) (by constructor <;> norm_num)]
  · linarith only [hh,hδ,ha a ⟨l,u⟩]

end ProductEvents
