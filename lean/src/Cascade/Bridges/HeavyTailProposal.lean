import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Cascade.Transforms.Normalization

/-!
# Heavy-Tail Student-$t$ Proposal Identification, Frozen IMH Kernel, & ESS / Annealing Properties

Formalizes the mathematical foundations for Cascade's heavy-tail Student-$t$ identification,
frozen Student-$t$ Independence Metropolis–Hastings (IMH) kernel, and ESS / geometric annealing
properties:

1. **Laplace Hessian-to-scale exactness** (`studentT_laplace_scale`):
   With $L_\Sigma = \sqrt{(\nu + d) / \nu}\, L_{\text{Laplace}}$, the multivariate Student-$t_\nu$
   density factorizes exactly into mode density times `peakKernel (ν + d) (sqn ε / s^2)`.
2. **Peak-kernel monotonicity** (`one_add_div_rpow_mono`, `peakKernel_antitone`):
   $(1 + a / p)^{-p / 2}$ is antitone in $p > 0$, so fewer degrees of freedom dominate heavier
   degrees of freedom pointwise.
3. **Dimensional scaling of radial drop probes** (`fixedRadii_rejects`, `scaledRadii_detects`,
   `hyperbolic_not_detected`):
   - Fixed radii $r \in \{4, 8\}$ fail the $1.95$ drop-ratio test whenever $p = \nu + d \ge 8$.
   - Dimension-scaled radii $r \in \{4\sqrt{d}, 8\sqrt{d}\}$ detect every $\nu \le 5.4\, d$ in
     every dimension $d > 0$.
   - Exponential/hyperbolic radial tails never pass the $1.95$ rule.
4. **Two-radius radial score recovery** (`radialScore_recovers`):
   Two directional radial score evaluations recover both $p = \nu + d$ and the unknown whitening
   scale $c$ exactly.
5. **Tilted ESS monotonicity** (`tiltedEss_antitone`):
   Relative Kish ESS of power-tilted weights $w_i^\alpha$ is antitone in $\alpha \ge 0$, justifying
   bisection for adaptive tempering.
6. **Stationary IMH acceptance vs. ESS** (`imh_acceptance_ge_ess`):
   Exact second-moment lower bound $8 (\sum w_i)^3 \le 9 (\sum w_i^2) \sum_{i,j} \min(w_i, w_j)$,
   i.e. stationary IMH acceptance $\ge \frac{8}{9} \mathrm{ESS} / n$.
7. **Lifted IMH detailed balance and pointwise minorization** (`lifted_imh_flux`, `imh_minorize`,
   `matched_imh_accept`):
   Exact symmetry of the IMH flux $\pi(x) q(y) \alpha(x, y)$, Mengersen–Tweedie pointwise
   minorization $q(y) \alpha(x, y) \ge M^{-1} \pi(y)$ under $\pi \le M q$, and unit acceptance
   when $\pi \propto q$.
8. **Blindness of empirical ESS to missed modes** (`ess_blind_counterexample`):
   Explicit two-state counterexample where empirical relative ESS on $q$-draws equals $1$ while
   missing a mode of mass $1 - \varepsilon$.
9. **Fixed geometric annealing schedule** (`geometric_schedule_terminal`,
   `geometric_schedule_initial`, `geometric_schedule_mono`):
   The geometric schedule $\beta_k = \beta_0^{(K - k) / K}$ starts at $\beta_0$, increases
   monotonically, and reaches $\beta_K = 1$ at the terminal stage.
-/

noncomputable section

open Real Finset intervalIntegral MeasureTheory
open scoped BigOperators

namespace Cascade.Bridges.HeavyTailProposal

open Cascade

/-! ## 1. Laplace Hessian-to-scale exactness & peak-kernel monotonicity -/

/-- Log-density drop of a Student peak in mode-precision coordinates, `p = ν + d`. -/
def studentDrop (p a : ℝ) : ℝ := p / 2 * log (1 + a / p)

/-- Normalized Student-$t$ peak kernel `(1 + a / p) ^ (-p / 2)` with `p = ν + d`. -/
def peakKernel (p a : ℝ) : ℝ := (1 + a / p) ^ (-p / 2)

/-- Laplace Hessian-to-scale exactness: scaling the Laplace factor by `√((ν + d) / ν)` puts the
Student-$t_\nu$ density into exact peak-kernel form `studentT ... 0 * peakKernel (ν + d) (sqn ε / s^2)`. -/
theorem studentT_laplace_scale (d : ℕ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (ε : Vec d) :
    studentT d ν (s * sqrt ((ν + d) / ν)) ε =
      studentT d ν (s * sqrt ((ν + d) / ν)) 0 * peakKernel (ν + d) (sqn ε / s ^ 2) := by
  have hp : 0 < ν + (d : ℝ) := by positivity
  have hq : (sqrt ((ν + d) / ν)) ^ 2 = (ν + d) / ν := sq_sqrt (by positivity)
  have e : sqn ε / (ν * (s * sqrt ((ν + d) / ν)) ^ 2) = sqn ε / s ^ 2 / (ν + d) := by
    rw [mul_pow, hq]; field_simp
  have z : sqn (0 : Vec d) = 0 := by simp [sqn]
  unfold studentT peakKernel
  rw [e, z]
  simp

/-- Monotonicity of `(1 + a / p) ^ p` in `p > 0` for `a ≥ 0`. -/
theorem one_add_div_rpow_mono {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hpq : p ≤ q) :
    (1 + a / p) ^ p ≤ (1 + a / q) ^ q := by
  have hq : 0 < q := hp.trans_le hpq
  have h := one_add_mul_self_le_rpow_one_add (s := a / q) (p := q / p)
    (by have := div_nonneg ha hq.le; linarith) ((one_le_div hp).mpr hpq)
  have e : q / p * (a / q) = a / p := by field_simp
  rw [e] at h
  calc (1 + a / p) ^ p ≤ ((1 + a / q) ^ (q / p)) ^ p :=
        rpow_le_rpow (by positivity) h hp.le
    _ = (1 + a / q) ^ q := by
        rw [← rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne']

/-- Domination of peak-matched Student kernels: fewer degrees of freedom lie above. -/
theorem peakKernel_antitone {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hpq : p ≤ q) :
    peakKernel q a ≤ peakKernel p a := by
  have hq : 0 < q := hp.trans_le hpq
  have h := one_add_div_rpow_mono ha hp hpq
  have key : ∀ r : ℝ, 0 < r → peakKernel r a = (((1 + a / r) ^ r)⁻¹) ^ (1 / 2 : ℝ) := by
    intro r hr
    have h1 : 0 ≤ 1 + a / r := by positivity
    rw [peakKernel, inv_rpow (by positivity), ← rpow_mul h1, ← rpow_neg h1]
    congr 1; ring
  rw [key p hp, key q hq]
  have : 0 < (1 + a / p) ^ p := by positivity
  exact rpow_le_rpow (by positivity) (inv_anti₀ this h) (by norm_num)

/-- Pointwise Student-$t$ minorization under matched Laplace scale: for `0 < ν' ≤ ν`, a
heavier-tailed Student-$t_{\nu'}$ proposal with matched Laplace scale dominates a lighter-tailed
Student-$t_\nu$ target everywhere with explicit mode-density ratio constant. -/
theorem student_minorization (d : ℕ) {ν ν' s : ℝ} (hν' : 0 < ν') (hν : ν' ≤ ν) (hs : 0 < s)
    (ε : Vec d) :
    studentT d ν (s * sqrt ((ν + d) / ν)) ε ≤
      (studentT d ν (s * sqrt ((ν + d) / ν)) 0 /
        studentT d ν' (s * sqrt ((ν' + d) / ν')) 0) *
        studentT d ν' (s * sqrt ((ν' + d) / ν')) ε := by
  have hν0 : 0 < ν := hν'.trans_le hν
  have hsq : 0 ≤ sqn ε / s ^ 2 := div_nonneg (Cascade.Normalization.sqn_nonneg ε) (sq_nonneg s)
  have h0_pos : 0 < studentT d ν' (s * sqrt ((ν' + d) / ν')) 0 := by
    have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < (ν' + d) / 2)
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν' / 2)
    have hs' : 0 < s * sqrt ((ν' + d) / ν') := by positivity
    have hz : sqn (0 : Vec d) = 0 := by simp [sqn]
    unfold studentT
    rw [hz]
    positivity
  have h0_nonneg : 0 ≤ studentT d ν (s * sqrt ((ν + d) / ν)) 0 :=
    Cascade.Normalization.studentT_nonneg d hν0 (by positivity) 0
  rw [studentT_laplace_scale d hν0 hs ε, studentT_laplace_scale d hν' hs ε]
  have hrhs :
      (studentT d ν (s * sqrt ((ν + d) / ν)) 0 /
        studentT d ν' (s * sqrt ((ν' + d) / ν')) 0) *
      (studentT d ν' (s * sqrt ((ν' + d) / ν')) 0 * peakKernel (ν' + d) (sqn ε / s ^ 2)) =
      studentT d ν (s * sqrt ((ν + d) / ν)) 0 * peakKernel (ν' + d) (sqn ε / s ^ 2) := by
    have hne := h0_pos.ne'
    field_simp
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left
    (peakKernel_antitone hsq (by positivity) (by linarith)) h0_nonneg

/-! ## 2. Radial drop probes & two-radius score recovery -/

/-- With fixed radii 4 and 8 the drop ratio is at least 1.95 once `ν + d ≥ 8`. -/
theorem fixedRadii_rejects {p : ℝ} (hp : 8 ≤ p) :
    39 / 20 * studentDrop p 16 ≤ studentDrop p 64 := by
  have hp0 : 0 < p := by linarith
  set s := 16 / p with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2 := by rw [hs, div_le_iff₀ hp0]; linarith
  have e : 64 / p = 4 * s := by rw [hs]; ring
  have hc := convexOn_rpow (p := (39 / 20 : ℝ)) (by norm_num)
  have hconv := hc.2 (show (1 : ℝ) ∈ Set.Ici 0 by simp) (show (3 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    (show 0 ≤ 1 - s / 2 by linarith) (show 0 ≤ s / 2 by linarith) (by ring)
  have h3 : (3 : ℝ) ^ (39 / 20 : ℝ) ≤ 9 := by
    calc (3 : ℝ) ^ (39 / 20 : ℝ) ≤ 3 ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 9 := by norm_num
  have hb : (1 + s) ^ (39 / 20 : ℝ) ≤ 1 + 4 * s := by
    simp only [smul_eq_mul, one_rpow, mul_one] at hconv
    have e2 : 1 - s / 2 + s / 2 * 3 = 1 + s := by ring
    rw [e2] at hconv
    nlinarith
  have hl := log_le_log (by positivity) hb
  rw [log_rpow (by positivity)] at hl
  unfold studentDrop
  rw [e, ← hs]
  nlinarith

/-- With radii `4 √d` and `8 √d` every `ν ≤ 27 d / 5` is detected, in every dimension. -/
theorem scaledRadii_detects {d ν : ℝ} (hd : 0 < d) (hν : 0 < ν) (h : ν ≤ 27 / 5 * d) :
    studentDrop (ν + d) (64 * d) ≤ 39 / 20 * studentDrop (ν + d) (16 * d) := by
  have hp0 : 0 < ν + d := by positivity
  set s := 16 * d / (ν + d) with hs
  have hs2 : 5 / 2 ≤ s := by rw [hs, le_div_iff₀ hp0]; linarith
  have e : 64 * d / (ν + d) = 4 * s := by rw [hs]; ring
  have hsp : 0 < s := by linarith
  have hc := convexOn_rpow (p := (39 / 20 : ℝ)) (by norm_num)
  have hconv := hc.2 (show (1 : ℝ) ∈ Set.Ici 0 by simp)
    (show 1 + s ∈ Set.Ici (0 : ℝ) by simp; linarith)
    (show 0 ≤ 1 - 5 / (2 * s) by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
    (show 0 ≤ 5 / (2 * s) by positivity) (by ring)
  have h7 : (11 : ℝ) ≤ (7 / 2 : ℝ) ^ (39 / 20 : ℝ) := by
    have h20 : (11 : ℝ) ^ (20 : ℕ) ≤ ((7 / 2 : ℝ) ^ (39 / 20 : ℝ)) ^ (20 : ℕ) := by
      rw [← rpow_natCast ((7 / 2 : ℝ) ^ (39 / 20 : ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h20
  have hb : 1 + 4 * s ≤ (1 + s) ^ (39 / 20 : ℝ) := by
    simp only [smul_eq_mul, one_rpow, mul_one] at hconv
    have e2 : 1 - 5 / (2 * s) + 5 / (2 * s) * (1 + s) = 7 / 2 := by field_simp; ring
    rw [e2] at hconv
    set y := (1 + s) ^ (39 / 20 : ℝ)
    have h10 : 10 ≤ 5 / (2 * s) * (y - 1) := by linarith
    have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ 2 * s / 5)
    have e3 : 2 * s / 5 * (5 / (2 * s) * (y - 1)) = y - 1 := by field_simp
    rw [e3] at this
    linarith
  have hl := log_le_log (by positivity) hb
  rw [log_rpow (by positivity)] at hl
  unfold studentDrop
  rw [e, ← hs]
  nlinarith

/-- No radial profile with exponential (hyperbolic) tails passes the 1.95 rule. -/
theorem hyperbolic_not_detected {t : ℝ} (ht : 0 ≤ t) :
    2 * (sqrt (1 + t) - 1) ≤ sqrt (1 + 4 * t) - 1 := by
  have h1 : 1 ≤ sqrt (1 + t) := by rw [one_le_sqrt]; linarith
  have h2 := sq_sqrt (by linarith : 0 ≤ 1 + t)
  have : 2 * sqrt (1 + t) - 1 ≤ sqrt (1 + 4 * t) := by
    apply le_sqrt_of_sq_le; nlinarith
  linarith

/-- Radial score `-r ∂ᵣ log π` of a Student peak with any scale `c`. -/
def radialScore (p c a : ℝ) : ℝ := p * a / (c + a)

/-- Two gradients recover `p = ν + d` and the scale `c`, whatever the whitening scale is. -/
theorem radialScore_recovers {p c a b : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    (b - a) / (b / radialScore p c b - a / radialScore p c a) = p ∧
      p * (a / radialScore p c a) - a = c := by
  have hb : 0 < b := ha.trans hab
  have e : ∀ x, 0 < x → x / radialScore p c x = (c + x) / p := by
    intro x hx
    have : c + x ≠ 0 := by positivity
    unfold radialScore; field_simp
  have hba : b - a ≠ 0 := by linarith
  rw [e a ha, e b hb]
  constructor
  · rw [← sub_div]
    have : c + b - (c + a) = b - a := by ring
    rw [this]; field_simp
  · field_simp; ring

/-- Strict doubling bounds for the Student-$t$ radial score: for any `p > 0`, `c > 0`, `a > 0`,
doubling the radius (`a ↦ 4 a`) strictly increases `radialScore` while keeping the ratio strictly
below `4`, justifying the lower-bound guard `s2 ≥ s1` against mixture mode interference. -/
theorem radialScore_doubling_bounds {p c a : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) :
    radialScore p c a < radialScore p c (4 * a) ∧
      radialScore p c (4 * a) < 4 * radialScore p c a := by
  unfold radialScore
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hp ha) hc]
  · rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hp (mul_pos ha ha)]

/-! ## 3. Tilted ESS monotonicity -/

/-- Relative ESS of tilted weights falls as the exponent grows: the bisection is sound. -/
theorem tiltedEss_antitone {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {α β : ℝ}
    (hα : 0 ≤ α) (h : α < β) :
    (∑ i, w i ^ β) ^ 2 * ∑ i, w i ^ (2 * α) ≤ (∑ i, w i ^ α) ^ 2 * ∑ i, w i ^ (2 * β) := by
  have holder : ∀ θ : ℝ, 0 < θ → θ < 1 → ∑ i, w i ^ (θ * α + (1 - θ) * (2 * β)) ≤
      (∑ i, w i ^ α) ^ θ * (∑ i, w i ^ (2 * β)) ^ (1 - θ) := by
    intro θ h0 h1
    have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [lt_div_iff₀ h0]; linarith, by simp⟩
    have := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
      (f := fun i => (w i ^ α) ^ θ) (g := fun i => (w i ^ (2 * β)) ^ (1 - θ))
      (fun i _ => by have := hw i; positivity) (fun i _ => by have := hw i; positivity)
    simp only [one_div_one_div] at this
    have h1' : 1 - θ ≠ 0 := by linarith
    convert this using 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rpow_mul (hw i).le, ← rpow_mul (hw i).le, ← rpow_add (hw i)]
      congr 1; ring
    · congr 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← rpow_mul (by have := hw i; positivity), mul_one_div_cancel h0.ne', rpow_one]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← rpow_mul (by have := hw i; positivity), mul_one_div_cancel h1', rpow_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < 2 * β - α := by linarith
  have hβ : 0 < β := by linarith
  have hne : 2 * β - α ≠ 0 := hD.ne'
  have t1 := div_mul_cancel₀ β hne
  have t2 := div_mul_cancel₀ (2 * β - 2 * α) hne
  set A := ∑ i, w i ^ α
  set B := ∑ i, w i ^ (2 * β)
  have hA : 0 < A := Finset.sum_pos (fun i _ => by have := hw i; positivity) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun i _ => by have := hw i; positivity) Finset.univ_nonempty
  have h2 : ∑ i, w i ^ (2 * α) ≤ A ^ ((2 * β - 2 * α) / (2 * β - α)) *
      B ^ (1 - (2 * β - 2 * α) / (2 * β - α)) := by
    rcases hα.eq_or_lt with h0 | hpos
    · subst h0; simp [A, hβ.ne']
    convert holder ((2 * β - 2 * α) / (2 * β - α)) (div_pos (by linarith) hD)
      (by rw [div_lt_one hD]; linarith) using 3
    linear_combination t2
  have h1 : ∑ i, w i ^ β ≤ A ^ (β / (2 * β - α)) * B ^ (1 - β / (2 * β - α)) := by
    convert holder (β / (2 * β - α)) (div_pos hβ hD)
      (by rw [div_lt_one hD]; linarith) using 3
    linear_combination t1
  calc (∑ i, w i ^ β) ^ 2 * ∑ i, w i ^ (2 * α)
      ≤ (A ^ (β / (2 * β - α)) * B ^ (1 - β / (2 * β - α))) ^ 2 *
        (A ^ ((2 * β - 2 * α) / (2 * β - α)) * B ^ (1 - (2 * β - 2 * α) / (2 * β - α))) := by
        have s1 : 0 ≤ ∑ i, w i ^ β :=
          Finset.sum_nonneg fun i _ => by have := hw i; positivity
        have s2 : 0 ≤ ∑ i, w i ^ (2 * α) :=
          Finset.sum_nonneg fun i _ => by have := hw i; positivity
        gcongr
    _ = A ^ 2 * B := by
        rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hA.le, ← rpow_mul hB.le]
        have r : ∀ a b c e : ℝ, A ^ a * B ^ b * (A ^ c * B ^ e) = A ^ (a + c) * B ^ (b + e) := by
          intro a b c e; rw [rpow_add hA, rpow_add hB]; ring
        rw [r]
        have x1 : β / (2 * β - α) * ((2 : ℕ) : ℝ) + (2 * β - 2 * α) / (2 * β - α) = ((2 : ℕ) : ℝ) := by
          push_cast; apply mul_right_cancel₀ hne; linear_combination 2 * t1 + t2
        have x2 : (1 - β / (2 * β - α)) * ((2 : ℕ) : ℝ) + (1 - (2 * β - 2 * α) / (2 * β - α)) = 1 := by
          push_cast at x1 ⊢; linear_combination -x1
        rw [x1, x2, rpow_natCast, rpow_one]

/-! ## 4. Stationary IMH acceptance lower bound from ESS -/

private def indLe (a : ℝ) : ℝ → ℝ := Set.indicator {x | x ≤ a} fun _ => 1
private def hinge (T : ℝ) (t : ℝ) : ℝ := max (T - t) 0

private lemma indLe_int (a u v : ℝ) : IntervalIntegrable (indLe a) volume u v := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1 : ℝ)) (by simp [Set.uIoc])).indicator measurableSet_Iic

private lemma mul_indLe (a : ℝ) (h : ℝ → ℝ) :
    (fun t => indLe a t * h t) = Set.indicator {x | x ≤ a} h := by
  ext t; by_cases ht : t ≤ a <;> simp [indLe, Set.indicator, ht]

private lemma integral_indLe_mul_indLe {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R) :
    ∫ t in (0 : ℝ)..R, indLe a t * indLe b t = min a b := by
  have : (fun t => indLe a t * indLe b t) = Set.indicator {x | x ≤ min a b} fun _ => (1 : ℝ) := by
    ext t; by_cases h1 : t ≤ a <;> by_cases h2 : t ≤ b <;> simp [indLe, Set.indicator, h1, h2]
  rw [this, integral_indicator ⟨le_min ha hb, (min_le_left _ _).trans haR⟩]; simp

private lemma integral_indLe_mul_hinge {a T R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    T * a - a ^ 2 / 2 ≤ ∫ t in (0 : ℝ)..R, indLe a t * hinge T t := by
  rw [mul_indLe, integral_indicator ⟨ha, haR⟩]
  have e : ∫ t in (0 : ℝ)..a, (T - t) = T * a - a ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by simp)]; simp; ring
  rw [← e]
  refine integral_mono_on ha (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold hinge; fun_prop) fun t _ => le_max_left _ _

private lemma integral_hinge_sq {T R : ℝ} (hT : 0 ≤ T) (hTR : T ≤ R) :
    ∫ t in (0 : ℝ)..R, hinge T t * hinge T t = T ^ 3 / 3 := by
  have : (fun t => hinge T t * hinge T t) = Set.indicator {x | x ≤ T} fun t => (T - t) ^ 2 := by
    ext t; by_cases h : t ≤ T
    · simp [hinge, Set.indicator, h]; ring
    · simp [hinge, Set.indicator, h, max_eq_right (by linarith : T - t ≤ 0)]
  rw [this, integral_indicator ⟨hT, hTR⟩, integral_comp_sub_left (fun x => x ^ 2) T]
  simp; ring

/-- Exact stationary acceptance numerator `∑ᵢⱼ min(wᵢ,wⱼ)` from the first two weight moments:
stationary IMH acceptance is at least `(8 / 9) * (ESS / n)`. -/
theorem imh_acceptance_ge_ess {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    8 * (∑ i, w i) ^ 3 ≤ 9 * (∑ i, w i ^ 2) * ∑ i, ∑ j, min (w i) (w j) := by
  have hS0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  rcases hS0.eq_or_lt with h0 | hS
  · rw [← h0]; have : 0 ≤ ∑ i, ∑ j, min (w i) (w j) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => le_min (hw i) (hw j)
    have : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    simp; positivity
  set S := ∑ i, w i
  set Q := ∑ i, w i ^ 2
  set M := ∑ i, ∑ j, min (w i) (w j)
  have hQ : 0 < Q := by
    obtain ⟨i, hi, hpos⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin n => (0 : ℝ)) (g := w)
      (by simpa using hS)
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, hi, by positivity⟩
  have key : ∀ T c : ℝ, 0 ≤ T → 0 ≤ c → 2 * c * (T * S - Q / 2) - c ^ 2 * T ^ 3 / 3 ≤ M := by
    intro T c hT hc
    set R := T + S
    have hR : ∀ i, w i ≤ R := fun i =>
      (single_le_sum (fun j _ => hw j) (mem_univ i)).trans (by simp only [R]; linarith)
    have gc : Continuous (hinge T) := by unfold hinge; fun_prop
    have ff : ∀ i j, IntervalIntegrable (fun t => indLe (w i) t * indLe (w j) t) volume 0 R := by
      intro i j
      have : (fun t => indLe (w i) t * indLe (w j) t) = indLe (min (w i) (w j)) := by
        ext t; by_cases h1 : t ≤ w i <;> by_cases h2 : t ≤ w j <;> simp [indLe, Set.indicator, h1, h2]
      rw [this]; exact indLe_int _ _ _
    have fg : ∀ i, IntervalIntegrable (fun t => indLe (w i) t * hinge T t) volume 0 R := fun i =>
      (indLe_int _ _ _).mul_continuousOn gc.continuousOn
    have gg : IntervalIntegrable (fun t => hinge T t * hinge T t) volume 0 R :=
      (gc.mul gc).intervalIntegrable _ _
    have nn : 0 ≤ ∫ t in (0 : ℝ)..R, (∑ i, indLe (w i) t - c * hinge T t) ^ 2 :=
      integral_nonneg (by simp only [R]; linarith) fun t _ => sq_nonneg _
    have ex : (fun t => (∑ i, indLe (w i) t - c * hinge T t) ^ 2) = fun t =>
        (∑ i, ∑ j, indLe (w i) t * indLe (w j) t) - 2 * c * (∑ i, indLe (w i) t * hinge T t)
          + c ^ 2 * (hinge T t * hinge T t) := by
      ext t; rw [← sum_mul, ← sum_mul_sum]; ring
    have i1 : IntervalIntegrable (fun t => ∑ i, ∑ j, indLe (w i) t * indLe (w j) t) volume 0 R := by
      have := IntervalIntegrable.sum univ (fun i _ => IntervalIntegrable.sum univ (fun j _ => ff i j))
      simpa [Finset.sum_fn] using this
    have i2 : IntervalIntegrable (fun t => ∑ i, indLe (w i) t * hinge T t) volume 0 R := by
      have := IntervalIntegrable.sum univ (fun i _ => fg i)
      simpa [Finset.sum_fn] using this
    rw [ex, intervalIntegral.integral_add (i1.sub (i2.const_mul _)) (gg.const_mul _),
      intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_hinge_sq hT (by simp only [R]; linarith),
      intervalIntegral.integral_finsetSum (fun i _ => fg i),
      intervalIntegral.integral_finsetSum (fun i _ => by
        have := IntervalIntegrable.sum univ (fun j _ => ff i j)
        simpa [Finset.sum_fn] using this)] at nn
    have m1 : ∑ i, ∫ t in (0 : ℝ)..R, ∑ j, indLe (w i) t * indLe (w j) t = M := by
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => ff i j)]
      exact sum_congr rfl fun j _ => integral_indLe_mul_indLe (hw i) (hw j) (hR i)
    have m2 : T * S - Q / 2 ≤ ∑ i, ∫ t in (0 : ℝ)..R, indLe (w i) t * hinge T t := by
      have : T * S - Q / 2 = ∑ i, (T * w i - w i ^ 2 / 2) := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_div]
      rw [this]; exact sum_le_sum fun i _ => integral_indLe_mul_hinge (hw i) (hR i)
    rw [m1] at nn
    have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ 2 * c)
    linarith
  have k := key (3 * Q / (2 * S)) (3 * Q / (3 * Q / (2 * S)) ^ 3) (by positivity) (by positivity)
  have e : 2 * (3 * Q / (3 * Q / (2 * S)) ^ 3) * (3 * Q / (2 * S) * S - Q / 2)
      - (3 * Q / (3 * Q / (2 * S)) ^ 3) ^ 2 * (3 * Q / (2 * S)) ^ 3 / 3 = 8 * S ^ 3 / (9 * Q) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at k
  linarith

/-! ## 5. Lifted IMH detailed balance & pointwise minorization -/

/-- Independence Metropolis–Hastings acceptance probability for target `p` and proposal `q`. -/
def imhAccept {α : Type*} (p q : α → ℝ) (x y : α) : ℝ :=
  min 1 ((p y * q x) / (p x * q y))

/-- Detailed balance of the lifted/frozen IMH kernel: the off-diagonal transition flux
`p(x) q(y) α(x, y)` is symmetric in `(x, y)`. -/
theorem lifted_imh_flux {α : Type*} {p q : α → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (x y : α) :
    p x * q y * imhAccept p q x y = p y * q x * imhAccept p q y x := by
  have hxy : 0 < p x * q y := mul_pos (hp x) (hq y)
  have hyx : 0 < p y * q x := mul_pos (hp y) (hq x)
  unfold imhAccept
  rw [mul_min_of_nonneg _ _ hxy.le, mul_min_of_nonneg _ _ hyx.le,
    mul_one, mul_one, mul_div_cancel₀ _ hxy.ne', mul_div_cancel₀ _ hyx.ne', min_comm]

/-- Pointwise Mengersen–Tweedie minorization of the IMH kernel: if `p ≤ M · q` everywhere, then
the IMH transition density `q(y) α(x, y)` dominates `(1 / M) p(y)` uniformly in `(x, y)`. -/
theorem imh_minorize {α : Type*} {p q : α → ℝ} {M : ℝ}
    (hM : 0 < M) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hdom : ∀ x, p x ≤ M * q x) (x y : α) :
    (1 / M) * p y ≤ q y * imhAccept p q x y := by
  unfold imhAccept
  rw [mul_min_of_nonneg _ _ (hq y).le, mul_one]
  refine le_min ?_ ?_
  · rw [one_div, inv_mul_le_iff₀ hM]
    exact hdom y
  · have hqx : 0 < q x := hq x
    have hqy : 0 < q y := hq y
    have hpx : 0 < p x := hp x
    have hpy : 0 < p y := hp y
    have hsimp : q y * (p y * q x / (p x * q y)) = p y * (q x / p x) := by
      field_simp
    rw [hsimp, one_div, mul_comm M⁻¹ (p y)]
    refine mul_le_mul_of_nonneg_left ?_ hpy.le
    rw [le_div_iff₀ hpx, inv_mul_le_iff₀ hM]
    exact hdom x

/-- When the proposal matches the target up to any positive constant `c > 0`, the IMH acceptance
probability is identically `1`. -/
theorem matched_imh_accept {α : Type*} {p q : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : ∀ x, 0 < q x) (hmatch : ∀ x, p x = c * q x) (x y : α) :
    imhAccept p q x y = 1 := by
  unfold imhAccept
  rw [hmatch x, hmatch y]
  have hx := (hq x).ne'
  have hy := (hq y).ne'
  have hc' := hc.ne'
  have hratio : c * q y * q x / (c * q x * q y) = 1 := by field_simp
  rw [hratio, min_self]

/-- Finite-mixture minorization: if each target component `p j` is minorized by `M_comp j * q j`
and the mixture weights satisfy `w j * M_comp j ≤ M * wHat j` for all `j ∈ s`, then the target
mixture is pointwise bounded by `M` times the proposal mixture. -/
theorem mixture_minorization {ι : Type*} {s : Finset ι} {α : Type*}
    {w wHat M_comp : ι → ℝ} {p q : ι → α → ℝ} {M : ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hq : ∀ j ∈ s, ∀ x, 0 ≤ q j x)
    (hcomp : ∀ j ∈ s, ∀ x, p j x ≤ M_comp j * q j x)
    (hM : ∀ j ∈ s, w j * M_comp j ≤ M * wHat j) (x : α) :
    ∑ j ∈ s, w j * p j x ≤ M * ∑ j ∈ s, wHat j * q j x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  calc w j * p j x ≤ w j * (M_comp j * q j x) :=
        mul_le_mul_of_nonneg_left (hcomp j hj x) (hw j hj)
    _ = (w j * M_comp j) * q j x := by ring
    _ ≤ (M * wHat j) * q j x :=
        mul_le_mul_of_nonneg_right (hM j hj) (hq j hj x)
    _ = M * (wHat j * q j x) := by ring

/-! ## 6. Blindness of empirical ESS to missed modes -/

/-- Relative Kish effective sample size `ESS / n = (∑ wᵢ)² / (n ∑ wᵢ²)`. -/
def relEss {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  (∑ i, w i) ^ 2 / ((n : ℝ) * ∑ i, w i ^ 2)

/-- Explicit two-state counterexample showing empirical relative ESS on `q`-draws can equal `1`
while the proposal `q` completely misses a mode of mass `1 - ε` (for any `ε ∈ (0, 1)`). -/
theorem ess_blind_counterexample {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (p q : Fin 2 → ℝ) (x : Fin n → Fin 2),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, 0 ≤ q s) ∧ (∑ s, q s = 1) ∧
      q 1 = 0 ∧ p 1 = 1 - ε ∧
      (∀ i, x i = 0) ∧
      relEss (fun i => p (x i) / q (x i)) = 1 := by
  refine ⟨![ε, 1 - ε], ![1, 0], fun _ => 0, ?_, ?_, ?_, ?_, rfl, rfl, fun _ => rfl, ?_⟩
  · intro s; fin_cases s <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · intro s; fin_cases s <;> simp
  · simp [Fin.sum_univ_two]
  · unfold relEss
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hε' : ε ≠ 0 := hε0.ne'
    simp only [Matrix.cons_val_zero, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp

/-! ## 7. Fixed geometric annealing schedule -/

/-- Fixed geometric tempering schedule from `β₀ > 0` to `1` over `K` stages:
`β_k = β₀ ^ ((K - k) / K)`. -/
def geometricBeta (β₀ : ℝ) (K k : ℕ) : ℝ :=
  β₀ ^ (((K : ℝ) - (k : ℝ)) / (K : ℝ))

/-- The fixed geometric `β` schedule reaches `β = 1` at the terminal stage `k = K`. -/
theorem geometric_schedule_terminal (β₀ : ℝ) (K : ℕ) :
    geometricBeta β₀ K K = 1 := by
  unfold geometricBeta
  simp

/-- The fixed geometric `β` schedule starts at `β₀` for `k = 0` when `K > 0`. -/
theorem geometric_schedule_initial (β₀ : ℝ) {K : ℕ} (hK : 0 < K) :
    geometricBeta β₀ K 0 = β₀ := by
  unfold geometricBeta
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [div_self hK']

/-- The fixed geometric `β` schedule is monotone nondecreasing in `k` whenever `0 < β₀ ≤ 1`. -/
theorem geometric_schedule_mono {β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ ≤ 1) {K k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    geometricBeta β₀ K k₁ ≤ geometricBeta β₀ K k₂ := by
  unfold geometricBeta
  apply rpow_le_rpow_of_exponent_ge hβ0 hβ1
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  exact div_le_div_of_nonneg_right (by linarith) hK

/-! ## 8. Deterministic rescue cycle invariance & pilot mode-miss bound -/

/-- Composition of finite-state transition kernels `(K₁ ∘ K₂)(x, z) = ∑ y, K₁(x, y) K₂(y, z)`. -/
def kernelComp {n : ℕ} (K₁ K₂ : Fin n → Fin n → ℝ) (x z : Fin n) : ℝ :=
  ∑ y, K₁ x y * K₂ y z

/-- `k`-fold iterate of a finite-state transition kernel. -/
def kernelPow {n : ℕ} (K : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | k + 1 => kernelComp (kernelPow K k) K

/-- Composition of two `p`-invariant finite-state kernels preserves `p`. -/
private lemma kernelComp_invariant {n : ℕ} {p : Fin n → ℝ} {K₁ K₂ : Fin n → Fin n → ℝ}
    (hK₁ : ∀ x, ∑ y, p y * K₁ y x = p x) (hK₂ : ∀ x, ∑ y, p y * K₂ y x = p x) :
    ∀ x, ∑ y, p y * kernelComp K₁ K₂ y x = p x := by
  intro z
  unfold kernelComp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ y : Fin n,
      ∑ x : Fin n, p x * (K₁ x y * K₂ y z) = (∑ x : Fin n, p x * K₁ x y) * K₂ y z := by
    intro y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [h, hK₁]
  exact hK₂ z

/-- Any finite iterate of a `p`-invariant finite-state kernel preserves `p`. -/
private lemma kernelPow_invariant {n : ℕ} {p : Fin n → ℝ} {K : Fin n → Fin n → ℝ}
    (hK : ∀ x, ∑ y, p y * K y x = p x) :
    ∀ k x, ∑ y, p y * kernelPow K k y x = p x
  | 0, x => by
    simp [kernelPow]
  | k + 1, x => kernelComp_invariant (kernelPow_invariant hK k) hK x

/-- Fixed deterministic rescue cycle invariance: if both `K_imh` and `K_rescue` preserve `p`
(`∀ x, ∑ y, p y * K y x = p x`), then applying `K_imh` `k` times followed by `K_rescue`
preserves `p`. -/
theorem rescue_cycle_invariant {n : ℕ} {p : Fin n → ℝ} {K_imh K_rescue : Fin n → Fin n → ℝ}
    (h_imh : ∀ x, ∑ y, p y * K_imh y x = p x)
    (h_rescue : ∀ x, ∑ y, p y * K_rescue y x = p x) (k : ℕ) :
    ∀ x, ∑ y, p y * kernelComp (kernelPow K_imh k) K_rescue y x = p x :=
  kernelComp_invariant (kernelPow_invariant h_imh k) h_rescue

/-- Pilot mode-miss bound (Bernoulli's inequality): if a proposal assigns mass `δ ∈ (0, 1)` to a
missing region, the probability `(1 - δ) ^ n` of zero hits in `n` independent pilot draws is
strictly positive and at least `1 - n * δ` (e.g. a 96-draw pilot misses a `0.1%` mode with
probability `> 90%`). -/
theorem pilot_blind {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    0 < (1 - δ) ^ n ∧ 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  constructor
  · exact pow_pos (by linarith) n
  · induction n with
    | zero => simp
    | succ k ih =>
      have h1 : 0 ≤ 1 - δ := by linarith
      have hmul : (1 - (k : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ k * (1 - δ) :=
        mul_le_mul_of_nonneg_right ih h1
      have hquad : 1 - ((k + 1 : ℕ) : ℝ) * δ ≤ (1 - (k : ℝ) * δ) * (1 - δ) := by
        push_cast
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
        nlinarith
      calc 1 - ((k + 1 : ℕ) : ℝ) * δ
          ≤ (1 - (k : ℝ) * δ) * (1 - δ) := hquad
        _ ≤ (1 - δ) ^ k * (1 - δ) := hmul
        _ = (1 - δ) ^ (k + 1) := by rw [pow_succ]

end Cascade.Bridges.HeavyTailProposal
