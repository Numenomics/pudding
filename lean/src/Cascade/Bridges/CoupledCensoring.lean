import Cascade.Bridges.CoupledLag
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.Variance

/-!
# Censoring and truncation of coupled estimators

Conditioning on a meeting by the cap can discard the entire mean of a lag-one
estimator. Keeping every replicate and dropping only late corrections instead
costs at most the weighted survival tail times the observable's oscillation.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Coupled

/-- Mean among completed replicates, for an event of positive probability. -/
def completedMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
    (X : Ω → ℝ) : ℝ := (∫ ω in E, X ω ∂P) / P.real E

namespace TwoState

/-- The state observable takes only the values zero and one. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_mem (b : Bool) : bit b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [bit]

/-- The geometric coordinate counts failures before success, so the duration
of a disagreement is one more than this coordinate. -/
def duration (n : ℕ) : ℝ := n + 1

def H (ω : Bool × ℕ) : ℝ := bit ω.1 * duration ω.2

def meeting (ω : Bool × ℕ) : ℕ := if ω.1 then ω.2 + 2 else 1

def immediate : Set (Bool × ℕ) := {ω | meeting ω = 1}

lemma immediate_iff (ω : Bool × ℕ) : ω ∈ immediate ↔ ω.1 = false := by
  rcases ω with ⟨b, n⟩
  cases b <;> simp [immediate, meeting]

lemma zero_of_immediate (ω : Bool × ℕ) (h : ω ∈ immediate) : H ω = 0 := by
  simp [H, (immediate_iff ω).mp h, bit]

/-- Start both chains at zero. Up to the meeting, the only possible disagreement
is (one, zero). The common continuation after meeting is immaterial. -/
lemma lag_one (ω : Bool × ℕ) :
    lagEstimator (fun t => bit (if 0 < t ∧ t < meeting ω then ω.1 else false))
      (fun _ => bit false) 1 (meeting ω) 0 = H ω := by
  rcases ω with ⟨b, n⟩
  cases b
  · simp [lagEstimator, meeting, H, bit]
  simp only [lagEstimator, meeting, ↓reduceIte, Nat.zero_lt_succ, lt_self_iff_false,
    false_and, bit, Bool.false_eq_true, zero_add, mul_one, sub_zero, H, one_mul]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  trans ∑ _j ∈ Finset.Icc 1 (n + 1), (1 : ℝ)
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    simp [show 0 < j by omega, show j < n + 2 by omega]
  · simp [Nat.card_Icc, duration]

/-- Exact first moment of the positive geometric duration. -/
lemma duration_mean {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ => (1 - s) ^ n * s * duration n) (1 / s) := by
  have hr : ‖1 - s‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_lt_one (r := 1 - s) (by linarith) (by linarith))).mul_right s
  convert h using 1
  · ext n
    simp only [duration]
    ring
  · rw [sub_sub_cancel]
    field_simp
    ring

/-- Exact second moment, including the shift from failures to duration. -/
lemma duration_second_moment {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ => (1 - s) ^ n * s * duration n ^ 2) ((2 - s) / s ^ 2) := by
  have hr : ‖1 - s‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h := (((hasSum_sq_mul_geometric_of_norm_lt_one hr).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 2)).add
    (hasSum_geometric_of_lt_one (r := 1 - s) (by linarith) (by linarith))).mul_right s
  convert h using 1
  · ext n
    simp only [duration]
    ring
  · rw [sub_sub_cancel]
    field_simp
    ring

/-- Independent Bernoulli and geometric draws, with parameters p and s. -/
abbrev law (p s : unitInterval) : Measure (Bool × ℕ) :=
  (bernoulliMeasure true false p).prod (geometricMeasure s)

variable (p s : unitInterval)

lemma immediate_probability : (law p s).real immediate = 1 - (p : ℝ) := by
  have he : immediate = ({false} : Set Bool) ×ˢ (Set.univ : Set ℕ) := by
    ext ω
    simp [immediate_iff]
  rw [he, law, Measure.real_def, Measure.prod_prod, measure_univ, mul_one]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
    (by simp) (by simp)

lemma completed_mean : completedMean (law p s) immediate H = 0 := by
  rw [completedMean, setIntegral_eq_zero_of_forall_eq_zero zero_of_immediate, zero_div]

variable (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
include hs hs1

lemma mean : (∫ ω, H ω ∂law p s) = (p : ℝ) / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  simp only [law, H]
  rw [integral_prod_mul bit duration, integral_bernoulliMeasure,
    integral_geometricMeasure hs0]
  simp only [smul_eq_mul, (duration_mean hs hs1).tsum_eq, bit, Bool.false_eq_true,
    ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

lemma second_moment : (∫ ω, H ω ^ 2 ∂law p s) = (p : ℝ) * (2 - s) / (s : ℝ) ^ 2 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  simp only [H, mul_pow, law]
  rw [integral_prod_mul (fun b => bit b ^ 2) (fun n => duration n ^ 2),
    integral_bernoulliMeasure, integral_geometricMeasure hs0]
  simp only [smul_eq_mul, (duration_second_moment hs hs1).tsum_eq, bit, Bool.false_eq_true,
    ↓reduceIte, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero]
  ring

lemma square_integrable : MemLp H 2 (law p s) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg : Integrable (fun n => duration n ^ 2) (geometricMeasure s) := by
    rw [integrable_geometricMeasure_iff hs0]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (duration_second_moment hs hs1).summable
  rw [memLp_two_iff_integrable_sq (measurable_of_countable H).aestronglyMeasurable]
  simp only [H, mul_pow]
  exact (integrable_bernoulliMeasure true false p (fun b => bit b ^ 2)).mul_prod hg

lemma variance_eq : Var[H; law p s] = (p : ℝ) * (2 - s - p) / (s : ℝ) ^ 2 := by
  rw [variance_eq_sub (square_integrable p s hs hs1)]
  simp only [Pi.pow_apply, second_moment p s hs hs1, mean p s hs hs1]
  ring

end TwoState
end Coupled

open Coupled Coupled.TwoState


/-- Parameters of the two-state chain, with off-diagonal probabilities p and q. -/
abbrev Coupled.TwoState.chainLaw (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : p + q < 1) :=
  law ⟨p, hp.le, by linarith⟩ ⟨p + q, by linarith, hs.le⟩

/-- At cap one the completed sample has positive probability but zero mean. -/
theorem two_state_censoring_counterexample (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hs : p + q < 1) :
    let P := chainLaw p q hp hq hs
    P.real immediate = 1 - p ∧ 0 < P.real immediate ∧
    (∀ ω ∈ immediate, H ω = 0) ∧ completedMean P immediate H = 0 ∧
    (∫ ω, H ω ∂P) = p / (p + q) ∧
    |completedMean P immediate H - ∫ ω, H ω ∂P| = p / (p + q) ∧
    Var[H; P] = p * (2 - (p + q) - p) / (p + q) ^ 2 := by
  dsimp only [chainLaw]
  refine ⟨immediate_probability .., ?_, zero_of_immediate, completed_mean ..,
    TwoState.mean _ _ (add_pos hp hq) hs, ?_, variance_eq _ _ (add_pos hp hq) hs⟩
  · rw [immediate_probability]
    dsimp
    linarith
  · rw [completed_mean, TwoState.mean _ _ (add_pos hp hq) hs, zero_sub, abs_neg,
      abs_of_pos (div_pos hp (add_pos hp hq))]

/-- With symmetric transitions the missing fraction tends to zero while the
absolute conditional bias stays at one half. -/
theorem symmetric_two_state_censoring (ε : ℝ) (hε : 0 < ε) (hhalf : ε < 1 / 2) :
    let P := chainLaw ε ε hε hε (by linarith)
    P.real immediate = 1 - ε ∧ (∫ ω, H ω ∂P) = 1 / 2 ∧
    |completedMean P immediate H - ∫ ω, H ω ∂P| = 1 / 2 ∧
    Var[H; P] = 1 / (2 * ε) - 3 / 4 := by
  obtain ⟨hP, _, _, _, hm, hb, hv⟩ :=
    two_state_censoring_counterexample ε ε hε hε (by linarith)
  have he : ε / (ε + ε) = 1 / 2 := by field_simp; ring
  exact ⟨hP, hm.trans he, hb.trans he, hv.trans (by field_simp; ring)⟩

/-- No constant times the discarded fraction controls completed-only bias,
even for the observable `bit` taking values in [0,1]. -/
theorem no_universal_censoring_fraction_bias_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ (ε : ℝ) (hε : 0 < ε) (hhalf : ε < 1 / 2),
      let P := chainLaw ε ε hε hε (by linarith)
      P.real immediate = 1 - ε ∧
      K * ε < |completedMean P immediate H - ∫ ω, H ω ∂P| := by
  let ε := 1 / (4 * (K + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hhalf : ε < 1 / 2 := by
    unfold ε
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨hP, _, hb, _⟩ := symmetric_two_state_censoring ε hε hhalf
  refine ⟨ε, hε, hhalf, hP, ?_⟩
  rw [hb]
  unfold ε
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

section Conditioning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cauchy-Schwarz for covariance, from the variance of X - a Y.
The discriminant proof also handles constant Y. -/
private lemma covariance_sq_le {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  have h : ∀ a : ℝ, 0 ≤ Var[Y; P] * (a * a) + (-2 * cov[X, Y; P]) * a + Var[X; P] := by
    intro a
    have hv := variance_nonneg (fun ω => X ω - a * Y ω) P
    rw [variance_fun_sub hX (hY.const_mul a), covariance_const_mul_right,
      variance_const_mul] at hv
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- Conditioning an unbiased estimator on completion changes its mean by
the covariance with the completion indicator divided by the completion probability. -/
theorem completion_conditioning_cs_bias_bound (X : Ω → ℝ) (Z : ℝ) (E : Set Ω)
    (hX : MemLp X 2 P) (hu : (∫ ω, X ω ∂P) = Z) (hE : MeasurableSet E)
    (hp : 0 < P.real E) :
    |completedMean P E X - Z| ≤ √(Var[X; P] * (1 - P.real E) / P.real E) := by
  let I : Ω → ℝ := E.indicator 1
  have hI : MemLp I 2 P :=
    memLp_indicator_const 2 hE.nullMeasurableSet 1 (.inr (measure_ne_top P E))
  have hI2 : I ^ 2 = I := by
    ext ω
    by_cases h : ω ∈ E <;> simp [I, h]
  have hXI : X * I = E.indicator X := by
    ext ω
    by_cases h : ω ∈ E <;> simp [I, h]
  have hmean : (∫ ω, I ω ∂P) = P.real E := integral_indicator_one hE
  have h := covariance_sq_le hX hI
  rw [covariance_eq_sub hX hI, variance_eq_sub hI, hI2, hXI, integral_indicator hE,
    hu, hmean] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, completedMean, div_sub' hp.ne', div_pow, div_le_div_iff₀ (by positivity) hp]
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le]

end Conditioning


namespace Coupled

/-- The nonzero correction at t can only occur before meeting. Use
`bcWeight t k m L` to select the correction times of the time average. -/
def correction {Ω S : Type*} (h : S → ℝ) (X Y : ℕ → Ω → S) (L : ℕ)
    (w : ℕ → ℝ) (τ : Ω → ℕ) (t : ℕ) : Ω → ℝ :=
  {ω | t < τ ω}.indicator (fun ω => w t * (h (X t ω) - h (Y (t - L) ω)))

lemma bcWeight_mem (t k m L : ℕ) (hL : 1 ≤ L) : bcWeight t k m L ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : bcCount t k m L ≤ m - k + 1 := by
    rw [bc_count_exact t k m L hL]
    refine (Finset.card_filter_le ..).trans ?_
    rw [Nat.card_Icc]
    omega
  unfold bcWeight
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hc)⟩

end Coupled

section Truncation

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Absolute summability in L¹ gives both integrability and a bound on the mean. -/
private lemma mean_series_bound {F : ℕ → Ω → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hF : ∀ t, Integrable (F t) P) (ha : HasSum a b)
    (hle : ∀ t, (∫ ω, ‖F t ω‖ ∂P) ≤ a t) :
    Integrable (fun ω => ∑' t, F t ω) P ∧ |∫ ω, ∑' t, F t ω ∂P| ≤ b := by
  have hs := ha.summable.of_nonneg_of_le (fun t => integral_nonneg fun ω => norm_nonneg _) hle
  constructor
  · refine ⟨AEStronglyMeasurable.tsum (fun t => (hF t).1), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono (fun ω => eNorm_tsum_le_tsum_eNorm
      (f := fun t => F t ω))) ?_
    rw [lintegral_tsum (fun t => (hF t).1.eNorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF _)]
    exact hs.tsum_ofReal_lt_top
  · rw [← Real.norm_eq_abs]
    exact (hasSum_integral_of_summable_integral_norm hF hs).norm_le_of_bounded ha
      (fun t => (norm_integral_le_integral_norm _).trans (hle t))

/-- Reindex a tail starting strictly after C. -/
private lemma hasSum_after_iff {a : ℕ → ℝ} {b : ℝ} {C : ℕ} :
    HasSum (fun t => if C < t then a t else 0) b ↔
      HasSum (fun n => a (n + (C + 1))) b := by
  have hz : (∑ t ∈ Finset.range (C + 1), if C < t then a t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    exact ite_eq_right (by omega)
  have he := hasSum_nat_add_iff (f := fun t => if C < t then a t else 0) (g := b) (C + 1)
  simp only [hz, add_zero, show ∀ n : ℕ, C < n + (C + 1) from fun n => by omega,
    ↓reduceIte] at he
  exact he.symm

variable [IsProbabilityMeasure P]

variable (h : S → ℝ) (X Y : ℕ → Ω → S) (L C : ℕ) (w : ℕ → ℝ) (τ : Ω → ℕ)
    (base : Ω → ℝ) (osc : ℝ)
    (hbase : Integrable base P) (hX : ∀ t, Integrable (fun ω => h (X t ω)) P)
    (hY : ∀ t, Integrable (fun ω => h (Y t ω)) P) (hτ : Measurable τ)
    (hosc : ∀ x y, |h x - h y| ≤ osc) (hw : ∀ t, w t ∈ Set.Icc (0 : ℝ) 1)

include hbase hX hY hτ hosc hw

/-- Retain all replicates and truncate only the correction. The common base
can be any integrable random variable, in particular the average through m
when C ≥ m. The summability assumption includes bounded meeting times. -/
theorem truncated_coupled_bias_bound
    (hs : Summable (fun t => if C < t then w t * P.real {ω | t < τ ω} else 0)) :
    |(∫ ω, base ω + ∑ t ∈ Finset.range (C + 1), correction h X Y L w τ t ω ∂P) -
      (∫ ω, base ω + ∑' t, correction h X Y L w τ t ω ∂P)| ≤
      osc * ∑' t, if C < t then w t * P.real {ω | t < τ ω} else 0 := by
  let D := correction h X Y L w τ
  have hD (t : ℕ) : Integrable (D t) P :=
    (((hX t).sub (hY (t - L))).const_mul (w t)).indicator
      (measurableSet_lt measurable_const hτ)
  have hnorm (t : ℕ) : (∫ ω, ‖D t ω‖ ∂P) ≤ osc * (w t * P.real {ω | t < τ ω}) := by
    have hm : MeasurableSet {ω | t < τ ω} := measurableSet_lt measurable_const hτ
    calc
      _ ≤ ∫ ω, {ω | t < τ ω}.indicator (fun _ => w t * osc) ω ∂P := by
        refine integral_mono (hD t).norm ((integrable_const _).indicator hm) fun ω => ?_
        by_cases ht : t < τ ω
        · simp only [D, correction, Set.indicator_of_mem (show ω ∈ {ω | t < τ ω} from ht),
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw t).1]
          exact mul_le_mul_of_nonneg_left (hosc _ _) (hw t).1
        · simp [D, correction, ht]
      _ = _ := by rw [integral_indicator_const _ hm, smul_eq_mul]; ring
  have ha := (hasSum_after_iff.mp hs.hasSum).mul_left osc
  obtain ⟨hint, hbound⟩ := mean_series_bound (F := fun n => D (n + (C + 1)))
    (fun n => hD _) ha (fun n => hnorm _)
  have hsplit (ω : Ω) : base ω + ∑' t, D t ω =
      (base ω + ∑ t ∈ Finset.range (C + 1), D t ω) + ∑' n, D (n + (C + 1)) ω := by
    have hd : Summable (fun t => D t ω) := by
      refine summable_of_ne_finset_zero (s := Finset.range (τ ω)) fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact Set.indicator_of_notMem ht _
    rw [add_assoc, hd.sum_add_tsum_nat_add (C + 1)]
  unfold D at hsplit
  simp_rw [hsplit]
  rw [integral_add (hbase.fun_add (integrable_finsetSum _ (fun t _ => hD t))) hint,
    sub_add_cancel_left, abs_neg]
  exact hbound


/-- Under a geometric meeting hazard the survival series is automatically
summable. Its first omitted term carries a factor of 1 - η, even when η = 1. -/
theorem truncated_coupled_geometric_hazard_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hhazard : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | C + k < τ ω} ≤ P.real {ω | C < τ ω} * (1 - η) ^ k) :
    |(∫ ω, base ω + ∑ t ∈ Finset.range (C + 1), correction h X Y L w τ t ω ∂P) -
      (∫ ω, base ω + ∑' t, correction h X Y L w τ t ω ∂P)| ≤
      osc * P.real {ω | C < τ ω} * (1 - η) / η := by
  let p := P.real {ω | C < τ ω}
  let a := fun t => if C < t then w t * P.real {ω | t < τ ω} else 0
  let b := fun t => if C < t then p * (1 - η) ^ (t - C) else 0
  have hb : HasSum b (p * (1 - η) / η) := by
    apply hasSum_after_iff.mpr
    have hg := hasSum_geometric_of_lt_one (r := 1 - η) (by linarith) (by linarith)
    rw [sub_sub_cancel] at hg
    rw [div_eq_mul_inv]
    refine (hg.mul_left (p * (1 - η))).congr_fun fun n => ?_
    rw [show n + (C + 1) - C = n + 1 by omega, pow_succ']
    ring
  have hab (t : ℕ) : a t ≤ b t := by
    unfold a b
    split_ifs with ht
    · refine (mul_le_of_le_one_left measureReal_nonneg (hw t).2).trans ?_
      simpa only [Nat.add_sub_of_le ht.le] using hhazard (t - C) (by omega)
    · exact le_rfl
  have ha : Summable a := by
    refine hb.summable.of_nonneg_of_le (fun t => ?_) hab
    unfold a
    split
    · exact mul_nonneg (hw t).1 measureReal_nonneg
    · exact le_rfl
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  have hosc0 := (abs_nonneg _).trans (hosc (X 0 ω) (X 0 ω))
  refine (truncated_coupled_bias_bound h X Y L C w τ base osc hbase hX hY hτ hosc hw ha).trans ?_
  refine (mul_le_mul_of_nonneg_left (hasSum_le hab ha.hasSum hb) hosc0).trans_eq ?_
  unfold p
  ring

end Truncation

end CascadeVNext
