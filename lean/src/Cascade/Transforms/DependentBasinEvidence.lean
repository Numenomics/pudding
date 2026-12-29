import Cascade.Transforms.BasinEvidence
import Mathlib.Analysis.Convex.Jensen

/-!
For a fixed fit, keep the reference experiment independent of each chain.
The marginal bridge means may differ between chains. Within a chain even identical
copies are allowed. The exponent is one throughout, including in the bridge scale.
A higher exponent needs a joint moment bound, for example the product bound from
independent draws in `BasinSample`. A mixing rate would need a quantitative
correction to that bound. An estimated effective sample size supplies neither.

`upperBet_one_valid` certifies the upper bet with `effective = 1`.
The separate `wrong_drop_measure_le` theorem still requires `BasinSample`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
namespace Cascade.Transforms.BasinEvidence

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
  {μ : Measure Ω} {Q : Ratios Ω} {P : κ → Ratios Ω} {Z a c : ℝ}

/-- The common marginal is used only through its bridge moments. -/
structure MarginalSample (μ : Measure Ω) (Q : Ratios Ω) (P : κ → Ratios Ω) (Z : ℝ) where
  qIndep : iIndepFun Q.r μ
  separate : ∀ k i, IndepFun (fun ω j => Q.r j ω) ((P k).r i) μ
  w : κ → ℝ
  nonneg : ∀ k, 0 ≤ w k
  total : ∑ k, w k = 1
  A : ℝ → ℝ
  B : κ → ℝ → ℝ
  qMean : ∀ c, 0 < c → ∀ i, (∫ ω, Q.r i ω / (Q.r i ω + c) ∂μ) = A c
  pMean : ∀ c, 0 < c → ∀ k i, (∫ ω, c / ((P k).r i ω + c) ∂μ) = B k c
  bridge : ∀ c, 0 < c → Z / c * (∑ k, w k * B k c) ≤ A c

theorem chainBet_one_le (p : Ratios Ω) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    (ω : Ω) : chainBet p a c 1 ω ≤ (∑ i, (1 + pGain a c (p.r i ω))) / p.n := by
  have hn := p.pos
  let x := fun i => 1 + pGain a c (p.r i ω)
  have hx (i) : 0 < x i := add_pos_of_pos_of_nonneg one_pos (pGain_nonneg ha hc (p.nonneg i ω))
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin p.n => 1 / (p.n : ℝ))
    (p := fun i => log (x i)) (fun _ _ => by positivity)
    (by simp [hn.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum, exp_log (hx _)] at h
  exact h.trans_eq (by unfold x; ring)

variable [IsProbabilityMeasure μ]

/-- Selecting a fixed time in each chain gives a one-observation experiment. -/
def atTime (p : Ratios Ω) (t : ℕ) : Ratios Ω where
  n := 1
  pos := one_pos
  r _ := p.r ⟨t % p.n, Nat.mod_lt _ p.pos⟩
  nonneg _ := p.nonneg _
  meas _ := p.meas _

def MarginalSample.slice (s : MarginalSample μ Q P Z) (t : ℕ) :
    BasinSample μ Q (fun k => atTime (P k) t) Z 1 where
  pos := one_pos
  count _ := by simp [atTime]
  qIndep := s.qIndep
  pIndep k := by unfold atTime; exact iIndepFun.of_subsingleton
  separate k := (s.separate k ⟨t % (P k).n, Nat.mod_lt _ (P k).pos⟩).comp
    measurable_id (show Measurable (fun x : ℝ => fun _ : Fin 1 => x) by fun_prop)
  w := s.w
  nonneg := s.nonneg
  total := s.total
  A := s.A
  B := s.B
  qMean := s.qMean
  pMean c hc k _ := s.pMean c hc k _
  bridge := s.bridge

/-- Average one-time bets for the chain with least true mean at this scale.
No joint law across times or chains enters the bound. -/
theorem upperBet_one_valid (s : MarginalSample μ Q P Z) (hZ : 0 < Z)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : EValue μ (upperBet Q P 1 a Z) := by
  let c := a * Z * Q.n / 1
  have ha0 := ha.1
  have hm := Q.pos
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j => s.B j c)
    Finset.univ_nonempty
  have hB : Z / c * s.B k c ≤ s.A c := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (s.bridge c hc)
    calc s.B k c = ∑ j, s.w j * s.B k c := by rw [← Finset.sum_mul, s.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (s.nonneg j)
  let q := fun ω => ∏ i, qFactor a c (Q.r i ω)
  have hq (ω : Ω) : 0 ≤ q ω := Finset.prod_nonneg fun i _ =>
    ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1
  let E := fun (i : Fin (P k).n) ω => q ω * (1 + pGain a c ((P k).r i ω))
  have he (i : Fin (P k).n) : EValue μ (E i) := by
    have h := (s.slice i.val).joint hZ ha k (c := c) rfl hB
    refine ⟨fun ω => mul_nonneg (hq ω) (add_nonneg zero_le_one
      (pGain_nonneg ha hc ((P k).nonneg i ω))), ?_, ?_⟩
    all_goals simp only [E, q, adjusted, atTime, Nat.mod_eq_of_lt i.isLt, Pi.mul_def,
      Fin.prod_univ_one, Nat.cast_one, div_one, one_mul, Fin.eta] at h ⊢
    · exact h.1
    · exact h.2
  have : NeZero (P k).n := ⟨(P k).pos.ne'⟩
  have avg := EValue.average he
  have hnn : ∀ ω, 0 ≤ upperBet Q P 1 a Z ω := fun ω =>
    mul_nonneg (hq ω) (le_ciInf fun _ => (exp_pos _).le)
  have hle (ω : Ω) : upperBet Q P 1 a Z ω ≤ (∑ i, E i ω) / Fintype.card (Fin (P k).n) := by
    unfold E
    rw [Fintype.card_fin, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ciInf_le (Finite.bddBelow_range (fun j => chainBet (P j) a c 1 ω)) k).trans
        (chainBet_one_le _ ha hc ω)) (hq ω)
  have hint := avg.integrable.mono' (upperBet_measurable Q P 1 a Z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      exact hle ω)
  exact ⟨hnn, hint, (integral_mono hint avg.integrable hle).trans avg.expectation⟩

theorem upperTest_one_reject {J : Type*} [Fintype J] [Nonempty J]
    (fit : GivenFit μ (fun ν => Nonempty (MarginalSample ν Q P Z))) (hZ : 0 < Z)
    {tilt : J → ℝ} (ha : ∀ j, tilt j ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) :
    μ.real {ω | 1 / β ≤ upperTest Q P 1 tilt Z ω} ≤ β := by
  refine fit.reject ?_ ?_ hβ
  · exact (Finset.measurable_fun_sum Finset.univ
      (f := fun j => upperBet Q P 1 (tilt j) Z) fun j _ =>
        upperBet_measurable Q P 1 (tilt j) Z).div_const _
  · rintro ν hν ⟨s⟩
    exact EValue.average (fun j => upperBet_one_valid s hZ (ha j))

end Cascade.Transforms.BasinEvidence
