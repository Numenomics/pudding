import Cascade.Transforms.BasinEvidence
import Mathlib.Analysis.Convex.Jensen

/-!
# Dependent-Chain and Multi-Chain Basin Evidence

For a fixed fit, keep the reference experiment independent of each chain.
The marginal bridge means may differ between chains. Within a chain even identical
copies are allowed. The exponent is one throughout, including in the bridge scale.
A higher exponent needs a joint moment bound, for example the product bound from
independent draws in `BasinSample`. A mixing rate would need a quantitative
correction to that bound. An estimated effective sample size supplies neither.

This module closes the dependent-chain soundness gaps left open by `BasinEvidence.lean`:

1. **Exponent-1 dependent-chain validity (`upperBet_one_valid`, `upperTest_one_reject`)**
   and concrete `n = 2` duplicated-draw refutation (`upperBet_one_duplicated_valid`,
   `upperBet_two_duplicated_fails`): on a 4-point probability space satisfying
   `MarginalSample`, exponent `1` is a valid `EValue` while exponent `2` strictly violates
   `EValue` (both Bochner integral and `ENNReal` Lebesgue integral exceed `1`). This
   refutes exponent `2` on a dependent chain and shows that `MarginalSample` alone
   provides no general exponent-inflation guarantee (no specific ESS estimator is analyzed).
2. **Held-out / frozen-reference soundness (`givenFit_eValue`,
   `pilotFrozen_from_prod_evalue`, `splitChainCrossFit_from_prod_evalue`,
   `frozen_reference_valid`, `crossfit_reference_bias_counterexample`):**
   Constructive Fubini proofs show that when a score is conditionally a valid `EValue`
   given a fit on an independent pilot space or disjoint independent chain fold,
   integrating over the fit yields an unconditional `EValue`. Conversely, fitting the
   reference density `q` on the same dependent chain can break `EValue` even at
   exponent `1` and exact target marginal (by violating `MarginalSample.bridge`, with
   exact expectation `4200 / 3971 > 1`), whereas freezing the same reference family on an
   independent pilot draw restores `EValue`.
3. **Multi-chain independent product `EValue` for arbitrarily autocorrelated chains
   (`EValue.prod_indep`, `upperBet_indep_chains_product_evalue`,
   `upperTest_indep_chains_product_evalue`, `prod_upperTest_indep_chains_evalue`,
   `chain_product_upperBet_valid`, `indepChains_upperBet_bias_budget`,
   `indepChains_upperBet_biased_evalue`, `indepChains_unmixed_fails`):**
   Permits multiplying `K` chain contributions at exponent `1` each across `K` mutually
   independent chains (each internally arbitrarily autocorrelated) in both:
   - the per-chain independent-reference product `∏ k : Fin K, upperBet (Q k) (P k) 1 a Z`
     (valid even for unmixed heterogeneous basins via `min` inside each `upperBet`), and
   - the shared-reference `K`-chain product `upperBetIndepChains Q P a Z` at common scale
     `c = a * Z * Q.n / K` (with explicit burn-in bias budget `η ≥ 0` and exact unmixed
     boundary counterexample `159068 / 136161 > 1`).
4. **Dependent-chain and multi-chain `wrong_drop_measure_le` (`EValue.reject_ennreal`,
   `wrong_drop_of_evalues`, `wrong_drop_of_evalues_ennreal`,
   `dependent_upperBet_reject_ennreal`, `dependent_wrong_drop_measure_le`,
   `dependent_wrong_drop_measure_ennreal_le`,
   `dependent_multi_chain_wrong_drop_measure_le`,
   `dependent_multi_chain_wrong_drop_measure_ennreal_le`,
   `dependent_prod_chains_wrong_drop_measure_le`,
   `pilotFrozen_indepChains_wrong_drop_measure_le`):**
   Closes `BasinEvidence.wrong_drop_measure_le` without requiring i.i.d. within-chain
   draws (`BasinSample.pIndep`), in both `μ.real ≤ δ` and `μ ≤ ENNReal.ofReal δ` forms.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Cascade.Transforms.BasinEvidence

section DependentCore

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

end DependentCore

/-! ## 1. Concrete `n = 2` Dependent-Chain Refutation -/

section DuplicatedChainRefutation

/-- Two-point uniform reference law `q = (1/2, 1/2)` on `Bool`. -/
def duplicatedMuQ : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

/-- Skewed target/basin law `p = (1/256, 255/256)` on `Bool` (`Z = 1`). -/
def duplicatedMuP : Measure Bool :=
  ENNReal.ofReal (1 / 256) • Measure.dirac false + ENNReal.ofReal (255 / 256) • Measure.dirac true

/-- Product probability measure on `Bool × Bool` with independent reference and chain states. -/
def duplicatedMu : Measure (Bool × Bool) := duplicatedMuQ.prod duplicatedMuP

/-- Exact likelihood ratio `r = p / q`: `1/128` at `false`, `255/128` at `true`. -/
def duplicatedRatio (b : Bool) : ℝ := if b then 255 / 128 else 1 / 128

instance : IsProbabilityMeasure duplicatedMuQ := by
  constructor
  simp only [duplicatedMuQ, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure duplicatedMuP := by
  constructor
  simp only [duplicatedMuP, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure duplicatedMu := by
  unfold duplicatedMu
  infer_instance

private lemma duplicatedRatio_nonneg (b : Bool) : 0 ≤ duplicatedRatio b := by
  cases b <;> norm_num [duplicatedRatio]

/-- Single reference draw `Q` (`m = 1`). -/
def duplicatedQ : Ratios (Bool × Bool) where
  n := 1
  pos := one_pos
  r _ ω := duplicatedRatio ω.1
  nonneg _ ω := duplicatedRatio_nonneg ω.1
  meas _ := by fun_prop

/-- Single chain (`Unit`) with `n = 2` duplicated draws, both equal to `ω.2`. -/
def duplicatedP : Unit → Ratios (Bool × Bool) := fun _ =>
  { n := 2
    pos := by norm_num
    r _ ω := duplicatedRatio ω.2
    nonneg _ ω := duplicatedRatio_nonneg ω.2
    meas _ := by fun_prop }

private lemma integral_smul_dirac_pt {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (c : ℝ) (hc : 0 ≤ c) (x : α) (f : α → ℝ) :
    ∫ b, f b ∂(ENNReal.ofReal c • Measure.dirac x) = c * f x := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]

private lemma integrable_smul_dirac_pt {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (c : ℝ) (x : α) (f : α → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) := by
  have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := ⟨by simp⟩
  exact Integrable.of_finite

private lemma integral_duplicatedMuQ (f : Bool → ℝ) :
    ∫ b, f b ∂duplicatedMuQ = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  unfold duplicatedMuQ
  rw [integral_add_measure (integrable_smul_dirac_pt _ _ f) (integrable_smul_dirac_pt _ _ f),
    integral_smul_dirac_pt _ (by norm_num), integral_smul_dirac_pt _ (by norm_num)]

private lemma integral_duplicatedMuP (f : Bool → ℝ) :
    ∫ b, f b ∂duplicatedMuP = (1 / 256 : ℝ) * f false + (255 / 256 : ℝ) * f true := by
  unfold duplicatedMuP
  rw [integral_add_measure (integrable_smul_dirac_pt _ _ f) (integrable_smul_dirac_pt _ _ f),
    integral_smul_dirac_pt _ (by norm_num), integral_smul_dirac_pt _ (by norm_num)]

private lemma integral_duplicatedMu (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂duplicatedMu =
      (1 / 512 : ℝ) * f (false, false) +
      (255 / 512 : ℝ) * f (false, true) +
      (1 / 512 : ℝ) * f (true, false) +
      (255 / 512 : ℝ) * f (true, true) := by
  unfold duplicatedMu
  rw [integral_prod f Integrable.of_finite]
  simp only [integral_duplicatedMuQ, integral_duplicatedMuP]
  ring

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : ((Prod.fst : α × β → α) ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by
    ext ⟨a, b⟩; simp
  have h2 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext ⟨a, b⟩; simp
  have h3 : (Prod.snd : α × β → β) ⁻¹' t = (Set.univ : Set α) ×ˢ t := by
    ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- The duplicated 2-draw chain satisfies `MarginalSample duplicatedMu duplicatedQ duplicatedP 1`. -/
def duplicatedMarginalSample : MarginalSample duplicatedMu duplicatedQ duplicatedP 1 where
  qIndep := by
    change iIndepFun (fun (_ : Fin 1) (ω : Bool × Bool) => duplicatedRatio ω.1) duplicatedMu
    exact iIndepFun.of_subsingleton
  separate _ _ :=
    (indepFun_fst_snd_prod duplicatedMuQ duplicatedMuP).comp
      (show Measurable (fun (b : Bool) (_ : Fin 1) => duplicatedRatio b) by fun_prop)
      (show Measurable duplicatedRatio by fun_prop)
  w _ := 1
  nonneg _ := zero_le_one
  total := by simp
  A c := (1 / 2 : ℝ) * ((1 / 128) / (1 / 128 + c)) +
    (1 / 2 : ℝ) * ((255 / 128) / (255 / 128 + c))
  B _ c := (1 / 256 : ℝ) * (c / (1 / 128 + c)) +
    (255 / 256 : ℝ) * (c / (255 / 128 + c))
  qMean c _ _ := by
    change ∫ ω, duplicatedRatio ω.1 / (duplicatedRatio ω.1 + c) ∂duplicatedMu = _
    rw [integral_duplicatedMu]
    simp only [duplicatedRatio, Bool.false_eq_true, ↓reduceIte]
    ring
  pMean c _ _ _ := by
    change ∫ ω, c / (duplicatedRatio ω.2 + c) ∂duplicatedMu = _
    rw [integral_duplicatedMu]
    simp only [duplicatedRatio, Bool.false_eq_true, ↓reduceIte]
    ring
  bridge c hc := by
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    have h1 : (1 / 128 : ℝ) + c ≠ 0 := by linarith
    have h2 : (255 / 128 : ℝ) + c ≠ 0 := by linarith
    have hc0 : c ≠ 0 := hc.ne'
    have heq :
        1 / c * ((1 / 256 : ℝ) * (c / (1 / 128 + c)) + (255 / 256 : ℝ) * (c / (255 / 128 + c))) =
        (1 / 2 : ℝ) * ((1 / 128) / (1 / 128 + c)) + (1 / 2 : ℝ) * ((255 / 128) / (255 / 128 + c)) := by
      field_simp
      ring
    exact le_of_eq heq

/-- Positive side on the duplicated 2-draw chain: exponent `1` (`upperBet ... 1`) IS a valid `EValue`. -/
theorem upperBet_one_duplicated_valid :
    EValue duplicatedMu (upperBet duplicatedQ duplicatedP 1 (1 / 64) 1) :=
  upperBet_one_valid duplicatedMarginalSample one_pos ⟨by norm_num, by norm_num⟩

/-- **Concrete `n = 2` dependent-chain refutation (`upperBet_two_duplicated_fails`):**
On `duplicatedMu` (satisfying `MarginalSample` with exact target marginal and frozen
reference), raising the exponent from `1` to `2` strictly violates `EValue`:
both the Bochner integral and `ENNReal` Lebesgue integral exceed `1` (the single atom
`(false, false)` already contributes `(1/512) * (274625/512) = 274625/262144 > 1`).
Refutes exponent `2` on this duplicated-draw example, showing that `MarginalSample` alone
provides no general exponent-inflation guarantee (no specific ESS estimator is analyzed here). -/
theorem upperBet_two_duplicated_fails :
    1 < ∫ ω, upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 ω ∂duplicatedMu ∧
    1 < ∫⁻ ω, ENNReal.ofReal (upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 ω) ∂duplicatedMu ∧
    ¬ EValue duplicatedMu (upperBet duplicatedQ duplicatedP 2 (1 / 64) 1) := by
  have hnn : ∀ ω, 0 ≤ upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 ω := fun ω => by
    have ha : (1 / 64 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hc : 0 < (1 / 64 : ℝ) * 1 * duplicatedQ.n / 2 := by
      simp [duplicatedQ]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => ha.1.le.trans (qFactor_bounds ha hc (duplicatedQ.nonneg i ω)).1)
      (le_ciInf fun _ => (exp_pos _).le)
  have h00 : upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 (false, false) = 274625 / 512 := by
    unfold upperBet chainBet qFactor pGain
    dsimp only
    rw [ciInf_unique]
    change (∏ _ : Fin 1, (1 - (1 - 1 / 64 : ℝ) *
        (duplicatedRatio false / (duplicatedRatio false + 1 / 64 * 1 * (1 : ℕ) / 2)))) *
      Real.exp ((2 : ℝ) / (2 : ℕ) * ∑ _ : Fin 2,
        Real.log (1 + (1 / (1 / 64 : ℝ) - 1) *
          (1 / 64 * 1 * (1 : ℕ) / 2 / (duplicatedRatio false + 1 / 64 * 1 * (1 : ℕ) / 2)))) =
      274625 / 512
    simp only [Fin.prod_univ_one, Fin.sum_univ_two, duplicatedRatio, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat]
    have hq : 1 - (1 - 1 / 64 : ℝ) * (1 / 128 / (1 / 128 + 1 / 64 * 1 * 1 / 2)) = 65 / 128 := by
      norm_num
    have hp : 1 + (1 / (1 / 64 : ℝ) - 1) * (1 / 64 * 1 * 1 / 2 / (1 / 128 + 1 / 64 * 1 * 1 / 2)) =
        65 / 2 := by
      norm_num
    rw [hq, hp, show (2 : ℝ) / 2 * (Real.log (65 / 2) + Real.log (65 / 2)) =
        Real.log ((65 / 2 : ℝ) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have hgt : 1 < ∫ ω, upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 ω ∂duplicatedMu := by
    rw [integral_duplicatedMu]
    have hft := hnn (false, true)
    have htf := hnn (true, false)
    have htt := hnn (true, true)
    linarith [h00]
  have hlint : 1 < ∫⁻ ω, ENNReal.ofReal (upperBet duplicatedQ duplicatedP 2 (1 / 64) 1 ω) ∂duplicatedMu := by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hgt
  refine ⟨hgt, hlint, fun heval => ?_⟩
  linarith [heval.expectation]

end DuplicatedChainRefutation

/-! ## 2. Held-Out / Frozen-Reference Soundness & Same-Chain Cross-Fit Counterexample -/

section FrozenReference

/-- Any conditional `GivenFit` e-value integrates to an **unconditional** `EValue μ E`
(whenever `E` is nonnegative and measurable). This decouples fold-specific fits so
e-values conditioned on different folds can be averaged via `EValue.average`. -/
theorem givenFit_eValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Measure Ω → Prop} (fit : GivenFit μ H) {E : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ E ω) (hm : Measurable E)
    (hv : ∀ ν : Measure Ω, IsProbabilityMeasure ν → H ν → EValue ν E) :
    EValue μ E := by
  obtain ⟨K, hK, hbind, h⟩ := fit
  have hlint : (∫⁻ ω, ENNReal.ofReal (E ω) ∂μ) ≤ 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (E ω) ∂(μ.bind K) := by rw [hbind]
      _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (E ω) ∂(K x) ∂μ :=
          Measure.lintegral_bind hK (ENNReal.measurable_ofReal.comp hm).aemeasurable
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with x hx
          have hev := hv (K x) hx.1 hx.2
          rw [← ofReal_integral_eq_lintegral_ofReal hev.integrable (ae_of_all _ hnn)]
          exact ENNReal.ofReal_le_one.mpr hev.expectation
      _ = 1 := by simp
  have hint : Integrable E μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖E ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.one_lt_top
  refine ⟨hnn, hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, E ω ∂μ) ≤ 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact hlint
  exact ENNReal.ofReal_le_one.mp hof

/-- **Constructive frozen-reference theorem via Fubini (`pilotFrozen_from_prod_evalue`):**
When the reference density `q`, bridge scale `c`, and tilts `a` are frozen on an independent
pilot/warmup space `Ω_pilot` (law `μ_pilot`) separate from the production space `Ω_prod`
(law `μ_prod`), conditional `EValue μ_prod (fun y => E (p, y))` for every pilot realization
`p` lifts unconditionally to `EValue (μ_pilot.prod μ_prod) E`. -/
theorem pilotFrozen_from_prod_evalue
    {Ω_pilot Ω_prod : Type*} [MeasurableSpace Ω_pilot] [MeasurableSpace Ω_prod]
    {μ_pilot : Measure Ω_pilot} {μ_prod : Measure Ω_prod}
    [IsProbabilityMeasure μ_pilot] [IsProbabilityMeasure μ_prod]
    {E : Ω_pilot × Ω_prod → ℝ}
    (hnn : ∀ ω, 0 ≤ E ω) (hm : Measurable E)
    (hcond : ∀ p : Ω_pilot, EValue μ_prod (fun y => E (p, y))) :
    EValue (μ_pilot.prod μ_prod) E := by
  have hlint : (∫⁻ ω, ENNReal.ofReal (E ω) ∂(μ_pilot.prod μ_prod)) ≤ 1 := by
    rw [MeasureTheory.lintegral_prod (fun ω => ENNReal.ofReal (E ω))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    calc ∫⁻ p, ∫⁻ y, ENNReal.ofReal (E (p, y)) ∂μ_prod ∂μ_pilot
        ≤ ∫⁻ _ : Ω_pilot, (1 : ℝ≥0∞) ∂μ_pilot := by
          refine lintegral_mono fun p => ?_
          have hev := hcond p
          rw [← ofReal_integral_eq_lintegral_ofReal hev.integrable (ae_of_all _ fun y => hnn (p, y))]
          exact ENNReal.ofReal_le_one.mpr hev.expectation
      _ = 1 := by simp
  have hint : Integrable E (μ_pilot.prod μ_prod) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖E ω‖ₑ ∂(μ_pilot.prod μ_prod)) =
        ∫⁻ ω, ENNReal.ofReal (E ω) ∂(μ_pilot.prod μ_prod) :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.one_lt_top
  refine ⟨hnn, hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, E ω ∂(μ_pilot.prod μ_prod)) ≤ 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact hlint
  exact ENNReal.ofReal_le_one.mp hof

/-- **Constructive cross-chain split cross-fitting (`splitChainCrossFit_from_prod_evalue`):**
When two disjoint chain folds (`Ω_A`, `Ω_B`) are mutually independent (with independent
reference noise `Ω_UA`, `Ω_UB`), Fold 1 fits on `Ω_A` and scores `Ω_B × Ω_UB`, while Fold 2
fits on `Ω_B` and scores `Ω_A × Ω_UA`. Provided each fold's score is conditionally a valid
`EValue` on its held-out fold (`hcond₁`, `hcond₂`), averaging `(E₁ + E₂) / 2` yields an
unconditional `EValue`. -/
theorem splitChainCrossFit_from_prod_evalue
    {Ω_A Ω_B Ω_UA Ω_UB : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_B]
    [MeasurableSpace Ω_UA] [MeasurableSpace Ω_UB]
    {μ_A : Measure Ω_A} {μ_B : Measure Ω_B}
    {μ_UA : Measure Ω_UA} {μ_UB : Measure Ω_UB}
    [IsProbabilityMeasure μ_A] [IsProbabilityMeasure μ_B]
    [IsProbabilityMeasure μ_UA] [IsProbabilityMeasure μ_UB]
    {E₁ : Ω_A × (Ω_B × Ω_UB) → ℝ}
    {E₂ : Ω_B × (Ω_A × Ω_UA) → ℝ}
    (hnn₁ : ∀ x, 0 ≤ E₁ x) (hm₁ : Measurable E₁)
    (hcond₁ : ∀ a : Ω_A, EValue (μ_B.prod μ_UB) (fun bu => E₁ (a, bu)))
    (hnn₂ : ∀ x, 0 ≤ E₂ x) (hm₂ : Measurable E₂)
    (hcond₂ : ∀ b : Ω_B, EValue (μ_A.prod μ_UA) (fun au => E₂ (b, au))) :
    let μ := (μ_A.prod μ_B).prod (μ_UA.prod μ_UB)
    let E : (Ω_A × Ω_B) × (Ω_UA × Ω_UB) → ℝ :=
      fun ω => (E₁ (ω.1.1, (ω.1.2, ω.2.2)) + E₂ (ω.1.2, (ω.1.1, ω.2.1))) / 2
    EValue μ E := by
  intro μ E
  let π₁ : (Ω_A × Ω_B) × (Ω_UA × Ω_UB) → Ω_A × (Ω_B × Ω_UB) :=
    fun ω => (ω.1.1, (ω.1.2, ω.2.2))
  let π₂ : (Ω_A × Ω_B) × (Ω_UA × Ω_UB) → Ω_B × (Ω_A × Ω_UA) :=
    fun ω => (ω.1.2, (ω.1.1, ω.2.1))
  have hπ₁_meas : Measurable π₁ := by unfold π₁; fun_prop
  have hπ₂_meas : Measurable π₂ := by unfold π₂; fun_prop
  have hev₁ : EValue μ (fun ω => E₁ (π₁ ω)) := by
    have hnn : ∀ ω, 0 ≤ E₁ (π₁ ω) := fun ω => hnn₁ (π₁ ω)
    have hm : Measurable (fun ω => E₁ (π₁ ω)) := hm₁.comp hπ₁_meas
    have hlint : (∫⁻ ω, ENNReal.ofReal (E₁ (π₁ ω)) ∂μ) ≤ 1 := by
      rw [MeasureTheory.lintegral_prod (fun ω => ENNReal.ofReal (E₁ (π₁ ω)))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      have hinner : ∀ ab : Ω_A × Ω_B,
          (∫⁻ u : Ω_UA × Ω_UB, ENNReal.ofReal (E₁ (ab.1, (ab.2, u.2))) ∂(μ_UA.prod μ_UB)) =
          ∫⁻ uB : Ω_UB, ENNReal.ofReal (E₁ (ab.1, (ab.2, uB))) ∂μ_UB := fun ab => by
        have hm_u : Measurable (fun u : Ω_UA × Ω_UB => ENNReal.ofReal (E₁ (ab.1, (ab.2, u.2)))) :=
          ENNReal.measurable_ofReal.comp (hm₁.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
        rw [MeasureTheory.lintegral_prod (fun u : Ω_UA × Ω_UB => ENNReal.ofReal (E₁ (ab.1, (ab.2, u.2))))
          hm_u.aemeasurable]
        simp [lintegral_const]
      simp_rw [π₁, hinner]
      have hm_ab : Measurable (fun ab : Ω_A × Ω_B =>
          ∫⁻ uB : Ω_UB, ENNReal.ofReal (E₁ (ab.1, (ab.2, uB))) ∂μ_UB) := by
        have hm3 : Measurable (fun p : (Ω_A × Ω_B) × Ω_UB =>
            ENNReal.ofReal (E₁ (p.1.1, (p.1.2, p.2)))) :=
          ENNReal.measurable_ofReal.comp (hm₁.comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        exact hm3.lintegral_prod_right'
      rw [MeasureTheory.lintegral_prod
        (fun ab : Ω_A × Ω_B => ∫⁻ uB : Ω_UB, ENNReal.ofReal (E₁ (ab.1, (ab.2, uB))) ∂μ_UB)
        hm_ab.aemeasurable]
      calc ∫⁻ a, ∫⁻ b, ∫⁻ uB, ENNReal.ofReal (E₁ (a, (b, uB))) ∂μ_UB ∂μ_B ∂μ_A
          = ∫⁻ a, ∫⁻ bu : Ω_B × Ω_UB, ENNReal.ofReal (E₁ (a, bu)) ∂(μ_B.prod μ_UB) ∂μ_A := by
            refine lintegral_congr fun a => ?_
            have hma : Measurable (fun bu : Ω_B × Ω_UB => ENNReal.ofReal (E₁ (a, bu))) :=
              ENNReal.measurable_ofReal.comp (hm₁.comp (measurable_const.prodMk measurable_id))
            exact (MeasureTheory.lintegral_prod (fun bu => ENNReal.ofReal (E₁ (a, bu)))
              hma.aemeasurable).symm
        _ ≤ ∫⁻ _ : Ω_A, (1 : ℝ≥0∞) ∂μ_A := by
            refine lintegral_mono fun a => ?_
            have hev := hcond₁ a
            rw [← ofReal_integral_eq_lintegral_ofReal hev.integrable
              (ae_of_all _ fun bu => hnn₁ (a, bu))]
            exact ENNReal.ofReal_le_one.mpr hev.expectation
        _ = 1 := by simp
    have hint : Integrable (fun ω => E₁ (π₁ ω)) μ := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ ω, ‖E₁ (π₁ ω)‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (E₁ (π₁ ω)) ∂μ :=
        lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
      rw [heq]
      exact lt_of_le_of_lt hlint ENNReal.one_lt_top
    refine ⟨hnn, hint, ?_⟩
    have hof : ENNReal.ofReal (∫ ω, E₁ (π₁ ω) ∂μ) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
      exact hlint
    exact ENNReal.ofReal_le_one.mp hof
  have hev₂ : EValue μ (fun ω => E₂ (π₂ ω)) := by
    have hnn : ∀ ω, 0 ≤ E₂ (π₂ ω) := fun ω => hnn₂ (π₂ ω)
    have hm : Measurable (fun ω => E₂ (π₂ ω)) := hm₂.comp hπ₂_meas
    have hlint : (∫⁻ ω, ENNReal.ofReal (E₂ (π₂ ω)) ∂μ) ≤ 1 := by
      rw [MeasureTheory.lintegral_prod (fun ω => ENNReal.ofReal (E₂ (π₂ ω)))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      have hinner : ∀ ab : Ω_A × Ω_B,
          (∫⁻ u : Ω_UA × Ω_UB, ENNReal.ofReal (E₂ (ab.2, (ab.1, u.1))) ∂(μ_UA.prod μ_UB)) =
          ∫⁻ uA : Ω_UA, ENNReal.ofReal (E₂ (ab.2, (ab.1, uA))) ∂μ_UA := fun ab => by
        have hm_u : Measurable (fun u : Ω_UA × Ω_UB => ENNReal.ofReal (E₂ (ab.2, (ab.1, u.1)))) :=
          ENNReal.measurable_ofReal.comp (hm₂.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
        rw [MeasureTheory.lintegral_prod (fun u : Ω_UA × Ω_UB => ENNReal.ofReal (E₂ (ab.2, (ab.1, u.1))))
          hm_u.aemeasurable]
        simp [lintegral_const]
      simp_rw [π₂, hinner]
      have hm_ab : Measurable (fun ab : Ω_A × Ω_B =>
          ∫⁻ uA : Ω_UA, ENNReal.ofReal (E₂ (ab.2, (ab.1, uA))) ∂μ_UA) := by
        have hm3 : Measurable (fun p : (Ω_A × Ω_B) × Ω_UA =>
            ENNReal.ofReal (E₂ (p.1.2, (p.1.1, p.2)))) :=
          ENNReal.measurable_ofReal.comp (hm₂.comp
            ((measurable_snd.comp measurable_fst).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        exact hm3.lintegral_prod_right'
      rw [MeasureTheory.lintegral_prod_symm
        (fun ab : Ω_A × Ω_B => ∫⁻ uA : Ω_UA, ENNReal.ofReal (E₂ (ab.2, (ab.1, uA))) ∂μ_UA)
        hm_ab.aemeasurable]
      calc ∫⁻ b, ∫⁻ a, ∫⁻ uA, ENNReal.ofReal (E₂ (b, (a, uA))) ∂μ_UA ∂μ_A ∂μ_B
          = ∫⁻ b, ∫⁻ au : Ω_A × Ω_UA, ENNReal.ofReal (E₂ (b, au)) ∂(μ_A.prod μ_UA) ∂μ_B := by
            refine lintegral_congr fun b => ?_
            have hmb : Measurable (fun au : Ω_A × Ω_UA => ENNReal.ofReal (E₂ (b, au))) :=
              ENNReal.measurable_ofReal.comp (hm₂.comp (measurable_const.prodMk measurable_id))
            exact (MeasureTheory.lintegral_prod (fun au => ENNReal.ofReal (E₂ (b, au)))
              hmb.aemeasurable).symm
        _ ≤ ∫⁻ _ : Ω_B, (1 : ℝ≥0∞) ∂μ_B := by
            refine lintegral_mono fun b => ?_
            have hev := hcond₂ b
            rw [← ofReal_integral_eq_lintegral_ofReal hev.integrable
              (ae_of_all _ fun au => hnn₂ (b, au))]
            exact ENNReal.ofReal_le_one.mpr hev.expectation
        _ = 1 := by simp
    have hint : Integrable (fun ω => E₂ (π₂ ω)) μ := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ ω, ‖E₂ (π₂ ω)‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (E₂ (π₂ ω)) ∂μ :=
        lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
      rw [heq]
      exact lt_of_le_of_lt hlint ENNReal.one_lt_top
    refine ⟨hnn, hint, ?_⟩
    have hof : ENNReal.ofReal (∫ ω, E₂ (π₂ ω) ∂μ) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
      exact hlint
    exact ENNReal.ofReal_le_one.mp hof
  have havg := EValue.average (ι := Fin 2)
    (E := fun i ω => if i = 0 then E₁ (π₁ ω) else E₂ (π₂ ω)) (fun i => by
      fin_cases i
      · simpa using hev₁
      · simpa using hev₂)
  simpa [E, Fin.sum_univ_two] using havg

/-- Importance ratio `p(y) / q_x(y)` for target `p = Uniform(Bool)` (`Z = 1`) and
fitted reference `q_x` placing mass `9/10` on the fitted state `x` and `1/10` on `!x`.
For every fixed `x`, `q_x` is a normalized full-support density satisfying the exact
bridge identity `Z / c * E_p[c / (r + c)] = E_{q_x}[r / (r + c)]`. -/
def crossfitRatio (x y : Bool) : ℝ := if x = y then 5 / 9 else 5

private lemma crossfitRatio_nonneg (x y : Bool) : 0 ≤ crossfitRatio x y := by
  unfold crossfitRatio; split_ifs <;> norm_num

/-- Joint law of `(x, y)` under same-chain cross-fitting on a dependent chain:
`x ~ Uniform(Bool)` (exact stationary target `p`), and `y ~ q_x` (reference fitted to `x`,
with `P(y = x | x) = 9/10`, `P(y ≠ x | x) = 1/10`). -/
def crossfitMu : Measure (Bool × Bool) :=
  ENNReal.ofReal (9 / 20) • Measure.dirac (false, false) +
  ENNReal.ofReal (1 / 20) • Measure.dirac (false, true) +
  ENNReal.ofReal (1 / 20) • Measure.dirac (true, false) +
  ENNReal.ofReal (9 / 20) • Measure.dirac (true, true)

instance : IsProbabilityMeasure crossfitMu := by
  constructor
  simp only [crossfitMu, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_crossfitMu (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂crossfitMu =
      (9 / 20 : ℝ) * f (false, false) + (1 / 20 : ℝ) * f (false, true) +
      (1 / 20 : ℝ) * f (true, false) + (9 / 20 : ℝ) * f (true, true) := by
  unfold crossfitMu
  have h1 := integrable_smul_dirac_pt (9 / 20) (false, false) f
  have h2 := integrable_smul_dirac_pt (1 / 20) (false, true) f
  have h3 := integrable_smul_dirac_pt (1 / 20) (true, false) f
  have h4 := integrable_smul_dirac_pt (9 / 20) (true, true) f
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2,
    integral_smul_dirac_pt _ (by norm_num), integral_smul_dirac_pt _ (by norm_num),
    integral_smul_dirac_pt _ (by norm_num), integral_smul_dirac_pt _ (by norm_num)]

/-- Genuine reference draw `y ~ q_x` evaluated at `r_x(y) = p(y) / q_x(y)`. -/
def crossfitQ : Ratios (Bool × Bool) where
  n := 1
  pos := one_pos
  r _ ω := crossfitRatio ω.1 ω.2
  nonneg _ ω := crossfitRatio_nonneg ω.1 ω.2
  meas _ := by fun_prop

/-- Same-chain test draw `x₂ = x` evaluated under the in-sample reference `q_x` (`r_x(x) = 5/9`). -/
def crossfitP : Unit → Ratios (Bool × Bool) := fun _ =>
  { n := 1
    pos := one_pos
    r _ ω := crossfitRatio ω.1 ω.1
    nonneg _ ω := crossfitRatio_nonneg ω.1 ω.1
    meas _ := by fun_prop }

/-- **Same-chain cross-fit reference bias counterexample (`crossfit_reference_bias_counterexample`):**
Even at exponent `n = 1` with exact target marginal `x ~ p = Uniform(Bool)` and an exact
full-support normalized reference family `q_x`, fitting `q_x` on the same dependent chain
violates `MarginalSample.bridge` (at `c = 1/2`, `(Z / c) * B(c) = 18 / 19 > 118 / 209 = A(c)`,
even though `crossfitP.r` is identically `5 / 9` and hence trivially independent of `crossfitQ.r`)
and strictly violates `EValue`:
`E[upperBet crossfitQ crossfitP 1 (1/2) 1] = 4200 / 3971 > 1` (≈ `1.058`). -/
theorem crossfit_reference_bias_counterexample :
    (∫ ω, upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω ∂crossfitMu) = 4200 / 3971 ∧
    1 < ∫⁻ ω, ENNReal.ofReal (upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω) ∂crossfitMu ∧
    ¬ EValue crossfitMu (upperBet crossfitQ crossfitP 1 (1 / 2) 1) := by
  have hval : ∀ ω : Bool × Bool,
      upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω =
        qFactor (1 / 2) (1 / 2) (crossfitRatio ω.1 ω.2) * (28 / 19) := fun ω => by
    unfold upperBet chainBet qFactor pGain
    dsimp only
    rw [ciInf_unique]
    change (∏ _ : Fin 1, (1 - (1 - 1 / 2 : ℝ) *
        (crossfitRatio ω.1 ω.2 / (crossfitRatio ω.1 ω.2 + 1 / 2 * 1 * (1 : ℕ) / 1)))) *
      Real.exp ((1 : ℝ) / (1 : ℕ) * ∑ _ : Fin 1,
        Real.log (1 + (1 / (1 / 2 : ℝ) - 1) *
          (1 / 2 * 1 * (1 : ℕ) / 1 / (crossfitRatio ω.1 ω.1 + 1 / 2 * 1 * (1 : ℕ) / 1)))) = _
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, crossfitRatio, ↓reduceIte,
      Nat.cast_one, div_one, one_mul, mul_one]
    have hp : 1 + (1 / (1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) / (5 / 9 + 1 / 2)) = 28 / 19 := by norm_num
    rw [hp, Real.exp_log (by norm_num)]
  have hexact : (∫ ω, upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω ∂crossfitMu) = 4200 / 3971 := by
    rw [integral_crossfitMu]
    simp only [hval, qFactor, crossfitRatio]
    norm_num
  have hnn : ∀ ω, 0 ≤ upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω := fun ω => by
    rw [hval ω]
    have ha : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact mul_nonneg (ha.1.le.trans (qFactor_bounds ha (by norm_num) (crossfitRatio_nonneg _ _)).1)
      (by norm_num)
  have hlint : 1 < ∫⁻ ω, ENNReal.ofReal (upperBet crossfitQ crossfitP 1 (1 / 2) 1 ω) ∂crossfitMu := by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn), hexact,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨hexact, hlint, fun hev => ?_⟩
  linarith [hev.expectation, hexact]

/-- Bernoulli(9/10) match indicator generating `y ~ q_{x_pilot}` independently of `x_prod`. -/
def bern90Mu : Measure Bool :=
  ENNReal.ofReal (1 / 10) • Measure.dirac false + ENNReal.ofReal (9 / 10) • Measure.dirac true

instance : IsProbabilityMeasure bern90Mu := by
  constructor
  simp only [bern90Mu, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Production space `(u_match, x_prod)` with `u_match ~ Bernoulli(9/10)` independent of `x_prod ~ p`. -/
def frozenProdMu : Measure (Bool × Bool) := bern90Mu.prod duplicatedMuQ

instance : IsProbabilityMeasure frozenProdMu := by
  unfold frozenProdMu; infer_instance

/-- Joint pilot × production space: independent pilot draw `x_pilot ~ p` freezes `q_{x_pilot}`. -/
def frozenRefMu : Measure (Bool × (Bool × Bool)) := duplicatedMuQ.prod frozenProdMu

instance : IsProbabilityMeasure frozenRefMu := by
  unfold frozenRefMu; infer_instance

/-- Reference draw from frozen `q_{x_pilot}` (independent of production chain state `x_prod`). -/
def frozenRefQ : Ratios (Bool × (Bool × Bool)) where
  n := 1
  pos := one_pos
  r _ ω := crossfitRatio ω.1 (if ω.2.1 then ω.1 else !ω.1)
  nonneg _ ω := crossfitRatio_nonneg _ _
  meas _ := by fun_prop

/-- Production chain draw `x_prod ~ p` evaluated against the frozen pilot reference `q_{x_pilot}`. -/
def frozenRefP : Unit → Ratios (Bool × (Bool × Bool)) := fun _ =>
  { n := 1
    pos := one_pos
    r _ ω := crossfitRatio ω.1 ω.2.2
    nonneg _ ω := crossfitRatio_nonneg _ _
    meas _ := by fun_prop }

private lemma integral_bern90Mu (f : Bool → ℝ) :
    ∫ b, f b ∂bern90Mu = (1 / 10 : ℝ) * f false + (9 / 10 : ℝ) * f true := by
  unfold bern90Mu
  rw [integral_add_measure (integrable_smul_dirac_pt _ _ f) (integrable_smul_dirac_pt _ _ f),
    integral_smul_dirac_pt _ (by norm_num), integral_smul_dirac_pt _ (by norm_num)]

private lemma integral_frozenProdMu (f : Bool × Bool → ℝ) :
    ∫ y, f y ∂frozenProdMu =
      (1 / 20 : ℝ) * f (false, false) + (1 / 20 : ℝ) * f (false, true) +
      (9 / 20 : ℝ) * f (true, false) + (9 / 20 : ℝ) * f (true, true) := by
  unfold frozenProdMu
  rw [integral_prod f Integrable.of_finite]
  simp only [integral_bern90Mu, integral_duplicatedMuQ]
  ring

/-- Helper: fix the pilot coordinate `p` in `Ratios (Ω_pilot × Ω_prod)`. -/
def Ratios.slicePilot {Ω_pilot Ω_prod : Type*}
    [MeasurableSpace Ω_pilot] [MeasurableSpace Ω_prod]
    (R : Ratios (Ω_pilot × Ω_prod)) (p : Ω_pilot) : Ratios Ω_prod where
  n := R.n
  pos := R.pos
  r i y := R.r i (p, y)
  nonneg i y := R.nonneg i (p, y)
  meas i := (R.meas i).comp (measurable_const.prodMk measurable_id)

/-- **Positive counterpart to `crossfit_reference_bias_counterexample` (`frozen_reference_valid`):**
Using the exact same target `p = Uniform(Bool)` and reference family `q_x` as above,
freezing `q_{x_pilot}` on an independent pilot draw restores `MarginalSample` conditionally
for every `x_pilot`, so `pilotFrozen_from_prod_evalue` certifies an unconditional `EValue`! -/
theorem frozen_reference_valid :
    EValue frozenRefMu (upperBet frozenRefQ frozenRefP 1 (1 / 2) 1) := by
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine pilotFrozen_from_prod_evalue (μ_pilot := duplicatedMuQ) (μ_prod := frozenProdMu) ?_ ?_ ?_
  · intro ω
    have hc : 0 < (1 / 2 : ℝ) * 1 * frozenRefQ.n / 1 := by simp [frozenRefQ]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => ha.1.le.trans (qFactor_bounds ha hc (frozenRefQ.nonneg i ω)).1)
      (le_ciInf fun _ => (exp_pos _).le)
  · exact upperBet_measurable _ _ _ _ _
  · intro x_pilot
    have hslice : (fun y => upperBet frozenRefQ frozenRefP 1 (1 / 2) 1 (x_pilot, y)) =
        upperBet (frozenRefQ.slicePilot x_pilot) (fun k => (frozenRefP k).slicePilot x_pilot)
          1 (1 / 2) 1 := by
      funext y
      unfold upperBet chainBet Ratios.slicePilot
      rfl
    rw [hslice]
    have hs : MarginalSample frozenProdMu (frozenRefQ.slicePilot x_pilot)
        (fun k => (frozenRefP k).slicePilot x_pilot) 1 :=
      { qIndep := by
          change iIndepFun (fun (_ : Fin 1) (y : Bool × Bool) =>
            crossfitRatio x_pilot (if y.1 then x_pilot else !x_pilot)) frozenProdMu
          exact iIndepFun.of_subsingleton
        separate := fun _ _ =>
          (indepFun_fst_snd_prod bern90Mu duplicatedMuQ).comp
            (show Measurable (fun (u : Bool) (_ : Fin 1) =>
              crossfitRatio x_pilot (if u then x_pilot else !x_pilot)) by fun_prop)
            (show Measurable (fun x : Bool => crossfitRatio x_pilot x) by fun_prop)
        w := fun _ => 1
        nonneg := fun _ => zero_le_one
        total := by simp
        A := fun c => (9 / 10 : ℝ) * ((5 / 9) / (5 / 9 + c)) + (1 / 10 : ℝ) * (5 / (5 + c))
        B := fun _ c => (1 / 2 : ℝ) * (c / (5 / 9 + c)) + (1 / 2 : ℝ) * (c / (5 + c))
        qMean := fun c _ _ => by
          change ∫ y : Bool × Bool,
            crossfitRatio x_pilot (if y.1 then x_pilot else !x_pilot) /
              (crossfitRatio x_pilot (if y.1 then x_pilot else !x_pilot) + c) ∂frozenProdMu = _
          rw [integral_frozenProdMu]
          cases x_pilot <;> simp [crossfitRatio] <;> ring
        pMean := fun c _ _ _ => by
          change ∫ y : Bool × Bool, c / (crossfitRatio x_pilot y.2 + c) ∂frozenProdMu = _
          rw [integral_frozenProdMu]
          cases x_pilot <;> simp [crossfitRatio] <;> ring
        bridge := fun c hc => by
          simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
          have h1 : (5 / 9 : ℝ) + c ≠ 0 := by linarith
          have h2 : (5 : ℝ) + c ≠ 0 := by linarith
          have hc0 : c ≠ 0 := hc.ne'
          exact le_of_eq (by field_simp; ring) }
    exact upperBet_one_valid hs one_pos ha

end FrozenReference

/-! ## 3. Multi-Chain Independent Product E-Values for Arbitrarily Autocorrelated Chains -/

section MultiChainProduct

/-! ### 3A. Product of `K` Mutually Independent Per-Chain Experiments -/

section PerChainExperiments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Product of mutually independent `EValue`s (`EValue.prod_indep`):**
If `E : ι → Ω → ℝ` are mutually independent measurable `EValue`s, their pointwise product
`∏ i, E i ω` is an `EValue` (even if some factors have zero expectation). -/
theorem EValue.prod_indep {ι : Type*} [Fintype ι] {E : ι → Ω → ℝ}
    (hind : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hev : ∀ i, EValue μ (E i)) :
    EValue μ (fun ω => ∏ i, E i ω) := by
  have hnn : ∀ ω, 0 ≤ ∏ i, E i ω := fun ω => Finset.prod_nonneg fun i _ => (hev i).nonneg ω
  have hmeas_prod : Measurable (fun ω => ∏ i, E i ω) :=
    Finset.measurable_fun_prod Finset.univ fun i _ => hmeas i
  have hof_ind : iIndepFun (fun i ω => ENNReal.ofReal (E i ω)) μ :=
    hind.comp (fun _ => ENNReal.ofReal) (fun _ => ENNReal.measurable_ofReal)
  have hlint : (∫⁻ ω, ENNReal.ofReal (∏ i, E i ω) ∂μ) ≤ 1 := by
    have hcongr : (fun ω => ENNReal.ofReal (∏ i, E i ω)) =
        fun ω => ∏ i, ENNReal.ofReal (E i ω) := by
      funext ω
      exact ENNReal.ofReal_prod_of_nonneg fun i _ => (hev i).nonneg ω
    rw [hcongr, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hof_ind
      fun i => ENNReal.measurable_ofReal.comp (hmeas i)]
    calc ∏ i, ∫⁻ ω, ENNReal.ofReal (E i ω) ∂μ
        ≤ ∏ _i : ι, (1 : ℝ≥0∞) := Finset.prod_le_prod fun i _ => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hev i).integrable
            (ae_of_all _ (hev i).nonneg)]
          exact ENNReal.ofReal_le_one.mpr (hev i).expectation
      _ = 1 := by simp
  have hint : Integrable (fun ω => ∏ i, E i ω) μ := by
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖∏ i, E i ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (∏ i, E i ω) ∂μ :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn ω)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.one_lt_top
  refine ⟨hnn, hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, ∏ i, E i ω ∂μ) ≤ 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact hlint
  exact ENNReal.ofReal_le_one.mp hof

/-- **Multi-chain product `EValue` for `K` mutually independent chain experiments
(`upperBet_indep_chains_product_evalue`):**
Given `K` mutually independent experiments `k : Fin K` — each with frozen reference `Q k`
and arbitrarily autocorrelated chains `P k : κ k → Ratios Ω` satisfying `MarginalSample`
at exponent `1` (including `min`-aggregation inside each `upperBet`, so even unmixed
heterogeneous sub-basins are allowed!) — the product
`∏ k : Fin K, upperBet (Q k) (P k) 1 a Z` is a valid `EValue μ`. -/
theorem upperBet_indep_chains_product_evalue {K : ℕ}
    {κ : Fin K → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {Q : Fin K → Ratios Ω} {P : ∀ k, κ k → Ratios Ω} {Z a : ℝ}
    (hs : ∀ k, MarginalSample μ (Q k) (P k) Z)
    (hind : iIndepFun (fun k ω => upperBet (Q k) (P k) 1 a Z ω) μ)
    (hZ : 0 < Z) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    EValue μ (fun ω => ∏ k : Fin K, upperBet (Q k) (P k) 1 a Z ω) :=
  EValue.prod_indep hind
    (fun k => upperBet_measurable (Q k) (P k) 1 a Z)
    (fun k => upperBet_one_valid (hs k) hZ ha)

/-- Tilt-averaged product across `K` mutually independent chain experiments
(`(∑ j, ∏ k, upperBet (Q k) (P k) 1 (tilt j) Z) / |J|`). -/
def upperTestProdChains {K : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {κ : Fin K → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (Q : Fin K → Ratios Ω) (P : ∀ k, κ k → Ratios Ω) (tilt : J → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, ∏ k : Fin K, upperBet (Q k) (P k) 1 (tilt j) Z ω) / Fintype.card J

/-- Averaging `∏ k : Fin K, upperBet (Q k) (P k) 1 (tilt j) Z` over a fixed tilt schedule
`tilt : J → ℝ` is an `EValue μ` (no independence required across tilts `j`). -/
theorem upperTest_indep_chains_product_evalue {K : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {κ : Fin K → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {Q : Fin K → Ratios Ω} {P : ∀ k, κ k → Ratios Ω} {Z : ℝ} {tilt : J → ℝ}
    (hs : ∀ k, MarginalSample μ (Q k) (P k) Z)
    (hind : ∀ j, iIndepFun (fun k ω => upperBet (Q k) (P k) 1 (tilt j) Z ω) μ)
    (hZ : 0 < Z) (ha : ∀ j, tilt j ∈ Set.Ioo (0 : ℝ) 1) :
    EValue μ (upperTestProdChains Q P tilt Z) :=
  EValue.average fun j => upperBet_indep_chains_product_evalue hs (hind j) hZ (ha j)

/-- Product of `K` mutually independent per-chain tilt-averaged tests
`∏ k : Fin K, upperTest (Q k) (P k) 1 tilt Z` is also an `EValue μ`. -/
theorem prod_upperTest_indep_chains_evalue {K : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {κ : Fin K → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {Q : Fin K → Ratios Ω} {P : ∀ k, κ k → Ratios Ω} {Z : ℝ} {tilt : J → ℝ}
    (hs : ∀ k, MarginalSample μ (Q k) (P k) Z)
    (hind : iIndepFun (fun k ω => upperTest (Q k) (P k) 1 tilt Z ω) μ)
    (hZ : 0 < Z) (ha : ∀ j, tilt j ∈ Set.Ioo (0 : ℝ) 1) :
    EValue μ (fun ω => ∏ k : Fin K, upperTest (Q k) (P k) 1 tilt Z ω) :=
  EValue.prod_indep hind
    (fun k => (Finset.measurable_fun_sum Finset.univ
      (f := fun j => upperBet (Q k) (P k) 1 (tilt j) Z) fun j _ =>
        upperBet_measurable (Q k) (P k) 1 (tilt j) Z).div_const _)
    (fun k => EValue.average fun j => upperBet_one_valid (hs k) hZ (ha j))

end PerChainExperiments

/-! ### 3B. Shared-Reference `K`-Chain Product E-Value & Explicit Burn-In Bias Budget `η` -/

section SharedRefIndepChains

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]

/-- Cross-chain product upper bet across `K = Fintype.card κ` mutually independent chains
sharing one reference sample `Q`, at common bridge scale `c = a * Z * Q.n / K`.
Within each chain, exponent is `1` (allowing arbitrary within-chain autocorrelation). -/
def upperBetIndepChains (Q : Ratios Ω) (P : κ → Ratios Ω) (a Z : ℝ) (ω : Ω) : ℝ :=
  let K : ℝ := Fintype.card κ
  let c := a * Z * Q.n / K
  (∏ i, qFactor a c (Q.r i ω)) * ∏ k, chainBet (P k) a c 1 ω

/-- Multi-tilt average of `upperBetIndepChains`. -/
def upperTestIndepChains {J : Type*} [Fintype J] [Nonempty J]
    (Q : Ratios Ω) (P : κ → Ratios Ω) (a : J → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, upperBetIndepChains Q P (a j) Z ω) / Fintype.card J

/-- Multi-tilt average of bias-rescaled `upperBetIndepChains` under explicit burn-in budget `η ≥ 0`.
At `η = 0`, `exp 0 = 1`, reducing identically to `upperTestIndepChains`. -/
def upperTestIndepChainsBiased {J : Type*} [Fintype J] [Nonempty J]
    (Q : Ratios Ω) (P : κ → Ratios Ω) (a : J → ℝ) (η Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, upperBetIndepChains Q P (a j) Z ω /
    exp ((1 / a j - 1) * Fintype.card κ * η)) / Fintype.card J

omit [Nonempty κ] in
/-- `upperBetIndepChains` is measurable. -/
theorem upperBetIndepChains_measurable (Q : Ratios Ω) (P : κ → Ratios Ω) (a Z : ℝ) :
    Measurable (upperBetIndepChains Q P a Z) := by
  let K : ℝ := Fintype.card κ
  let c := a * Z * Q.n / K
  have hq : Measurable fun ω => ∏ i, qFactor a c (Q.r i ω) :=
    Finset.measurable_fun_prod Finset.univ (f := fun i ω => qFactor a c (Q.r i ω))
      fun i _ => (show Measurable (qFactor a c) by unfold qFactor; fun_prop).comp (Q.meas i)
  have hp : Measurable fun ω => ∏ k, chainBet (P k) a c 1 ω :=
    Finset.measurable_fun_prod Finset.univ (f := fun k ω => chainBet (P k) a c 1 ω)
      fun k _ => by
        have := (P k).meas
        unfold chainBet pGain
        fun_prop
  exact hq.mul hp

/-- `upperBetIndepChains` is nonnegative for `a ∈ (0, 1)`, `0 < Z`. -/
theorem upperBetIndepChains_nonneg (Q : Ratios Ω) (P : κ → Ratios Ω) {a Z : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hZ : 0 < Z) (ω : Ω) :
    0 ≤ upperBetIndepChains Q P a Z ω := by
  have hm := Q.pos
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have ha0 := ha.1
  have hc : 0 < a * Z * Q.n / Fintype.card κ := by positivity
  refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
  exact Finset.prod_nonneg fun i _ => ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1

/-- `upperBetIndepChains` is monotonically increasing in candidate basin mass `Z`. -/
theorem upperBetIndepChains_mono (Q : Ratios Ω) (P : κ → Ratios Ω) {a Z W : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hZ : 0 < Z) (hle : Z ≤ W) (ω : Ω) :
    upperBetIndepChains Q P a Z ω ≤ upperBetIndepChains Q P a W ω := by
  let K : ℝ := Fintype.card κ
  let c := a * Z * Q.n / K
  let d := a * W * Q.n / K
  have ha0 := ha.1
  have hm := Q.pos
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := by unfold c; positivity
  have hcd : c ≤ d := by unfold c d; gcongr
  have hd : 0 < d := hc.trans_le hcd
  have hq := fun i => ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
    (Finset.prod_nonneg fun i _ => ha0.le.trans (qFactor_bounds ha hd (Q.nonneg i ω)).1)
  · refine Finset.prod_le_prod₀ (fun i _ => hq i) fun i _ => ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (Q.nonneg i ω) (add_pos_of_nonneg_of_pos (Q.nonneg i ω) hc)
      (add_le_add_right hcd _)) (sub_nonneg.mpr ha.2.le)) _
  · refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun k _ => ?_
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    have hr := (P k).nonneg i ω
    refine log_le_log (add_pos_of_pos_of_nonneg one_pos (pGain_nonneg ha hc hr))
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_
        (sub_nonneg.mpr ((one_le_div ha.1).mpr ha.2.le))) _)
    change c / (_ + c) ≤ d / (_ + d)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Mutual independence of the transformed reference factor and the `K` per-chain score factors
(derivable from raw-vector mutual independence via `chainsIndep_of_raw_iIndepFun`, with zero
independence assumption among draws *within* any chain `P k`), paired with each chain's
time-averaged bridge mean `B k c` and an explicit one-sided average bridge slack `η ≥ 0`.
Set `η = 0` for the zero-slack average bridge condition (`IndepChainsMarginalSample`, which
imposes `(∑ k, B k c) / K ≤ (c / Z) * A c` rather than stationarity itself). -/
structure BiasedIndepChainsSample (μ : Measure Ω) (Q : Ratios Ω) (P : κ → Ratios Ω)
    (Z η : ℝ) where
  eta_nonneg : 0 ≤ η
  qIndep : iIndepFun Q.r μ
  chainsIndep :
    ∀ {a c : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → 0 < c →
      iIndepFun (fun (idx : Option κ) (ω : Ω) =>
        match idx with
        | none => ∏ i, qFactor a c (Q.r i ω)
        | some k => (∑ i, (1 + pGain a c ((P k).r i ω))) / (P k).n) μ
  A : ℝ → ℝ
  B : κ → ℝ → ℝ
  qMean : ∀ c, 0 < c → ∀ i, (∫ ω, Q.r i ω / (Q.r i ω + c) ∂μ) = A c
  pAvgMean : ∀ c, 0 < c → ∀ k,
    ((∑ i, ∫ ω, c / ((P k).r i ω + c) ∂μ) / (P k).n) = B k c
  bridgeBias : ∀ c, 0 < c →
    (∑ k, B k c) / Fintype.card κ ≤ (c / Z) * A c + η

omit [Fintype κ] [Nonempty κ] in
/-- Construct `chainsIndep` from mutual independence of the raw chain ratio vectors
`Q.r` and `(P k).r` (`Option κ` family via `iIndepFun.comp`). -/
theorem chainsIndep_of_raw_iIndepFun {μ : Measure Ω} {Q : Ratios Ω} {P : κ → Ratios Ω}
    {α : Option κ → Type*} [∀ idx, MeasurableSpace (α idx)]
    {X : ∀ idx, Ω → α idx}
    (hX : iIndepFun X μ)
    (qOf : α none → (Fin Q.n → ℝ)) (hqOf : Measurable qOf)
    (hqEq : ∀ ω i, qOf (X none ω) i = Q.r i ω)
    (pOf : ∀ k, α (some k) → (Fin (P k).n → ℝ)) (hpOf : ∀ k, Measurable (pOf k))
    (hpEq : ∀ k ω i, pOf k (X (some k) ω) i = (P k).r i ω) :
    ∀ {a c : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → 0 < c →
      iIndepFun (fun (idx : Option κ) (ω : Ω) =>
        match idx with
        | none => ∏ i, qFactor a c (Q.r i ω)
        | some k => (∑ i, (1 + pGain a c ((P k).r i ω))) / (P k).n) μ := by
  intro a c _ _
  let g : ∀ idx : Option κ, α idx → ℝ := fun idx v =>
    match idx with
    | none => ∏ i, qFactor a c (qOf v i)
    | some k => (∑ i, (1 + pGain a c (pOf k v i))) / (P k).n
  have hg : ∀ idx, Measurable (g idx) := fun idx => by
    cases idx with
    | none =>
      dsimp only [g]
      exact Finset.measurable_fun_prod Finset.univ (f := fun i v => qFactor a c (qOf v i))
        fun i _ => (show Measurable (qFactor a c) by unfold qFactor; fun_prop).comp
          ((measurable_pi_apply i).comp hqOf)
    | some k =>
      dsimp only [g]
      refine (Finset.measurable_fun_sum Finset.univ
        (f := fun i v => 1 + pGain a c (pOf k v i)) fun i _ => ?_).div_const _
      exact measurable_const.add
        ((show Measurable (pGain a c) by unfold pGain; fun_prop).comp
          ((measurable_pi_apply i).comp (hpOf k)))
  have hcomp := hX.comp g hg
  have hfun : (fun idx => g idx ∘ X idx) =
      (fun idx ω => match idx with
        | none => ∏ i, qFactor a c (Q.r i ω)
        | some k => (∑ i, (1 + pGain a c ((P k).r i ω))) / (P k).n) := by
    funext idx ω
    cases idx with
    | none => simp [g, hqEq]
    | some k => simp [g, hpEq]
  rwa [hfun] at hcomp

/-- Zero-slack specialization (`η = 0`): `IndepChainsMarginalSample` imposes the one-sided
average bridge inequality `(∑ k, B k c) / K ≤ (c / Z) * A c` (not stationarity itself). -/
abbrev IndepChainsMarginalSample (μ : Measure Ω) (Q : Ratios Ω) (P : κ → Ratios Ω) (Z : ℝ) :=
  BiasedIndepChainsSample μ Q P Z 0

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Core Bias-Budget Expectation Theorem (`indepChains_upperBet_bias_budget`):**
Under `BiasedIndepChainsSample μ Q P Z η` (mutually independent chains with arbitrary
within-chain autocorrelation and average burn-in bias at most `η ≥ 0`),
`upperBetIndepChains Q P a Z` is integrable and satisfies
`∫ ω, upperBetIndepChains Q P a Z ω ∂μ ≤ exp ((1 / a - 1) * K * η)`. -/
theorem indepChains_upperBet_bias_budget {Q : Ratios Ω} {P : κ → Ratios Ω} {Z η a : ℝ}
    (s : BiasedIndepChainsSample μ Q P Z η) (hZ : 0 < Z) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (upperBetIndepChains Q P a Z) μ ∧
    (∫ ω, upperBetIndepChains Q P a Z ω ∂μ) ≤
      exp ((1 / a - 1) * Fintype.card κ * η) := by
  let K : ℝ := Fintype.card κ
  let c := a * Z * Q.n / K
  have ha0 : 0 < a := ha.1
  have ha1 : a < 1 := ha.2
  have hm : 0 < Q.n := Q.pos
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := by unfold c; positivity
  have hint_q (i : Fin Q.n) : Integrable (fun ω => Q.r i ω / (Q.r i ω + c)) μ := by
    have := Q.meas i
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    have := Q.nonneg i ω
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hmean_q (i : Fin Q.n) : (∫ ω, qFactor a c (Q.r i ω) ∂μ) = 1 - (1 - a) * s.A c := by
    unfold qFactor
    rw [integral_sub (integrable_const _) ((hint_q i).const_mul _),
      integral_const_mul, s.qMean c hc]
    simp
  have hq0 : 0 < 1 - (1 - a) * s.A c := by
    let j : Fin Q.n := ⟨0, Q.pos⟩
    rw [← hmean_q j]
    have h := integral_mono (μ := μ) (integrable_const a)
      ((integrable_const (1 : ℝ)).sub ((hint_q j).const_mul (1 - a)))
      (fun ω => (qFactor_bounds ha hc (Q.nonneg j ω)).1)
    exact ha0.trans_le (by simpa [qFactor] using h)
  have hQprod := Q.product s.qIndep (f := qFactor a c) (by unfold qFactor; fun_prop) hq0 hmean_q
  have hint_p (k : κ) (i : Fin (P k).n) : Integrable (fun ω => c / ((P k).r i ω + c)) μ := by
    have := (P k).meas i
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    have := (P k).nonneg i ω
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let f : Option κ → Ω → ℝ := fun idx ω =>
    match idx with
    | none => ∏ i, qFactor a c (Q.r i ω)
    | some k => (∑ i, (1 + pGain a c ((P k).r i ω))) / (P k).n
  have hf_meas : ∀ idx, Measurable (f idx) := fun idx => by
    cases idx with
    | none =>
      exact Finset.measurable_fun_prod Finset.univ (f := fun i ω => qFactor a c (Q.r i ω))
        fun i _ => (show Measurable (qFactor a c) by unfold qFactor; fun_prop).comp (Q.meas i)
    | some k =>
      refine (Finset.measurable_fun_sum Finset.univ
        (f := fun i ω => 1 + pGain a c ((P k).r i ω)) fun i _ => ?_).div_const _
      exact measurable_const.add
        ((show Measurable (pGain a c) by unfold pGain; fun_prop).comp ((P k).meas i))
  have hf_mean_p (k : κ) : (∫ ω, f (some k) ω ∂μ) = 1 + (1 / a - 1) * s.B k c := by
    dsimp only [f]
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin (P k).n)),
        Integrable (fun ω => 1 + pGain a c ((P k).r i ω)) μ := fun i _ =>
      (integrable_const (1 : ℝ)).add ((hint_p k i).const_mul (1 / a - 1))
    rw [integral_div, integral_finsetSum _ hsum_int]
    have hterm : ∀ i : Fin (P k).n,
        (∫ ω, (1 + pGain a c ((P k).r i ω)) ∂μ) =
          1 + (1 / a - 1) * (∫ ω, c / ((P k).r i ω + c) ∂μ) := fun i => by
      unfold pGain
      rw [integral_add (integrable_const _) ((hint_p k i).const_mul _),
        integral_const_mul]
      simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, add_div]
    have hpn : ((P k).n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (P k).pos).ne'
    rw [div_self hpn, mul_div_assoc, s.pAvgMean c hc k]
  have hp_nonneg (k : κ) : 0 ≤ s.B k c := by
    rw [← s.pAvgMean c hc k]
    refine div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => ?_)
      (Nat.cast_nonneg _)
    exact div_nonneg hc.le (add_nonneg ((P k).nonneg i ω) hc.le)
  have hf_pos : ∀ idx, 0 < ∫ ω, f idx ω ∂μ := fun idx => by
    cases idx with
    | none =>
      change 0 < ∫ ω, ∏ i, qFactor a c (Q.r i ω) ∂μ
      rw [hQprod.2]
      exact pow_pos hq0 Q.n
    | some k =>
      rw [hf_mean_p k]
      have hu : 0 ≤ 1 / a - 1 := sub_nonneg.mpr ((one_le_div ha0).mpr ha1.le)
      have hb := hp_nonneg k
      positivity
  have hprod_eq :
      (∫ ω, ∏ idx : Option κ, f idx ω ∂μ) = ∏ idx : Option κ, ∫ ω, f idx ω ∂μ := by
    have h := (s.chainsIndep ha hc).integral_fun_prod_comp (f := fun _ => id)
      (fun idx => (hf_meas idx).aemeasurable) (fun _ => measurable_id.aestronglyMeasurable)
    simpa only [id_eq] using h
  have hprod_int : Integrable (fun ω => ∏ idx : Option κ, f idx ω) μ := by
    by_contra hn
    have hpos : 0 < ∏ idx : Option κ, ∫ ω, f idx ω ∂μ :=
      Finset.prod_pos fun idx _ => hf_pos idx
    exact hpos.ne' (hprod_eq.symm.trans (integral_undef hn))
  have hdom : ∀ ω, upperBetIndepChains Q P a Z ω ≤ ∏ idx : Option κ, f idx ω := fun ω => by
    rw [Fintype.prod_option]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
        fun k _ => chainBet_one_le (P k) ha hc ω
    · exact Finset.prod_nonneg fun i _ => ha0.le.trans (qFactor_bounds ha hc (Q.nonneg i ω)).1
  have hnn := upperBetIndepChains_nonneg Q P ha hZ
  have hmeas := upperBetIndepChains_measurable Q P a Z
  have hint_bet : Integrable (upperBetIndepChains Q P a Z) μ :=
    hprod_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      exact hdom ω)
  refine ⟨hint_bet, ?_⟩
  have hprod_le : (∏ idx : Option κ, ∫ ω, f idx ω ∂μ) ≤ exp ((1 / a - 1) * K * η) := by
    rw [Fintype.prod_option]
    change (∫ ω, ∏ i, qFactor a c (Q.r i ω) ∂μ) * (∏ k : κ, ∫ ω, f (some k) ω ∂μ) ≤ _
    rw [hQprod.2]
    simp_rw [hf_mean_p]
    have hq_exp : (1 - (1 - a) * s.A c) ^ Q.n ≤ exp (-(Q.n : ℝ) * ((1 - a) * s.A c)) := by
      calc (1 - (1 - a) * s.A c) ^ Q.n
          ≤ exp (-((1 - a) * s.A c)) ^ Q.n := by
            apply pow_le_pow_left₀ hq0.le
            linarith [add_one_le_exp (-((1 - a) * s.A c))]
        _ = exp (-(Q.n : ℝ) * ((1 - a) * s.A c)) := by
            rw [← exp_natCast_mul]; ring_nf
    have hp_exp :
        (∏ k : κ, (1 + (1 / a - 1) * s.B k c)) ≤
          exp ((1 / a - 1) * ∑ k : κ, s.B k c) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_
      · have hu : 0 ≤ 1 / a - 1 := sub_nonneg.mpr ((one_le_div ha0).mpr ha1.le)
        have hb := hp_nonneg k
        positivity
      · linarith [add_one_le_exp ((1 / a - 1) * s.B k c)]
    have hp_prod_nn : 0 ≤ ∏ k : κ, (1 + (1 / a - 1) * s.B k c) := by
      refine Finset.prod_nonneg fun k _ => ?_
      have hu : 0 ≤ 1 / a - 1 := sub_nonneg.mpr ((one_le_div ha0).mpr ha1.le)
      have hb := hp_nonneg k
      positivity
    calc (1 - (1 - a) * s.A c) ^ Q.n * (∏ k : κ, (1 + (1 / a - 1) * s.B k c))
        ≤ exp (-(Q.n : ℝ) * ((1 - a) * s.A c)) * exp ((1 / a - 1) * ∑ k : κ, s.B k c) :=
          mul_le_mul hq_exp hp_exp hp_prod_nn (exp_pos _).le
      _ = exp ((1 / a - 1) * (∑ k : κ, s.B k c) - (Q.n : ℝ) * ((1 - a) * s.A c)) := by
          rw [← exp_add]; ring_nf
      _ ≤ exp ((1 / a - 1) * K * η) := by
          apply exp_le_exp.mpr
          have hbb := s.bridgeBias c hc
          have hsum_le : (∑ k : κ, s.B k c) ≤ K * ((c / Z) * s.A c + η) := by
            rwa [div_le_iff₀ hK, mul_comm] at hbb
          have hu : 0 ≤ 1 / a - 1 := sub_nonneg.mpr ((one_le_div ha0).mpr ha1.le)
          have hmul := mul_le_mul_of_nonneg_left hsum_le hu
          have hcancel : (1 / a - 1) * (K * ((c / Z) * s.A c + η)) =
              (Q.n : ℝ) * ((1 - a) * s.A c) + (1 / a - 1) * K * η := by
            unfold c
            field_simp [ha0.ne', hZ.ne', hK.ne']
          linarith
  exact ((integral_mono hint_bet hprod_int hdom).trans_eq hprod_eq).trans hprod_le

/-- **Exact `K`-chain product `EValue` (`chain_product_upperBet_valid`):**
Under `IndepChainsMarginalSample` (`η = 0`), `upperBetIndepChains Q P a Z` is a genuine
`EValue` multiplying `K` chain contributions at exponent `1` each across `K` mutually
independent chains with arbitrary within-chain autocorrelation. -/
theorem chain_product_upperBet_valid {Q : Ratios Ω} {P : κ → Ratios Ω} {Z a : ℝ}
    (s : IndepChainsMarginalSample μ Q P Z) (hZ : 0 < Z) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    EValue μ (upperBetIndepChains Q P a Z) := by
  have ⟨hint, hexp⟩ := indepChains_upperBet_bias_budget s hZ ha
  refine ⟨upperBetIndepChains_nonneg Q P ha hZ, hint, ?_⟩
  simpa using hexp

/-- **Bias-rescaled `EValue` under explicit burn-in budget `η ≥ 0`
(`indepChains_upperBet_biased_evalue`):**
Dividing `upperBetIndepChains` by `exp ((1 / a - 1) * K * η)` yields a valid `EValue`
even with nonzero burn-in bias `η > 0`. -/
theorem indepChains_upperBet_biased_evalue {Q : Ratios Ω} {P : κ → Ratios Ω} {Z η a : ℝ}
    (s : BiasedIndepChainsSample μ Q P Z η) (hZ : 0 < Z) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    EValue μ (fun ω => upperBetIndepChains Q P a Z ω /
      exp ((1 / a - 1) * Fintype.card κ * η)) := by
  have ⟨hint, hexp⟩ := indepChains_upperBet_bias_budget s hZ ha
  have hpos : 0 < exp ((1 / a - 1) * Fintype.card κ * η) := exp_pos _
  refine ⟨fun ω => div_nonneg (upperBetIndepChains_nonneg Q P ha hZ ω) hpos.le,
    hint.div_const _, ?_⟩
  rw [integral_div, div_le_one hpos]
  exact hexp

end SharedRefIndepChains

/-! ### 3C. Exact Unmixed Heterogeneous Boundary Counterexample -/

section UnmixedBoundary

/-- Likelihood ratios `r = p / q` for basin weights `(9/10, 1/10)` against `q = (1/2, 1/2)`. -/
def unmixRatio (b : Bool) : ℝ := if b then 1 / 5 else 9 / 5

private lemma unmixRatio_nonneg (b : Bool) : 0 ≤ unmixRatio b := by
  cases b <;> norm_num [unmixRatio]

/-- Single reference draw `Q` (`m = 1`) on `duplicatedMuQ = Uniform(Bool)`. -/
def unmixQ : Ratios Bool where
  n := 1
  pos := one_pos
  r _ b := unmixRatio b
  nonneg _ b := unmixRatio_nonneg b
  meas _ := by fun_prop

/-- Two mutually independent chains stuck in unequal-weight sub-basins `(9/10, 1/10)`. -/
def unmixP : Fin 2 → Ratios Bool := fun k =>
  { n := 1
    pos := one_pos
    r _ _ := if k = 0 then 9 / 5 else 1 / 5
    nonneg _ _ := by split_ifs <;> norm_num
    meas _ := measurable_const }

/-- The unmixed two-chain experiment satisfies `MarginalSample` with weights `w = (9/10, 1/10)`. -/
def unmixMarginalSample : MarginalSample duplicatedMuQ unmixQ unmixP 1 where
  qIndep := by
    change iIndepFun (fun (_ : Fin 1) (b : Bool) => unmixRatio b) duplicatedMuQ
    exact iIndepFun.of_subsingleton
  separate k i := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    let cval : ℝ := if k = 0 then 9 / 5 else 1 / 5
    have hr : (unmixP k).r i = fun _ => cval := rfl
    rw [hr]
    by_cases hmem : cval ∈ t
    · have hpre : (fun _ : Bool => cval) ⁻¹' t = Set.univ := by
        ext b; exact iff_true_intro hmem
      rw [hpre, Set.inter_univ, measure_univ, mul_one]
    · have hpre : (fun _ : Bool => cval) ⁻¹' t = ∅ := by
        ext b; exact iff_false_intro hmem
      rw [hpre, Set.inter_empty, measure_empty, mul_zero]
  w k := if k = 0 then 9 / 10 else 1 / 10
  nonneg k := by fin_cases k <;> norm_num
  total := by simp [Fin.sum_univ_two]; norm_num
  A c := (1 / 2 : ℝ) * ((9 / 5) / (9 / 5 + c)) + (1 / 2 : ℝ) * ((1 / 5) / (1 / 5 + c))
  B k c := if k = 0 then c / (9 / 5 + c) else c / (1 / 5 + c)
  qMean c _ _ := by
    change ∫ b, unmixRatio b / (unmixRatio b + c) ∂duplicatedMuQ = _
    rw [integral_duplicatedMuQ]
    simp [unmixRatio]
  pMean c _ k _ := by
    change ∫ _ : Bool, c / ((if k = 0 then (9 / 5 : ℝ) else 1 / 5) + c) ∂duplicatedMuQ = _
    rw [integral_const, probReal_univ, one_smul]
    split_ifs <;> rfl
  bridge c hc := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    have h1 : (9 / 5 : ℝ) + c ≠ 0 := by linarith
    have h2 : (1 / 5 : ℝ) + c ≠ 0 := by linarith
    have hc0 : c ≠ 0 := hc.ne'
    exact le_of_eq (by field_simp; ring)

/-- Positive side: `min_k` (`upperBet ... 1`) IS a valid `EValue` on the unmixed two-chain basin. -/
theorem unmix_one_valid :
    EValue duplicatedMuQ (upperBet unmixQ unmixP 1 (1 / 2) 1) :=
  upperBet_one_valid unmixMarginalSample one_pos ⟨by norm_num, by norm_num⟩

/-- **Exact unmixed boundary counterexample (`indepChains_unmixed_fails`):**
On the same unmixed two-chain basin (`w = (9/10, 1/10)`), shared-reference `upperBetIndepChains`
has exact expectation `159068 / 136161 > 1` (≈ `1.168`), refuting `EValue`. This shows that
weighted `MarginalSample` alone does not guarantee validity of shared-reference
`upperBetIndepChains`; uniform `1/K` average bridge coverage (`IndepChainsMarginalSample`) is a
sufficient condition for `upperBetIndepChains`, whereas `min_k` (`upperBet ... 1`) remains
valid under weighted `MarginalSample`. -/
theorem indepChains_unmixed_fails :
    (∫ b, upperBetIndepChains unmixQ unmixP (1 / 2) 1 b ∂duplicatedMuQ) = 159068 / 136161 ∧
    ¬ EValue duplicatedMuQ (upperBetIndepChains unmixQ unmixP (1 / 2) 1) := by
  have hexact : (∫ b, upperBetIndepChains unmixQ unmixP (1 / 2) 1 b ∂duplicatedMuQ) =
      159068 / 136161 := by
    rw [integral_duplicatedMuQ]
    have hval : ∀ b : Bool,
        upperBetIndepChains unmixQ unmixP (1 / 2) 1 b =
          qFactor (1 / 2) (1 / 4) (unmixRatio b) * (46 / 41 * (14 / 9)) := fun b => by
      unfold upperBetIndepChains chainBet qFactor pGain
      dsimp only
      change (∏ _ : Fin 1, (1 - (1 - 1 / 2 : ℝ) *
          (unmixRatio b / (unmixRatio b + 1 / 2 * 1 * (1 : ℕ) / (Fintype.card (Fin 2) : ℕ))))) *
        (∏ k : Fin 2, Real.exp ((1 : ℝ) / (1 : ℕ) * ∑ _ : Fin 1,
          Real.log (1 + (1 / (1 / 2 : ℝ) - 1) *
            ((1 / 2 * 1 * (1 : ℕ) / (Fintype.card (Fin 2) : ℕ)) /
              ((if k = 0 then (9 / 5 : ℝ) else 1 / 5) +
                (1 / 2 * 1 * (1 : ℕ) / (Fintype.card (Fin 2) : ℕ))))))) = _
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, Fin.prod_univ_two, Fintype.card_fin,
        Nat.cast_one, Nat.cast_ofNat, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, div_one, one_mul]
      have h0 : 1 + (1 / (1 / 2 : ℝ) - 1) * ((1 / 2 * 1 * 1 / 2) / (9 / 5 + 1 / 2 * 1 * 1 / 2)) =
          46 / 41 := by norm_num
      have h1 : 1 + (1 / (1 / 2 : ℝ) - 1) * ((1 / 2 * 1 * 1 / 2) / (1 / 5 + 1 / 2 * 1 * 1 / 2)) =
          14 / 9 := by norm_num
      rw [h0, h1, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      have hc : (1 / 2 : ℝ) * 1 * 1 / 2 = 1 / 4 := by norm_num
      rw [hc]
    rw [hval false, hval true]
    unfold qFactor unmixRatio
    norm_num
  refine ⟨hexact, fun hev => ?_⟩
  linarith [hev.expectation, hexact]

end UnmixedBoundary

end MultiChainProduct

/-! ## 4. Dependent-Chain & Multi-Chain `wrong_drop_measure_le` -/

section DependentWrongDrop

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Markov's inequality on any `EValue` in `ENNReal` measure form:
`μ {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α` for every `0 < α`. -/
theorem EValue.reject_ennreal {E : Ω → ℝ} (h : EValue μ E) {α : ℝ} (hα : 0 < α) :
    μ {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα.le).mpr (h.reject hα)

/-- **Factored wrong-drop bound (`wrong_drop_of_evalues`):**
Given any family of antitone lower `EValue`s `LTest i` at `Z` and any monotone upper `EValue`
`UTest` at `W`, the false-drop probability is at most `(∑ i, α i) + β ≤ δ`. -/
theorem wrong_drop_of_evalues
    {Z W δ τ β : ℝ} (hZ : 0 < Z) (_hW : 0 < W)
    {LTest : ι → ℝ → Ω → ℝ} {UTest : ℝ → Ω → ℝ}
    (hL_evalue : ∀ i, EValue μ (LTest i Z))
    (hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω, LTest i z₂ ω ≤ LTest i z₁ ω)
    (hU_evalue : EValue μ (UTest W))
    (hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω, UTest w₁ ω ≤ UTest w₂ ω)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ LTest i (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ UTest (exp (upper ω)) ω) :
    μ.real {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ δ := by
  let L := fun i => {ω | 1 / α i ≤ LTest i Z ω}
  let U := {ω | 1 / β ≤ UTest W ω}
  have hL (i : ι) : μ.real (L i) ≤ α i := (hL_evalue i).reject (hα i)
  have hU : μ.real U ≤ β := hU_evalue.reject hβ
  have hsub : {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ⊆ (⋃ i, L i) ∪ U := by
    rintro ω ⟨hd, hw⟩
    by_cases hz : Z ≤ exp (lower ω)
    · obtain ⟨i, hi⟩ := hl ω hd
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi.trans (hL_anti i hZ hz ω)⟩)
    · have he : exp (upper ω) ≤ W := by
        refine le_trans ?_ hw.le
        calc exp (upper ω) = exp (-τ) * exp (upper ω + τ) := by rw [← exp_add]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd.le).trans (le_of_not_ge hz))
            (exp_pos _).le
      exact Or.inr ((hu ω hd).trans (hU_mono (exp_pos _) he ω))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_iUnion_fintype_le L).trans
      (Finset.sum_le_sum fun i _ => hL i)) hU).trans hδ))

/-- `ENNReal` measure form of `wrong_drop_of_evalues`. -/
theorem wrong_drop_of_evalues_ennreal
    {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    {LTest : ι → ℝ → Ω → ℝ} {UTest : ℝ → Ω → ℝ}
    (hL_evalue : ∀ i, EValue μ (LTest i Z))
    (hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω, LTest i z₂ ω ≤ LTest i z₁ ω)
    (hU_evalue : EValue μ (UTest W))
    (hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω, UTest w₁ ω ≤ UTest w₂ ω)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ LTest i (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ UTest (exp (upper ω)) ω) :
    μ {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ ENNReal.ofReal δ := by
  have hδ0 : 0 ≤ δ := le_trans (add_nonneg (Finset.sum_nonneg fun i _ => (hα i).le) hβ.le) hδ
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0).mpr
    (wrong_drop_of_evalues hZ hW hL_evalue hL_anti hU_evalue hU_mono hα hβ hδ hl hu)

/-- Lower-test unconditional `EValue` from `GivenFit`. -/
theorem lowerTest_eValue {T : Type*} [Fintype T] [Nonempty T]
    {R : Ratios Ω} {Z : ℝ} (hZ : 0 < Z)
    (href : GivenFit μ (fun ν => R.Reference ν Z))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    EValue μ (lowerTest R t Z) := by
  have hnn : ∀ ω, 0 ≤ lowerTest R t Z ω := fun ω =>
    div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
      add_nonneg (sub_nonneg.mpr (ht j).2)
        (div_nonneg (mul_nonneg (ht j).1 (R.nonneg i ω)) hZ.le)) (by positivity)
  have hm : Measurable (lowerTest R t Z) := by
    have := R.meas
    unfold lowerTest Ratios.lowerBet
    fun_prop
  exact givenFit_eValue href hnn hm fun ν hν h =>
    EValue.average fun j => R.lowerBet_valid h hZ (ht j)

/-- Direct `ENNReal` Markov rejection bound for dependent-chain `upperTest ... 1`:
`μ {ω | 1 / α ≤ upperTest Q P 1 tilt Z ω} ≤ ENNReal.ofReal α`. -/
theorem dependent_upperBet_reject_ennreal
    {κ J : Type*} [Fintype κ] [Nonempty κ] [Fintype J] [Nonempty J]
    {Q : Ratios Ω} {P : κ → Ratios Ω} {Z : ℝ}
    (fit : GivenFit μ (fun ν => Nonempty (MarginalSample ν Q P Z))) (hZ : 0 < Z)
    {tilt : J → ℝ} (ha : ∀ j, tilt j ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    μ {ω | 1 / α ≤ upperTest Q P 1 tilt Z ω} ≤ ENNReal.ofReal α :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα.le).mpr
    (upperTest_one_reject fit hZ ha hα)

/-- **Dependent-chain `wrong_drop_measure_le` (`dependent_wrong_drop_measure_le`):**
Closes `BasinEvidence.wrong_drop_measure_le` for arbitrarily autocorrelated, unmixed
MCMC chains using only `MarginalSample` (no within-chain independence `BasinSample.pIndep`). -/
theorem dependent_wrong_drop_measure_le
    {κ T J : Type*} [Fintype κ] [Nonempty κ] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {Q : Ratios Ω} {P : κ → Ratios Ω} {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (MarginalSample ν Q P W)))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTest Q P 1 a (exp (upper ω)) ω) :
    μ.real {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ δ := by
  have hL_ev : ∀ i, EValue μ (lowerTest (R i) t Z) :=
    fun i => lowerTest_eValue hZ (href i) ht
  have hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω,
      lowerTest (R i) t z₂ ω ≤ lowerTest (R i) t z₁ ω := fun i {z₁ z₂} hz₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (R i).lowerBet_anti (ht j) hz₁ hle ω) (Nat.cast_nonneg _)
  have hU_nn : ∀ ω, 0 ≤ upperTest Q P 1 a W ω := fun ω => by
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg _)
    have haj := ha j
    have ha0 : 0 < a j := haj.1
    have hm := Q.pos
    have hc : 0 < a j * W * Q.n / 1 := by positivity
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => haj.1.le.trans (qFactor_bounds haj hc (Q.nonneg i ω)).1)
      (le_ciInf fun _ => (exp_pos _).le)
  have hU_meas : Measurable (upperTest Q P 1 a W) :=
    (Finset.measurable_fun_sum Finset.univ
      (f := fun j => upperBet Q P 1 (a j) W) fun j _ =>
        upperBet_measurable Q P 1 (a j) W).div_const _
  have hU_ev : EValue μ (upperTest Q P 1 a W) :=
    givenFit_eValue hbasin hU_nn hU_meas fun ν hν ⟨s⟩ =>
      EValue.average fun j => upperBet_one_valid s hW (ha j)
  have hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω,
      upperTest Q P 1 a w₁ ω ≤ upperTest Q P 1 a w₂ ω := fun {w₁ w₂} hw₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => upperBet_mono Q P (ha j) one_pos hw₁ hle ω) (Nat.cast_nonneg _)
  exact wrong_drop_of_evalues hZ hW hL_ev hL_anti hU_ev hU_mono hα hβ hδ hl hu

/-- `ENNReal` measure form of `dependent_wrong_drop_measure_le`. -/
theorem dependent_wrong_drop_measure_ennreal_le
    {κ T J : Type*} [Fintype κ] [Nonempty κ] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {Q : Ratios Ω} {P : κ → Ratios Ω} {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (MarginalSample ν Q P W)))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTest Q P 1 a (exp (upper ω)) ω) :
    μ {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ ENNReal.ofReal δ := by
  have hδ0 : 0 ≤ δ := le_trans (add_nonneg (Finset.sum_nonneg fun i _ => (hα i).le) hβ.le) hδ
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0).mpr
    (dependent_wrong_drop_measure_le hZ hW R href hbasin ht ha hα hβ hδ hl hu)

/-- **Multi-chain wrong-drop bound (`dependent_multi_chain_wrong_drop_measure_le`):**
False-drop probability `≤ δ` for `K` mutually independent chains sharing one frozen
reference (`IndepChainsMarginalSample`), with arbitrary within-chain autocorrelation. -/
theorem dependent_multi_chain_wrong_drop_measure_le
    {κ T J : Type*} [Fintype κ] [Nonempty κ] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {Q : Ratios Ω} {P : κ → Ratios Ω} {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (IndepChainsMarginalSample ν Q P W)))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTestIndepChains Q P a (exp (upper ω)) ω) :
    μ.real {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ δ := by
  have hL_ev : ∀ i, EValue μ (lowerTest (R i) t Z) :=
    fun i => lowerTest_eValue hZ (href i) ht
  have hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω,
      lowerTest (R i) t z₂ ω ≤ lowerTest (R i) t z₁ ω := fun i {z₁ z₂} hz₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (R i).lowerBet_anti (ht j) hz₁ hle ω) (Nat.cast_nonneg _)
  have hU_nn : ∀ ω, 0 ≤ upperTestIndepChains Q P a W ω := fun ω =>
    div_nonneg (Finset.sum_nonneg fun j _ => upperBetIndepChains_nonneg Q P (ha j) hW ω)
      (Nat.cast_nonneg _)
  have hU_meas : Measurable (upperTestIndepChains Q P a W) :=
    (Finset.measurable_fun_sum Finset.univ
      (f := fun j => upperBetIndepChains Q P (a j) W) fun j _ =>
        upperBetIndepChains_measurable Q P (a j) W).div_const _
  have hU_ev : EValue μ (upperTestIndepChains Q P a W) :=
    givenFit_eValue hbasin hU_nn hU_meas fun ν hν ⟨s⟩ =>
      EValue.average fun j => chain_product_upperBet_valid s hW (ha j)
  have hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω,
      upperTestIndepChains Q P a w₁ ω ≤ upperTestIndepChains Q P a w₂ ω := fun {w₁ w₂} hw₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => upperBetIndepChains_mono Q P (ha j) hw₁ hle ω)
      (Nat.cast_nonneg _)
  exact wrong_drop_of_evalues hZ hW hL_ev hL_anti hU_ev hU_mono hα hβ hδ hl hu

/-- `ENNReal` measure form of `dependent_multi_chain_wrong_drop_measure_le`. -/
theorem dependent_multi_chain_wrong_drop_measure_ennreal_le
    {κ T J : Type*} [Fintype κ] [Nonempty κ] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {Q : Ratios Ω} {P : κ → Ratios Ω} {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (IndepChainsMarginalSample ν Q P W)))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTestIndepChains Q P a (exp (upper ω)) ω) :
    μ {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ ENNReal.ofReal δ := by
  have hδ0 : 0 ≤ δ := le_trans (add_nonneg (Finset.sum_nonneg fun i _ => (hα i).le) hβ.le) hδ
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0).mpr
    (dependent_multi_chain_wrong_drop_measure_le hZ hW R href hbasin ht ha hα hβ hδ hl hu)

/-- **Per-chain independent-experiment product wrong-drop bound
(`dependent_prod_chains_wrong_drop_measure_le`):**
False-drop probability `≤ ENNReal.ofReal δ` for the tilt-averaged product
`(∑ j, ∏ k : Fin K, upperBet (Q k) (P k) 1 (a j) W) / |J|` across `K` mutually
independent experiments (each internally arbitrarily autocorrelated, allowing unmixed
heterogeneous sub-basins). -/
theorem dependent_prod_chains_wrong_drop_measure_le
    {K : ℕ} {κ : Fin K → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {T J : Type*} [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {Q : Fin K → Ratios Ω} {P : ∀ k, κ k → Ratios Ω}
    {Z W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    (hbasin : GivenFit μ (fun ν =>
      (∀ k, Nonempty (MarginalSample ν (Q k) (P k) W)) ∧
      ∀ j, iIndepFun (fun k ω => upperBet (Q k) (P k) 1 (a j) W ω) ν))
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTestProdChains Q P a (exp (upper ω)) ω) :
    μ {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ ENNReal.ofReal δ := by
  have hL_ev : ∀ i, EValue μ (lowerTest (R i) t Z) :=
    fun i => lowerTest_eValue hZ (href i) ht
  have hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω,
      lowerTest (R i) t z₂ ω ≤ lowerTest (R i) t z₁ ω := fun i {z₁ z₂} hz₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (R i).lowerBet_anti (ht j) hz₁ hle ω) (Nat.cast_nonneg _)
  have hbet_nn : ∀ {w : ℝ}, 0 < w → ∀ j k ω, 0 ≤ upperBet (Q k) (P k) 1 (a j) w ω := by
    intro w hw j k ω
    have haj := ha j
    have ha0 : 0 < a j := haj.1
    have hm := (Q k).pos
    have hc : 0 < a j * w * (Q k).n / 1 := by positivity
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => haj.1.le.trans (qFactor_bounds haj hc ((Q k).nonneg i ω)).1)
      (le_ciInf fun _ => (exp_pos _).le)
  have hU_nn : ∀ ω, 0 ≤ upperTestProdChains Q P a W ω := fun ω =>
    div_nonneg (Finset.sum_nonneg fun j _ =>
      Finset.prod_nonneg fun k _ => hbet_nn hW j k ω) (Nat.cast_nonneg _)
  have hU_meas : Measurable (upperTestProdChains Q P a W) :=
    (Finset.measurable_fun_sum Finset.univ
      (f := fun j ω => ∏ k : Fin K, upperBet (Q k) (P k) 1 (a j) W ω) fun j _ =>
        Finset.measurable_fun_prod Finset.univ fun k _ =>
          upperBet_measurable (Q k) (P k) 1 (a j) W).div_const _
  have hU_ev : EValue μ (upperTestProdChains Q P a W) :=
    givenFit_eValue hbasin hU_nn hU_meas fun ν hν ⟨hs, hind⟩ =>
      upperTest_indep_chains_product_evalue (fun k => Classical.choice (hs k)) hind hW ha
  have hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω,
      upperTestProdChains Q P a w₁ ω ≤ upperTestProdChains Q P a w₂ ω := fun {w₁ w₂} hw₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ =>
        Finset.prod_le_prod₀ (fun k _ => hbet_nn hw₁ j k ω) fun k _ =>
          upperBet_mono (Q k) (P k) (ha j) one_pos hw₁ hle ω)
      (Nat.cast_nonneg _)
  exact wrong_drop_of_evalues_ennreal hZ hW hL_ev hL_anti hU_ev hU_mono hα hβ hδ hl hu

/-- **Constructive end-to-end frozen-pilot + `K`-independent-chain wrong-drop bound
(`pilotFrozen_indepChains_wrong_drop_measure_le`):**
Directly on `μ_pilot.prod μ_prod` with zero axiomatic `GivenFit` assumption, proves
false-drop probability `≤ ENNReal.ofReal δ` for `K` mutually independent production chains
under arbitrary within-chain autocorrelation and explicit burn-in bias budget `η ≥ 0`. -/
theorem pilotFrozen_indepChains_wrong_drop_measure_le
    {Ω_pilot Ω_prod κ T J : Type*}
    [MeasurableSpace Ω_pilot] [MeasurableSpace Ω_prod]
    [Fintype κ] [Nonempty κ] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    {μ_pilot : Measure Ω_pilot} {μ_prod : Measure Ω_prod}
    [IsProbabilityMeasure μ_pilot] [IsProbabilityMeasure μ_prod]
    {Q : Ratios (Ω_pilot × Ω_prod)} {P : κ → Ratios (Ω_pilot × Ω_prod)}
    (R : ι → Ratios (Ω_pilot × Ω_prod))
    {Z W η δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (href : ∀ p i, (Ratios.slicePilot (R i) p).Reference μ_prod Z)
    (hbasin : ∀ p, Nonempty (BiasedIndepChainsSample μ_prod
      (Ratios.slicePilot Q p) (fun k => Ratios.slicePilot (P k) p) W η))
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω_pilot × Ω_prod → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω →
      1 / β ≤ upperTestIndepChainsBiased Q P a η (exp (upper ω)) ω) :
    (μ_pilot.prod μ_prod) {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ ENNReal.ofReal δ := by
  have hL_ev : ∀ i, EValue (μ_pilot.prod μ_prod) (lowerTest (R i) t Z) := fun i => by
    refine pilotFrozen_from_prod_evalue (μ_pilot := μ_pilot) (μ_prod := μ_prod) ?_ ?_ ?_
    · intro ω
      exact div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun l _ =>
        add_nonneg (sub_nonneg.mpr (ht j).2)
          (div_nonneg (mul_nonneg (ht j).1 ((R i).nonneg l ω)) hZ.le)) (Nat.cast_nonneg _)
    · have := (R i).meas
      unfold lowerTest Ratios.lowerBet
      fun_prop
    · intro p
      have hslice : (fun y => lowerTest (R i) t Z (p, y)) =
          lowerTest (Ratios.slicePilot (R i) p) t Z := by
        funext y; unfold lowerTest Ratios.lowerBet Ratios.slicePilot; rfl
      rw [hslice]
      exact EValue.average fun j => (Ratios.slicePilot (R i) p).lowerBet_valid (href p i) hZ (ht j)
  have hL_anti : ∀ i {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω,
      lowerTest (R i) t z₂ ω ≤ lowerTest (R i) t z₁ ω := fun i {z₁ z₂} hz₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (R i).lowerBet_anti (ht j) hz₁ hle ω) (Nat.cast_nonneg _)
  have hU_ev : EValue (μ_pilot.prod μ_prod) (upperTestIndepChainsBiased Q P a η W) := by
    refine pilotFrozen_from_prod_evalue (μ_pilot := μ_pilot) (μ_prod := μ_prod) ?_ ?_ ?_
    · intro ω
      exact div_nonneg (Finset.sum_nonneg fun j _ =>
        div_nonneg (upperBetIndepChains_nonneg Q P (ha j) hW ω) (exp_pos _).le)
        (Nat.cast_nonneg _)
    · exact (Finset.measurable_fun_sum Finset.univ
        (f := fun j ω => upperBetIndepChains Q P (a j) W ω /
          exp ((1 / a j - 1) * Fintype.card κ * η))
        fun j _ => (upperBetIndepChains_measurable Q P (a j) W).div_const _).div_const _
    · intro p
      obtain ⟨sp⟩ := hbasin p
      have hslice : (fun y => upperTestIndepChainsBiased Q P a η W (p, y)) =
          upperTestIndepChainsBiased (Ratios.slicePilot Q p)
            (fun k => Ratios.slicePilot (P k) p) a η W := by
        funext y
        unfold upperTestIndepChainsBiased upperBetIndepChains chainBet Ratios.slicePilot
        rfl
      rw [hslice]
      exact EValue.average fun j => indepChains_upperBet_biased_evalue sp hW (ha j)
  have hU_mono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω,
      upperTestIndepChainsBiased Q P a η w₁ ω ≤ upperTestIndepChainsBiased Q P a η w₂ ω :=
    fun {w₁ w₂} hw₁ hle ω =>
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ =>
          div_le_div_of_nonneg_right (upperBetIndepChains_mono Q P (ha j) hw₁ hle ω)
            (exp_pos _).le)
        (Nat.cast_nonneg _)
  exact wrong_drop_of_evalues_ennreal hZ hW hL_ev hL_anti hU_ev hU_mono hα hβ hδ hl hu

end DependentWrongDrop

end Cascade.Transforms.BasinEvidence
