import Cascade.Kernels.MamsGeometry
import Cascade.Kernels.MamsInvariance
import Cascade.Metrics.FisherDamping
import Mathlib.Probability.Kernel.Invariance

/-!
# MAMS Symmetric Rapidity Saturation Guard & Frozen LAPS-Warmup Post-Warmup Invariance

Formalizes two high-leverage foundations for Moonshot #2 Phase-A `mams.rs` in Cascade:

1. **Symmetric Rapidity Saturation Guard & Involution-Preserving Gating
   (`mams_rapidity_guard_involution`, `guarded_proposal_involutive`, `guarded_mh_invariant`):**
   - Defines both the real-valued predicate
     `rapidityGuardOk η_max η_start η_end := |η_start| ≤ η_max ∧ |η_end| ≤ η_max`
     and the computable rational predicate `rapidityGuardOkRat`, proving exact equivalence.
   - Proves exact reversal invariance under the MAMS time-reversal rapidity map
     `(η_start, η_end) ↦ (-η_end, -η_start)` (as well as swap invariance
     `(η_start, η_end) ↦ (η_end, η_start)`), and exhibits a physically reachable (`δ = +2 > 0`)
     counterexample `(-17, -15)` showing why a naive one-sided guard (`|η_end| ≤ η_max`) breaks
     reversal symmetry.
   - Connects directly to `Cascade.mamsKick`, `Cascade.mamsKickRapidity`, and
     `Cascade.MamsGeometry.mamsKickBranchEquiv`: proves that for any unit velocity `u ∈ S^{d-1}`
     non-collinear with `e = mamsUnitForce f`, reversing the kicked velocity `u' = mamsKick f ε u`
     to `-u'` transforms `(η_start, η_end)` to `(-η_end, -η_start)` identically, and extends
     exact reversal symmetry across all `f, u` with `sqn u = 1` (including `f = 0` and exact
     measure-zero poles `u = ±e`).
   - Formalizes the exact `mams.rs` kick guard (`δ ≤ 1 ∨ rapidityGuardOk ...`, evaluated only on
     the `δ > 1` branch) lifted across all `2 m` kicks of an `m`-step Omelyan MN2 trajectory
     (`mamsMn2TrajGuard`), discharging both measurability (`hG_meas`) and trajectory-reversal
     symmetry (`hG_symm`) to prove `implemented_guard_invariant`.
   - Proves that gating any involutive proposal `T` by any `T`-symmetric predicate `G` preserves
     involutivity (`guarded_proposal_involutive`), preserves detailed balance and target
     invariance for standard involutive MH kernels (`guarded_mh_detailed_balance`,
     `guarded_mh_invariant`), AND preserves skew-involutivity, skew-detailed balance, and exact
     `(volume.withDensity ρ).prod (sphereUnif d)` invariance for MAMS MH kernels
     (`guarded_mams_proposal_involutive`, `guarded_mams_mh_invariant`,
     `guarded_mams_mn2_mh_invariant`, `implemented_guard_invariant`).

2. **Frozen-Parameter Post-Warmup Invariance after Arbitrary Measurable Warmup
   (`laps_warmup_frozen_mams_invariant`):**
   - Mirroring `Cascade.Metrics.FisherDamping`'s frozen-parameter post-warmup invariance pattern,
     packages a frozen MAMS tuning tuple `MamsFrozenParams d := (M, ε, L, ν)` (SPD mass/metric
     matrix `M`, step size `ε > 0`, macro-step count `L : ℕ`, momentum refresh parameter `ν ≥ 0`).
   - Proves that after ANY warmup procedure (such as unadjusted MCLMC/LAPS ensemble tuning
     selecting `(M, ε, L, ν)` deterministically from warmup history or measurably from a
     probability space of warmup randomness), freezing `(M, ε, L, ν)` and running `n` post-warmup
     Metropolis-adjusted MAMS steps preserves `π` under the explicit per-tuple invariance
     hypothesis `hK`.
   - **Scope note:** Stationarity of the post-warmup chain is proved for each frozen parameter
     tuple `(M, ε, L, ν)` under the explicit per-tuple invariance hypothesis `hK` (and for
     `laps_measurable_warmup_marginal_mams_invariant`, starting the post-warmup chain from `π`
     independently of the warmup draw `ω`), not stationarity of the unadjusted warmup endpoint
     or convergence from non-stationary initializations.

3. **Concrete Non-Vacuity Witnesses (`η_max = 16`):**
   - Concrete rational/real rapidity guard witnesses at `η_max = 16` (passing symmetric pair,
     failing symmetric pair, one-sided counterexample), concrete `d = 2` MAMS kick rapidity
     involution witness, and concrete guarded-involution & frozen-MAMS post-warmup witnesses.
-/

namespace Cascade.Kernels.MamsRapidityGuard

/-! ## Computable Rational Rapidity Saturation Guard -/

/-- Computable rational symmetric rapidity saturation guard checking
`|η_start| ≤ η_max && |η_end| ≤ η_max`. -/
def rapidityGuardOkRat (η_max η_start η_end : ℚ) : Bool :=
  decide (|η_start| ≤ η_max) && decide (|η_end| ≤ η_max)

end Cascade.Kernels.MamsRapidityGuard

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.Kernels.MamsRapidityGuard

open Cascade Cascade.MamsGeometry Cascade.MamsInvariance Cascade.Metrics.FisherDamping

/-! ## 1. Symmetric Rapidity Saturation Guard & MAMS Kick Reversal -/

/-- Symmetric rapidity saturation guard for a MAMS spherical kick transition:
both the pre-kick rapidity `η_start` and post-kick rapidity `η_end` must lie within
`[-η_max, η_max]`. -/
def rapidityGuardOk (η_max η_start η_end : ℝ) : Prop :=
  |η_start| ≤ η_max ∧ |η_end| ≤ η_max

/-- Exact equivalence between the computable rational guard `rapidityGuardOkRat` and
the real-valued predicate `rapidityGuardOk`. -/
theorem rapidityGuardOkRat_eq_true_iff (η_max η_start η_end : ℚ) :
    rapidityGuardOkRat η_max η_start η_end = true ↔
      rapidityGuardOk (η_max : ℝ) (η_start : ℝ) (η_end : ℝ) := by
  unfold rapidityGuardOkRat rapidityGuardOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  norm_cast

/-- Reversal symmetry of `rapidityGuardOk` under `(η_start, η_end) ↦ (-η_end, -η_start)`,
which is the exact transformation of kick rapidities under the MAMS velocity-flip involution
`(x, u) ↦ (x', -u')`. -/
theorem rapidityGuardOk_rev_iff (η_max η_start η_end : ℝ) :
    rapidityGuardOk η_max η_start η_end ↔ rapidityGuardOk η_max (-η_end) (-η_start) := by
  unfold rapidityGuardOk
  simp only [abs_neg, and_comm]

/-- Endpoint swap symmetry of `rapidityGuardOk`:
`rapidityGuardOk η_max η_start η_end ↔ rapidityGuardOk η_max η_end η_start`. -/
theorem rapidityGuardOk_swap_iff (η_max η_start η_end : ℝ) :
    rapidityGuardOk η_max η_start η_end ↔ rapidityGuardOk η_max η_end η_start := by
  unfold rapidityGuardOk
  exact and_comm

/-- Computable rational reversal symmetry: `rapidityGuardOkRat` is invariant under
`(η_start, η_end) ↦ (-η_end, -η_start)`. -/
theorem rapidityGuardOkRat_rev (η_max η_start η_end : ℚ) :
    rapidityGuardOkRat η_max (-η_end) (-η_start) = rapidityGuardOkRat η_max η_start η_end := by
  unfold rapidityGuardOkRat
  simp only [abs_neg, Bool.and_comm]

/-- Negative control: a naive one-sided guard checking only `|η_end| ≤ η_max` is NOT
symmetric under time reversal `(η_start, η_end) ↦ (-η_end, -η_start)`, witnessed by the
physically reachable kick (`δ = +2 > 0`) at `η_max = 16`, `η_start = -17`, `η_end = -15`. -/
theorem oneSidedRapidityGuard_not_rev_symm :
    ∃ η_max η_start η_end : ℝ,
      η_start < η_end ∧ |η_end| ≤ η_max ∧ ¬ (|-η_start| ≤ η_max) := by
  refine ⟨16, -17, -15, by norm_num, ?_, ?_⟩ <;> norm_num

/-- Pre-kick rapidity `η_start(f, u) = ½ log(aHalf / bHalf)` matching `Cascade.mamsKickRapidity`
in `Cascade/Specs/Milestone3Spec.lean`, where `aHalf = ¼ ‖u + e‖²`, `bHalf = ¼ ‖u - e‖²`,
and `e = mamsUnitForce f`.

**Pole convention note (measure-zero set `u = ±e`):** In `mams.rs`, exact poles are accepted
explicitly without evaluating `log(a / b)`, whereas here the totalized `Real.log 0 = 0` yields
`mamsKickStartRapidity f u = 0` at `u = ±e`. Both conventions are reversal-symmetric on the
measure-zero pole set `{u = ±e}` (since `mamsKick` maps `{±e}` into `{±e}`). -/
def mamsKickStartRapidity {d : ℕ} (f u : Vec d) : ℝ :=
  let e := mamsUnitForce f
  let aHalf := (1 / 4 : ℝ) * sqn (fun i => u i + e i)
  let bHalf := (1 / 4 : ℝ) * sqn (fun i => u i - e i)
  (1 / 2 : ℝ) * Real.log (aHalf / bHalf)

/-- Post-kick rapidity `η_end(f, u, ε) = η_start(f, u) + δ(f, ε)` matching
`Cascade.mamsKickRapidity`. -/
def mamsKickEndRapidity {d : ℕ} (f u : Vec d) (ε : ℝ) : ℝ :=
  mamsKickStartRapidity f u + mamsKickDelta f ε

private lemma sqn_neg_add_eq_sub {d : ℕ} (u e : Vec d) :
    sqn (fun i => (-u) i + e i) = sqn (fun i => u i - e i) := by
  unfold sqn
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

private lemma sqn_neg_sub_eq_add {d : ℕ} (u e : Vec d) :
    sqn (fun i => (-u) i - e i) = sqn (fun i => u i + e i) := by
  unfold sqn
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

/-- Velocity reflection `u ↦ -u` negates the MAMS kick start rapidity identically. -/
theorem mamsKickStartRapidity_neg {d : ℕ} (f u : Vec d) :
    mamsKickStartRapidity f (-u) = -mamsKickStartRapidity f u := by
  have hlog : ∀ a b : ℝ, Real.log (b / a) = -Real.log (a / b) := fun a b => by
    rw [← Real.log_inv, inv_div]
  unfold mamsKickStartRapidity
  dsimp only
  rw [sqn_neg_add_eq_sub, sqn_neg_sub_eq_add, hlog]
  ring

private lemma half_log_one_add_tanh_div_one_sub_tanh (η : ℝ) :
    (1 / 2 : ℝ) * Real.log (((1 + Real.tanh η) / 2) / ((1 - Real.tanh η) / 2)) = η := by
  have hc : 0 < Real.cosh η := Real.cosh_pos η
  have hratio : ((1 + Real.tanh η) / 2) / ((1 - Real.tanh η) / 2) = Real.exp (2 * η) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsum : Real.cosh η + Real.sinh η = Real.exp η := Real.cosh_add_sinh η
    have hdiff : Real.cosh η - Real.sinh η = Real.exp (-η) := Real.cosh_sub_sinh η
    have h1 : 1 + Real.sinh η / Real.cosh η = Real.exp η / Real.cosh η := by
      field_simp [hc.ne']
      linarith
    have h2 : 1 - Real.sinh η / Real.cosh η = Real.exp (-η) / Real.cosh η := by
      field_simp [hc.ne']
      linarith
    rw [h1, h2]
    have hexp_ne : Real.exp (-η) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc.ne', hexp_ne]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hratio, Real.log_exp]
  ring

private lemma mamsKickStartRapidity_eq_half_log_alignment {d : ℕ} {f u : Vec d}
    (hf : sqn f ≠ 0) (hu : sqn u = 1) :
    mamsKickStartRapidity f u =
      (1 / 2 : ℝ) * Real.log (((1 + vecDot (mamsUnitForce f) u) / 2) /
        ((1 - vecDot (mamsUnitForce f) u) / 2)) := by
  have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
  have hadd : (1 / 4 : ℝ) * sqn (fun i => u i + mamsUnitForce f i) =
      (1 + vecDot (mamsUnitForce f) u) / 2 := by
    have h := sqn_linear_comb 1 1 u (mamsUnitForce f)
    simp only [one_pow, one_mul, mul_one, hu, he, vecDot_comm u (mamsUnitForce f)] at h
    rw [h]
    ring
  have hsub : (1 / 4 : ℝ) * sqn (fun i => u i - mamsUnitForce f i) =
      (1 - vecDot (mamsUnitForce f) u) / 2 := by
    have h := sqn_linear_comb 1 (-1) u (mamsUnitForce f)
    simp only [one_pow, neg_sq, one_mul, neg_mul, mul_neg, mul_one, hu, he,
      vecDot_comm u (mamsUnitForce f)] at h
    have hfun : (fun i => u i - mamsUnitForce f i) = (fun i => u i + -mamsUnitForce f i) := by
      funext i; ring
    rw [hfun, h]
    ring
  unfold mamsKickStartRapidity
  dsimp only
  rw [hadd, hsub]

/-- Exact alignment after a MAMS spherical kick: `⟨e, mamsKick f ε u⟩ = tanh(η_end(f, u, ε))`
whenever `f ≠ 0`, `‖u‖ = 1`, and `|⟨e, u⟩| < 1`. -/
theorem vecDot_mamsUnitForce_mamsKick {d : ℕ} (hd : 2 ≤ d) (f u : Vec d) (ε : ℝ)
    (hf : sqn f ≠ 0) (hu : sqn u = 1) (hlt : |vecDot (mamsUnitForce f) u| < 1) :
    vecDot (mamsUnitForce f) (mamsKick f ε u) = Real.tanh (mamsKickEndRapidity f u ε) := by
  have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
  have hbr : (mamsKickRapidity f ε u).1 = mamsKick f ε u :=
    congrArg Prod.fst (MamsGeometry.mamsKickBranchEquiv hd f u ε hf hu hlt)
  rw [← hbr]
  unfold mamsKickRapidity mamsKickEndRapidity mamsKickStartRapidity
  dsimp only
  set e := mamsUnitForce f
  set c := vecDot e u
  set uPerp : Vec d := fun i => u i - c * e i
  have hperp : vecDot e uPerp = 0 := by
    dsimp only [uPerp]
    rw [vecDot_sub_right, vecDot_smul_right, vecDot_self, he]
    ring
  rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hperp, vecDot_self, he]
  ring

/-- After a MAMS spherical kick `u' = mamsKick f ε u`, the start rapidity at `u'` equals
`mamsKickEndRapidity f u ε`. -/
theorem mamsKickStartRapidity_after_kick {d : ℕ} (hd : 2 ≤ d) (f u : Vec d) (ε : ℝ)
    (hf : sqn f ≠ 0) (hu : sqn u = 1) (hlt : |vecDot (mamsUnitForce f) u| < 1) :
    mamsKickStartRapidity f (mamsKick f ε u) = mamsKickEndRapidity f u ε := by
  have hu' : sqn (mamsKick f ε u) = 1 := MamsGeometry.mamsKickNormOne hd f u ε hu
  rw [mamsKickStartRapidity_eq_half_log_alignment hf hu',
    vecDot_mamsUnitForce_mamsKick hd f u ε hf hu hlt,
    half_log_one_add_tanh_div_one_sub_tanh]

/-- Under the MAMS kick velocity-flip involution `u ↦ -mamsKick f ε u`, the forward rapidity
pair `(η_start, η_end)` transforms to `(-η_end, -η_start)` identically. -/
theorem mamsKick_rapidity_rev {d : ℕ} (hd : 2 ≤ d) (f u : Vec d) (ε : ℝ)
    (hf : sqn f ≠ 0) (hu : sqn u = 1) (hlt : |vecDot (mamsUnitForce f) u| < 1) :
    let uRev := -mamsKick f ε u
    mamsKickStartRapidity f uRev = -mamsKickEndRapidity f u ε ∧
      mamsKickEndRapidity f uRev ε = -mamsKickStartRapidity f u := by
  intro uRev
  have hstart : mamsKickStartRapidity f uRev = -mamsKickEndRapidity f u ε := by
    dsimp only [uRev]
    rw [mamsKickStartRapidity_neg, mamsKickStartRapidity_after_kick hd f u ε hf hu hlt]
  refine ⟨hstart, ?_⟩
  unfold mamsKickEndRapidity at hstart ⊢
  linarith

/-- Main rapidity-guard involution theorem (`mams_rapidity_guard_involution`):
the symmetric rapidity saturation guard `rapidityGuardOk η_max η_start η_end` is invariant
both abstractly under `(η_start, η_end) ↦ (-η_end, -η_start)` AND concretely under the
MAMS spherical kick velocity-flip involution `u ↦ -mamsKick f ε u`. -/
theorem mams_rapidity_guard_involution {d : ℕ} (hd : 2 ≤ d) (f u : Vec d) (ε η_max : ℝ)
    (hf : sqn f ≠ 0) (hu : sqn u = 1) (hlt : |vecDot (mamsUnitForce f) u| < 1) :
    let uRev := -mamsKick f ε u
    rapidityGuardOk η_max (mamsKickStartRapidity f u) (mamsKickEndRapidity f u ε) ↔
      rapidityGuardOk η_max (mamsKickStartRapidity f uRev) (mamsKickEndRapidity f uRev ε) := by
  intro uRev
  obtain ⟨h1, h2⟩ := mamsKick_rapidity_rev hd f u ε hf hu hlt
  rw [h1, h2]
  exact rapidityGuardOk_rev_iff η_max (mamsKickStartRapidity f u) (mamsKickEndRapidity f u ε)

/-! ## 2. Involution-Symmetric Gating Preserves Involutivity & MH Invariance -/

/-- Guarded proposal obtained by gating an involutive proposal `T` by a predicate `G`:
executes `T z` when `G z` holds and stays at `z` (forced rejection) otherwise. -/
def guardedProposal {α : Type*} (G : α → Prop) [DecidablePred G] (T : α → α) (z : α) : α :=
  if G z then T z else z

/-- Gating an involutive proposal `T` by any `T`-symmetric predicate `G` preserves
exact involutivity. -/
theorem guarded_proposal_involutive {α : Type*} (G : α → Prop) [DecidablePred G] (T : α → α)
    (hT : Function.Involutive T) (hG : ∀ z, G (T z) ↔ G z) :
    Function.Involutive (guardedProposal G T) := by
  intro z
  unfold guardedProposal
  by_cases hz : G z
  · have hTz : G (T z) := (hG z).mpr hz
    simp [hz, hTz, hT z]
  · simp [hz]

/-- Standard involutive Metropolis-Hastings expectation operator with target density `ρ`
and guarded proposal gated by `G` (accept `T z` with probability `mhAlpha (ρ z) (ρ (T z))`
when `G z` holds; force rejection to `z` when `¬ G z`). -/
def guardedMhExpect {α : Type*} (G : α → Prop) [DecidablePred G]
    (ρ : α → ℝ≥0∞) (T : α → α) (f : α → ℝ≥0∞) (z : α) : ℝ≥0∞ :=
  let α_acc := if G z then mhAlpha (ρ z) (ρ (T z)) else 0
  α_acc * f (T z) + (1 - α_acc) * f z

private lemma mhAlpha_mul_self_guard {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    mhAlpha a b * a = min a b := by
  unfold mhAlpha
  by_cases ha0 : a = 0
  · subst ha0; simp
  · simp only [ha0, ↓reduceIte]
    have hdiv : (b / a) * a = b := ENNReal.div_mul_cancel ha0 ha
    by_cases hle : a ≤ b
    · have h1 : 1 ≤ b / a := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl ha), one_mul]
        exact hle
      rw [min_eq_left h1, one_mul, min_eq_left hle]
    · have hlt : b ≤ a := le_of_not_ge hle
      have h2 : b / a ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl ha), one_mul]
        exact hlt
      rw [min_eq_right h2, hdiv, min_eq_right hlt]

private lemma one_sub_mhAlpha_mul_self_guard {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (1 - mhAlpha a b) * a = a - min a b := by
  rw [ENNReal.sub_mul (fun _ _ => ha), one_mul, mhAlpha_mul_self_guard ha]

private lemma measurable_mhAlpha_guard :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => mhAlpha p.1 p.2 := by
  unfold mhAlpha
  have hset : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  exact Measurable.ite hset measurable_const
    (measurable_const.min (measurable_snd.div measurable_fst))

/-- Exact detailed balance for a guarded involutive Metropolis-Hastings kernel:
if `T` is a `μ`-preserving involution and `G` is a measurable `T`-symmetric guard, then
`guardedMhExpect G ρ T` satisfies exact detailed balance against `μ.withDensity ρ`. -/
theorem guarded_mh_detailed_balance {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : α → Prop) [DecidablePred G] (hG_meas : MeasurableSet {z | G z})
    (ρ : α → ℝ≥0∞) (hρ : Measurable ρ) (hρTop : ∀ z, ρ z ≠ ⊤)
    (T : α → α) (hT_mp : MeasurePreserving T μ μ) (hT_invol : Function.Involutive T)
    (hG_symm : ∀ z, G (T z) ↔ G z)
    (f g : α → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z, f z * guardedMhExpect G ρ T g z ∂(μ.withDensity ρ) =
      ∫⁻ z, g z * guardedMhExpect G ρ T f z ∂(μ.withDensity ρ) := by
  have hα_meas : Measurable (fun z : α => if G z then mhAlpha (ρ z) (ρ (T z)) else 0) :=
    Measurable.ite hG_meas (measurable_mhAlpha_guard.comp (hρ.prodMk (hρ.comp hT_mp.measurable)))
      measurable_const
  have hM_step : ∀ {h : α → ℝ≥0∞}, Measurable h → Measurable (guardedMhExpect G ρ T h) := by
    intro h hh
    unfold guardedMhExpect
    exact (hα_meas.mul (hh.comp hT_mp.measurable)).add ((measurable_const.sub hα_meas).mul hh)
  have hfg_meas : Measurable (fun z : α => f z * guardedMhExpect G ρ T g z) :=
    hf.mul (hM_step hg)
  have hgf_meas : Measurable (fun z : α => g z * guardedMhExpect G ρ T f z) :=
    hg.mul (hM_step hf)
  rw [lintegral_withDensity_eq_lintegral_mul μ hρ hfg_meas,
    lintegral_withDensity_eq_lintegral_mul μ hρ hgf_meas]
  have hsplit : ∀ (u v : α → ℝ≥0∞) (z : α),
      ρ z * (u z * guardedMhExpect G ρ T v z) =
        (if G z then min (ρ z) (ρ (T z)) else 0) * (u z * v (T z)) +
        (ρ z - (if G z then min (ρ z) (ρ (T z)) else 0)) * (u z * v z) := by
    intro u v z
    unfold guardedMhExpect
    by_cases hz : G z
    · simp only [hz, ↓reduceIte]
      calc
        ρ z * (u z * (mhAlpha (ρ z) (ρ (T z)) * v (T z) +
            (1 - mhAlpha (ρ z) (ρ (T z))) * v z))
            = (mhAlpha (ρ z) (ρ (T z)) * ρ z) * (u z * v (T z)) +
              ((1 - mhAlpha (ρ z) (ρ (T z))) * ρ z) * (u z * v z) := by ring
        _ = min (ρ z) (ρ (T z)) * (u z * v (T z)) +
              (ρ z - min (ρ z) (ρ (T z))) * (u z * v z) := by
            rw [mhAlpha_mul_self_guard (hρTop z), one_sub_mhAlpha_mul_self_guard (hρTop z)]
    · simp only [hz, ↓reduceIte, zero_mul, tsub_zero, one_mul, zero_add]
  simp only [Pi.mul_apply]
  simp_rw [hsplit]
  have hmin_meas : Measurable (fun z : α => if G z then min (ρ z) (ρ (T z)) else 0) :=
    Measurable.ite hG_meas (hρ.min (hρ.comp hT_mp.measurable)) measurable_const
  have hacc_fg : Measurable (fun z : α =>
      (if G z then min (ρ z) (ρ (T z)) else 0) * (f z * g (T z))) :=
    hmin_meas.mul (hf.mul (hg.comp hT_mp.measurable))
  have hacc_gf : Measurable (fun z : α =>
      (if G z then min (ρ z) (ρ (T z)) else 0) * (g z * f (T z))) :=
    hmin_meas.mul (hg.mul (hf.comp hT_mp.measurable))
  rw [lintegral_add_left hacc_fg, lintegral_add_left hacc_gf]
  congr 1
  · have hcomp := hT_mp.lintegral_comp hacc_gf
    rw [← hcomp]
    refine lintegral_congr fun z => ?_
    have hGz : G (T z) ↔ G z := hG_symm z
    by_cases hz : G z
    · have hTz : G (T z) := hGz.mpr hz
      simp only [hz, hTz, ↓reduceIte, hT_invol z, min_comm]
      ring
    · have hTz : ¬ G (T z) := mt hGz.mp hz
      simp [hz, hTz]
  · refine lintegral_congr fun z => ?_
    ring

/-- Target invariance of a guarded involutive Metropolis-Hastings kernel:
gating a `μ`-preserving involution `T` by any measurable `T`-symmetric predicate `G`
leaves `μ.withDensity ρ` strictly invariant. -/
theorem guarded_mh_invariant {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : α → Prop) [DecidablePred G] (hG_meas : MeasurableSet {z | G z})
    (ρ : α → ℝ≥0∞) (hρ : Measurable ρ) (hρTop : ∀ z, ρ z ≠ ⊤)
    (T : α → α) (hT_mp : MeasurePreserving T μ μ) (hT_invol : Function.Involutive T)
    (hG_symm : ∀ z, G (T z) ↔ G z) :
    IsInvariantOp (μ.withDensity ρ) (guardedMhExpect G ρ T) := by
  intro f hf
  have hdb := guarded_mh_detailed_balance G hG_meas ρ hρ hρTop T hT_mp hT_invol hG_symm
    (fun _ => 1) f measurable_const hf
  have hconst : ∀ z : α, guardedMhExpect G ρ T (fun _ => 1) z = 1 := by
    intro z
    unfold guardedMhExpect
    by_cases hz : G z
    · simp only [hz, ↓reduceIte, mul_one]
      have hle : mhAlpha (ρ z) (ρ (T z)) ≤ 1 := by
        unfold mhAlpha
        split_ifs
        · exact zero_le_one
        · exact min_le_left _ _
      exact add_tsub_cancel_of_le hle
    · simp [hz]
  simpa [hconst] using hdb

/-! ### Guarded MAMS Skew-Detailed Balance & MN2 Trajectory Invariance -/

/-- Guarded MAMS proposal map on `Vec d × Vec d`: applies `Φ` when `G z` holds and
falls back to pure velocity reversal `velFlip z` (forced rejection) when `¬ G z`. -/
def guardedMamsMap {d : ℕ} (G : Vec d × Vec d → Prop) [DecidablePred G]
    (Φ : Vec d × Vec d → Vec d × Vec d) (z : Vec d × Vec d) : Vec d × Vec d :=
  if G z then Φ z else velFlip z

/-- Guarded MAMS log-Jacobian: `lj z` when `G z` holds, `0` when rejected by the guard. -/
def guardedMamsLogJac {d : ℕ} (G : Vec d × Vec d → Prop) [DecidablePred G]
    (lj : Vec d × Vec d → ℝ) (z : Vec d × Vec d) : ℝ :=
  if G z then lj z else 0

/-- Guarded MAMS skew-involutive proposal preserves skew-involutivity and opposite
log-Jacobian on `S^{d-1}` whenever the guard `G` is symmetric under `velFlip ∘ Φ`. -/
theorem guarded_mams_proposal_involutive {d : ℕ}
    (G : Vec d × Vec d → Prop) [DecidablePred G]
    (Φ : Vec d × Vec d → Vec d × Vec d) (lj : Vec d × Vec d → ℝ)
    (hRev : ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      velFlip (Φ (velFlip (Φ z))) = z ∧ lj (velFlip (Φ z)) = -lj z)
    (hG : ∀ z : Vec d × Vec d, sqn z.2 = 1 → (G (velFlip (Φ z)) ↔ G z)) :
    ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      velFlip (guardedMamsMap G Φ (velFlip (guardedMamsMap G Φ z))) = z ∧
        guardedMamsLogJac G lj (velFlip (guardedMamsMap G Φ z)) = -guardedMamsLogJac G lj z := by
  intro z hz
  have hvf : ∀ w : Vec d × Vec d, velFlip (velFlip w) = w := fun ⟨x, u⟩ => by simp [velFlip]
  unfold guardedMamsMap guardedMamsLogJac
  by_cases hGz : G z
  · have hGrev : G (velFlip (Φ z)) := (hG z hz).mpr hGz
    simp only [hGz, hGrev, ↓reduceIte]
    exact hRev z hz
  · simp [hGz, hvf z]

/-- Guarded MAMS Metropolis-Hastings expectation operator on `ℝ^d × S^{d-1}`:
when `G z` holds, executes the standard MAMS accept/reject kernel (accept `Φ z` with
probability `mhAlpha (ρ z.1) (ρ (Φ z).1 · exp(lj z))`, else flip to `velFlip z`);
when `¬ G z`, forces rejection to `velFlip z` (acceptance probability `0`). -/
def guardedMamsMhExpect {d : ℕ} (G : Vec d × Vec d → Prop) [DecidablePred G]
    (ρ : Vec d → ℝ≥0∞) (Φ : Vec d × Vec d → Vec d × Vec d) (lj : Vec d × Vec d → ℝ)
    (f : Vec d × Vec d → ℝ≥0∞) (z : Vec d × Vec d) : ℝ≥0∞ :=
  let α_acc := if G z then mhAlpha (ρ z.1) (ρ (Φ z).1 * ENNReal.ofReal (Real.exp (lj z))) else 0
  α_acc * f (Φ z) + (1 - α_acc) * f (velFlip z)

private lemma isProbabilityMeasure_sphereUnif_guard (d : ℕ) :
    IsProbabilityMeasure (sphereUnif d) := by
  have hstd : IsProbabilityMeasure (stdGaussMeasure d) := by
    constructor
    simp [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Normalization.lintegral_gaussStd d]
  have hrad : Measurable (radProj : Vec d → Vec d) := by
    unfold radProj euclNorm sqn
    exact measurable_pi_iff.2 fun i =>
      (Real.continuous_sqrt.measurable.comp (by fun_prop)).inv.mul (measurable_pi_apply i)
  constructor
  rw [sphereUnif, Measure.map_apply hrad MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma ae_prod_sphereUnif_sqn_one {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)), sqn xu.2 = 1 := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif_guard d
  have hstd : IsProbabilityMeasure (stdGaussMeasure d) := by
    constructor
    simp [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Normalization.lintegral_gaussStd d]
  have hsqn : Measurable (sqn : Vec d → ℝ) := by unfold sqn; fun_prop
  have hrad : Measurable (radProj : Vec d → Vec d) := by
    unfold radProj euclNorm sqn
    exact measurable_pi_iff.2 fun i =>
      (Real.continuous_sqrt.measurable.comp (by fun_prop)).inv.mul (measurable_pi_apply i)
  have hvol0 : (volume : Measure (Vec d)) {0} = 0 := by
    have hpi : (volume : Measure (Vec d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
    rw [hpi, show ({0} : Set (Vec d)) = Set.univ.pi (fun _ : Fin d => ({0} : Set ℝ)) by
      ext v; simp [funext_iff]]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
  have hae_sph : ∀ᵐ u ∂(sphereUnif d), sqn u = 1 := by
    unfold sphereUnif
    rw [ae_map_iff hrad.aemeasurable (measurableSet_eq_fun hsqn measurable_const)]
    have hzero : (stdGaussMeasure d) {0} = 0 := by
      unfold stdGaussMeasure
      rw [withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.2 hvol0]
      simp
    have hne : ∀ᵐ v ∂(stdGaussMeasure d), v ≠ 0 := by
      rw [ae_iff]
      simpa [Set.ofPred_eq_eq_singleton] using hzero
    filter_upwards [hne] with v hv
    exact sqn_radProj ((sqn_pos_iff v).mpr hv).ne'
  rw [ae_iff]
  have hset : {xu : Vec d × Vec d | ¬ sqn xu.2 = 1} = Set.univ ×ˢ {u : Vec d | ¬ sqn u = 1} := by
    ext xu; simp
  rw [hset, Measure.prod_prod, ae_iff.1 hae_sph, mul_zero]

private lemma lintegral_withDensity_prod_sphereUnif_guard {d : ℕ} {ρ : Vec d → ℝ≥0∞}
    (hρ : Measurable ρ) {H : Vec d × Vec d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ xu, H xu ∂((volume.withDensity ρ).prod (sphereUnif d)) =
      ∫⁻ xu, ρ xu.1 * H xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif_guard d
  rw [lintegral_prod _ hH.aemeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ hH.lintegral_prod_right']
  have hprod_meas : Measurable (fun xu : Vec d × Vec d => ρ xu.1 * H xu) :=
    (hρ.comp measurable_fst).mul hH
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  have hHx : Measurable (fun u : Vec d => H (x, u)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hHx]

private lemma velFlip_measurePreserving_guard (d : ℕ) :
    MeasurePreserving (velFlip (d := d))
      ((volume : Measure (Vec d)).prod (sphereUnif d))
      ((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif_guard d
  have hneg_orth : ((-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) * (-1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simp
  have hneg_mp : MeasurePreserving (fun u : Vec d => -u) (sphereUnif d) (sphereUnif d) := by
    have h := MamsGeometry.mamsOrthogonalInvariant (-1 : Matrix (Fin d) (Fin d) ℝ) hneg_orth
    have heq : (fun u : Vec d => (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) = fun u : Vec d => -u := by
      funext u
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rwa [heq] at h
  exact (MeasurePreserving.id (volume : Measure (Vec d))).prod hneg_mp

/-- Exact skew-detailed balance & target invariance for ANY guarded MAMS proposal `(Φ, lj)`
with an involution-symmetric measurable guard `G` (`G (velFlip (Φ z)) ↔ G z` on `S^{d-1}`). -/
theorem guarded_mams_mh_invariant {d : ℕ} (hd : 2 ≤ d)
    (G : Vec d × Vec d → Prop) [DecidablePred G] (hG_meas : MeasurableSet {z | G z})
    (ρ : Vec d → ℝ≥0∞) (hρ : Measurable ρ) (hρTop : ∀ x, ρ x ≠ ⊤)
    (Φ : Vec d × Vec d → Vec d × Vec d) (hΦ_meas : Measurable Φ)
    (lj : Vec d × Vec d → ℝ) (hlj_meas : Measurable lj)
    (hRev : ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      velFlip (Φ (velFlip (Φ z))) = z ∧ lj (velFlip (Φ z)) = -lj z)
    (hJac : ∀ g : Vec d × Vec d → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (Φ z) * ENNReal.ofReal (Real.exp (lj z))
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ z, g z ∂((volume : Measure (Vec d)).prod (sphereUnif d)))
    (hG_symm : ∀ z : Vec d × Vec d, sqn z.2 = 1 → (G (velFlip (Φ z)) ↔ G z)) :
    IsInvariantOp ((volume.withDensity ρ).prod (sphereUnif d))
      (guardedMamsMhExpect G ρ Φ lj) := by
  intro f hf
  set μ0 : Measure (Vec d × Vec d) := (volume : Measure (Vec d)).prod (sphereUnif d)
  set J : Vec d × Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (lj z))
  set Ψ : Vec d × Vec d → Vec d × Vec d := fun z => velFlip (Φ z)
  have hvf_meas : Measurable (velFlip (d := d)) := measurable_fst.prodMk measurable_snd.neg
  have hvf_invol : ∀ w : Vec d × Vec d, velFlip (velFlip w) = w := fun ⟨x, u⟩ => by simp [velFlip]
  have hJ_meas : Measurable J := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hlj_meas)
  have hvel_mp := velFlip_measurePreserving_guard d
  have hΨ_jac : ∀ g : Vec d × Vec d → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (Ψ z) * J z ∂μ0 = ∫⁻ z, g z ∂μ0 := by
    intro g hg
    rw [hJac (fun z => g (velFlip z)) (hg.comp hvf_meas)]
    exact hvel_mp.lintegral_comp hg
  have hα_meas : Measurable (fun z : Vec d × Vec d =>
      if G z then mhAlpha (ρ z.1) (ρ (Φ z).1 * J z) else 0) :=
    Measurable.ite hG_meas
      (measurable_mhAlpha_guard.comp
        ((hρ.comp measurable_fst).prodMk ((hρ.comp (measurable_fst.comp hΦ_meas)).mul hJ_meas)))
      measurable_const
  have hstep_meas : Measurable (guardedMamsMhExpect G ρ Φ lj f) := by
    unfold guardedMamsMhExpect
    exact (hα_meas.mul (hf.comp hΦ_meas)).add
      ((measurable_const.sub hα_meas).mul (hf.comp hvf_meas))
  rw [lintegral_withDensity_prod_sphereUnif_guard hρ hstep_meas,
    lintegral_withDensity_prod_sphereUnif_guard hρ hf]
  have hsplit : ∀ z : Vec d × Vec d,
      ρ z.1 * guardedMamsMhExpect G ρ Φ lj f z =
        (if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0) * f (Φ z) +
        (ρ z.1 - (if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0)) * f (velFlip z) := by
    intro z
    unfold guardedMamsMhExpect
    by_cases hz : G z
    · simp only [hz, ↓reduceIte]
      rw [mul_add, ← mul_assoc, mul_comm (ρ z.1) (mhAlpha _ _),
        mhAlpha_mul_self_guard (hρTop z.1), ← mul_assoc, mul_comm (ρ z.1) (1 - mhAlpha _ _),
        one_sub_mhAlpha_mul_self_guard (hρTop z.1)]
    · simp only [hz, ↓reduceIte, zero_mul, tsub_zero, one_mul, zero_add]
  simp_rw [hsplit]
  have hm_gmin : Measurable (fun z : Vec d × Vec d =>
      if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0) :=
    Measurable.ite hG_meas
      ((hρ.comp measurable_fst).min ((hρ.comp (measurable_fst.comp hΦ_meas)).mul hJ_meas))
      measurable_const
  have hm_acc : Measurable (fun z : Vec d × Vec d =>
      (if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0) * f (Φ z)) :=
    hm_gmin.mul (hf.comp hΦ_meas)
  have hm_acc_flip : Measurable (fun z : Vec d × Vec d =>
      (if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0) * f (velFlip z)) :=
    hm_gmin.mul (hf.comp hvf_meas)
  rw [lintegral_add_left hm_acc]
  have hacc_eq :
      ∫⁻ z, (if G z then min (ρ z.1) (ρ (Φ z).1 * J z) else 0) * f (Φ z) ∂μ0 =
        ∫⁻ w, (if G w then min (ρ w.1) (ρ (Φ w).1 * J w) else 0) * f (velFlip w) ∂μ0 := by
    rw [← hΨ_jac (fun w =>
      (if G w then min (ρ w.1) (ρ (Φ w).1 * J w) else 0) * f (velFlip w)) hm_acc_flip]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_prod_sphereUnif_sqn_one hd] with z hz
    have hrev := hRev z hz
    have hGz := hG_symm z hz
    by_cases hG_hold : G z
    · have hG_psi : G (Ψ z) := hGz.mpr hG_hold
      simp only [hG_hold, hG_psi, ↓reduceIte]
      have hΨ_invol : Ψ (Ψ z) = z := hrev.1
      have hΦ_Ψ : Φ (Ψ z) = velFlip z := by
        have h := congrArg velFlip hΨ_invol
        simpa [Ψ, hvf_invol] using h
      have hJ_mul : J (Ψ z) * J z = 1 := by
        simp only [J, Ψ]
        rw [hrev.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      have hmin_mul : ∀ a b c : ℝ≥0∞, min a b * c = min (a * c) (b * c) := by
        intro a b c
        rcases le_total a b with h | h
        · rw [min_eq_left h, min_eq_left (by gcongr)]
        · rw [min_eq_right h, min_eq_right (by gcongr)]
      have hΨ_fst : (Ψ z).1 = (Φ z).1 := rfl
      have hvel_Ψ : velFlip (Ψ z) = Φ z := hvf_invol (Φ z)
      have hΦ_Ψ_fst : (Φ (Ψ z)).1 = z.1 := by rw [hΦ_Ψ]; rfl
      rw [hΨ_fst, hvel_Ψ, hΦ_Ψ_fst]
      calc
        min (ρ z.1) (ρ (Φ z).1 * J z) * f (Φ z)
            = min (ρ (Φ z).1 * J z) (ρ z.1 * (J (Ψ z) * J z)) * f (Φ z) := by
              rw [hJ_mul, mul_one, min_comm]
        _ = (min (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) * J z) * f (Φ z) := by
              rw [hmin_mul (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) (J z), mul_assoc]
        _ = min (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) * f (Φ z) * J z := by ring
    · have hG_psi : ¬ G (Ψ z) := mt hGz.mp hG_hold
      simp [hG_hold, hG_psi]
  rw [hacc_eq, ← lintegral_add_left hm_acc_flip]
  have hcomb : ∀ w : Vec d × Vec d,
      (if G w then min (ρ w.1) (ρ (Φ w).1 * J w) else 0) * f (velFlip w) +
        (ρ w.1 - (if G w then min (ρ w.1) (ρ (Φ w).1 * J w) else 0)) * f (velFlip w) =
      ρ (velFlip w).1 * f (velFlip w) := by
    intro w
    rw [← add_mul]
    have hle : (if G w then min (ρ w.1) (ρ (Φ w).1 * J w) else 0) ≤ ρ w.1 := by
      split_ifs
      · exact min_le_left _ _
      · exact bot_le
    rw [add_tsub_cancel_of_le hle]
    rfl
  simp_rw [hcomb]
  exact hvel_mp.lintegral_comp ((hρ.comp measurable_fst).mul hf)

private lemma measurable_mamsMn2Traj_guard {d : ℕ} {F : Vec d → Vec d} (hF : Measurable F)
    (lam ε : ℝ) : ∀ m : ℕ, Measurable (mamsMn2Traj F lam ε m) := by
  have hsqn : Measurable (sqn : Vec d → ℝ) := by unfold sqn; fun_prop
  have heucl : Measurable (euclNorm : Vec d → ℝ) := Real.continuous_sqrt.measurable.comp hsqn
  have hdot : Measurable (fun p : Vec d × Vec d => vecDot p.1 p.2) := by unfold vecDot; fun_prop
  have hrad : Measurable (radProj : Vec d → Vec d) :=
    measurable_pi_iff.2 fun i => heucl.inv.mul (measurable_pi_apply i)
  have hdrift : ∀ h : ℝ, Measurable (mamsDrift (d := d) h) := fun h => by
    unfold mamsDrift
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hkickPhase : Measurable (mamsKickPhase F ε) := by
    have hδ : Measurable (fun xu : Vec d × Vec d => mamsKickDelta (F xu.1) ε) :=
      (measurable_const.mul (heucl.comp (hF.comp measurable_fst))).div_const _
    have he : Measurable (fun xu : Vec d × Vec d => mamsUnitForce (F xu.1)) :=
      hrad.comp (hF.comp measurable_fst)
    have hc : Measurable (fun xu : Vec d × Vec d => vecDot (mamsUnitForce (F xu.1)) xu.2) :=
      hdot.comp (he.prodMk measurable_snd)
    have hden : Measurable (fun xu : Vec d × Vec d => mamsKickDenom (F xu.1) ε xu.2) :=
      (Real.continuous_cosh.measurable.comp hδ).add
        (hc.mul (Real.continuous_sinh.measurable.comp hδ))
    have hcoeff : Measurable (fun xu : Vec d × Vec d =>
        Real.sinh (mamsKickDelta (F xu.1) ε) +
          vecDot (mamsUnitForce (F xu.1)) xu.2 * (Real.cosh (mamsKickDelta (F xu.1) ε) - 1)) :=
      (Real.continuous_sinh.measurable.comp hδ).add
        (hc.mul ((Real.continuous_cosh.measurable.comp hδ).sub measurable_const))
    have hkick : Measurable (fun xu : Vec d × Vec d => mamsKick (F xu.1) ε xu.2) :=
      measurable_pi_iff.2 fun i =>
        (((measurable_pi_apply i).comp measurable_snd).add
          (hcoeff.mul ((measurable_pi_apply i).comp he))).div hden
    have hlj : Measurable (fun xu : Vec d × Vec d => mamsKickLogJac (F xu.1) ε xu.2) :=
      measurable_const.mul (Real.measurable_log.comp hden)
    exact (measurable_fst.prodMk hkick).prodMk hlj
  have hstep : Measurable (mamsMn2MacroStep F lam ε) := by
    set dEdge := lam * (2 * ε)
    set dMid := (1 - 2 * lam) * (2 * ε)
    have hk1 := hkickPhase.comp (hdrift dEdge)
    have hs3 := (hdrift dMid).comp (measurable_fst.comp hk1)
    have hk2 := hkickPhase.comp hs3
    have hs5 := (hdrift dEdge).comp (measurable_fst.comp hk2)
    exact hs5.prodMk ((measurable_snd.comp hk1).add (measurable_snd.comp hk2))
  intro m
  induction m with
  | zero => exact measurable_id.prodMk measurable_const
  | succ m ih =>
      have hm2 := ih.comp (measurable_fst.comp hstep)
      have heq : mamsMn2Traj F lam ε (m + 1) = fun xu =>
          ((mamsMn2Traj F lam ε m (mamsMn2MacroStep F lam ε xu).1).1,
           (mamsMn2MacroStep F lam ε xu).2 +
             (mamsMn2Traj F lam ε m (mamsMn2MacroStep F lam ε xu).1).2) := by
        funext xu; simp [mamsMn2Traj]
      rw [heq]
      exact (measurable_fst.comp hm2).prodMk ((measurable_snd.comp hstep).add (measurable_snd.comp hm2))

/-- Direct instantiation to `Cascade.mamsMn2Traj` from `MamsInvariance.lean`:
gating an `m`-step Omelyan MN2 MAMS trajectory by any measurable trajectory-reversal-symmetric
guard `G` (such as `rapidityGuardOk` across all kicks) leaves
`(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant. -/
theorem guarded_mams_mn2_mh_invariant {d : ℕ} (hd : 2 ≤ d)
    (G : Vec d × Vec d → Prop) [DecidablePred G] (hG_meas : MeasurableSet {z | G z})
    (ρ : Vec d → ℝ≥0∞) (hρ : Measurable ρ) (hρTop : ∀ x, ρ x ≠ ⊤)
    (F : Vec d → Vec d) (hF : Measurable F) (lam ε : ℝ) (m : ℕ)
    (hG_symm : ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      (G (velFlip (mamsMn2Traj F lam ε m z).1) ↔ G z)) :
    IsInvariantOp ((volume.withDensity ρ).prod (sphereUnif d))
      (guardedMamsMhExpect G ρ
        (fun z => (mamsMn2Traj F lam ε m z).1)
        (fun z => (mamsMn2Traj F lam ε m z).2)) := by
  have htraj := measurable_mamsMn2Traj_guard hF lam ε m
  exact guarded_mams_mh_invariant hd G hG_meas ρ hρ hρTop
    (fun z => (mamsMn2Traj F lam ε m z).1) (measurable_fst.comp htraj)
    (fun z => (mamsMn2Traj F lam ε m z).2) (measurable_snd.comp htraj)
    (fun z hz => MamsInvariance.mamsMn2Reversible hd F lam ε m z hz)
    (fun g hg => MamsInvariance.mamsMn2PushforwardJacobian hd F hF lam ε m g hg)
    hG_symm

/-! ### Exact `mams.rs` Trajectory Rapidity Guard (`δ ≤ 1` Branch Unguarded) -/

/-- Totalized pole behavior: at the exact poles `u = ±mamsUnitForce f`,
`mamsKickStartRapidity f u = 0`. -/
theorem mamsKickStartRapidity_pole {d : ℕ} (f u : Vec d)
    (h : u = mamsUnitForce f ∨ u = -mamsUnitForce f) :
    mamsKickStartRapidity f u = 0 := by
  unfold mamsKickStartRapidity
  rcases h with h | h <;> subst h <;> simp [sqn]

/-- Exact kick rapidity guard as implemented in `mams.rs` (`mams.rs:501–509, 663–671`):
the rapidity saturation check is evaluated only on the hyperbolic-rapidity branch `δ > 1`;
small-`δ` kicks (`δ ≤ 1`) are unguarded. -/
def mamsRustKickGuard {d : ℕ} (η_max ε : ℝ) (f u : Vec d) : Prop :=
  mamsKickDelta f ε ≤ 1 ∨
    rapidityGuardOk η_max (mamsKickStartRapidity f u) (mamsKickEndRapidity f u ε)

private lemma mamsKick_pole_of_not_lt_one {d : ℕ} (f u : Vec d) (hf : sqn f ≠ 0)
    (hu : sqn u = 1) (hc : ¬ |vecDot (mamsUnitForce f) u| < 1) :
    u = mamsUnitForce f ∨ u = -mamsUnitForce f := by
  have he : sqn (mamsUnitForce f) = 1 := sqn_radProj hf
  have hle := abs_vecDot_le_one he hu
  have h1 : |vecDot (mamsUnitForce f) u| = 1 := le_antisymm hle (not_lt.mp hc)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with h | h
  · left
    have hsq : sqn (fun i => u i - mamsUnitForce f i) = 0 := by
      have hs := sqn_sub_smul u (mamsUnitForce f) 1
      simp only [one_mul] at hs
      rw [hs, vecDot_comm, h, hu, he]
      norm_num
    funext i
    have hi := congrFun ((sqn_eq_zero_iff _).mp hsq) i
    simp at hi
    linarith
  · right
    have hsq : sqn (fun i => u i + mamsUnitForce f i) = 0 := by
      have hs := sqn_add_smul u (mamsUnitForce f) 1
      simp only [one_mul] at hs
      rw [hs, vecDot_comm, h, hu, he]
      norm_num
    funext i
    have hi := congrFun ((sqn_eq_zero_iff _).mp hsq) i
    simp at hi ⊢
    linarith

/-- Full reversal symmetry of `rapidityGuardOk` across all `f, u` with `sqn u = 1`
(covering `f = 0`, non-collinear `|⟨e, u⟩| < 1`, and exact poles `u = ±e`). -/
theorem mamsKick_rapidityGuardOk_rev_all {d : ℕ} (hd : 2 ≤ d) (η_max ε : ℝ) (f u : Vec d)
    (hu : sqn u = 1) :
    rapidityGuardOk η_max (mamsKickStartRapidity f (-mamsKick f ε u))
        (mamsKickEndRapidity f (-mamsKick f ε u) ε) ↔
      rapidityGuardOk η_max (mamsKickStartRapidity f u) (mamsKickEndRapidity f u ε) := by
  by_cases hf : sqn f = 0
  · have hf0 := (sqn_eq_zero_iff f).mp hf
    have h0 : ∀ v : Vec d, mamsKickStartRapidity f v = 0 := by
      intro v
      subst hf0
      by_cases hv : (1 / 4 : ℝ) * sqn v = 0
      · simp [mamsKickStartRapidity, mamsUnitForce, radProj]
      · simp only [mamsKickStartRapidity, mamsUnitForce, radProj, Pi.zero_apply, mul_zero,
          add_zero, sub_zero]
        rw [div_self hv]
        simp
    simp [mamsKickEndRapidity, h0]
  · by_cases hc : |vecDot (mamsUnitForce f) u| < 1
    · exact (mams_rapidity_guard_involution hd f u ε η_max hf hu hc).symm
    · have hp := mamsKick_pole_of_not_lt_one f u hf hu hc
      have hk1 := (MamsGeometry.mamsKickReversible hd f u ε hu).1
      set w := -mamsKick f ε u with hw
      have hwn : sqn w = 1 := by
        have h1 := MamsGeometry.mamsKickNormOne hd f u ε hu
        rw [hw]
        simpa [sqn] using h1
      have hcw : ¬ |vecDot (mamsUnitForce f) w| < 1 := by
        intro hlt
        have h := vecDot_mamsUnitForce_mamsKick hd f w ε hf hwn hlt
        rw [hk1, vecDot_neg_right] at h
        apply hc
        have ht := Real.abs_tanh_lt_one (mamsKickEndRapidity f w ε)
        rw [← h, abs_neg] at ht
        exact ht
      have hpw := mamsKick_pole_of_not_lt_one f w hf hwn hcw
      simp [mamsKickEndRapidity, mamsKickStartRapidity_pole f u hp,
        mamsKickStartRapidity_pole f w hpw]

/-- Exact reversal symmetry of the implemented `mams.rs` kick guard (`δ ≤ 1 ∨ rapidityGuardOk`)
for all `f, u` with `sqn u = 1`. -/
theorem mamsRustKickGuard_rev {d : ℕ} (hd : 2 ≤ d) (η_max ε : ℝ) (f u : Vec d) (hu : sqn u = 1) :
    mamsRustKickGuard η_max ε f (-mamsKick f ε u) ↔ mamsRustKickGuard η_max ε f u := by
  unfold mamsRustKickGuard
  rw [mamsKick_rapidityGuardOk_rev_all hd η_max ε f u hu]

/-- Single Omelyan MN2 step kick guard checking kick predicate `g` at both kicks of
`mamsMn2MacroStep F lam ε z`. -/
def mamsMn2StepGuard {d : ℕ} (g : Vec d → Vec d → Prop) (F : Vec d → Vec d) (lam ε : ℝ)
    (z : Vec d × Vec d) : Prop :=
  let s1 := mamsDrift (lam * (2 * ε)) z
  let s3 := mamsDrift ((1 - 2 * lam) * (2 * ε)) (s1.1, mamsKick (F s1.1) ε s1.2)
  g (F s1.1) s1.2 ∧ g (F s3.1) s3.2

/-- Multi-step Omelyan MN2 trajectory guard checking kick predicate `g` at all `2 m` kicks of
`mamsMn2Traj F lam ε m z`. -/
def mamsMn2TrajGuard {d : ℕ} (g : Vec d → Vec d → Prop) (F : Vec d → Vec d) (lam ε : ℝ) :
    ℕ → Vec d × Vec d → Prop
  | 0, _ => True
  | m + 1, z => mamsMn2StepGuard g F lam ε z ∧ mamsMn2TrajGuard g F lam ε m (mamsMn2MacroStep F lam ε z).1

private lemma mamsMn2TrajGuard_succ_right {d : ℕ} (g : Vec d → Vec d → Prop)
    (F : Vec d → Vec d) (lam ε : ℝ) (m : ℕ) :
    ∀ z, mamsMn2TrajGuard g F lam ε (m + 1) z ↔
      mamsMn2TrajGuard g F lam ε m z ∧
        mamsMn2StepGuard g F lam ε (mamsMn2Traj F lam ε m z).1 := by
  induction m with
  | zero =>
      intro z
      simp [mamsMn2TrajGuard, mamsMn2Traj]
  | succ m ih =>
      intro z
      rw [mamsMn2TrajGuard, ih]
      simp only [mamsMn2TrajGuard, mamsMn2Traj, and_assoc]

/-- Any kick-reversal-symmetric guard `g` yields a reversal-symmetric single MN2 step guard. -/
theorem mamsMn2StepGuard_rev {d : ℕ} (hd : 2 ≤ d) (g : Vec d → Vec d → Prop)
    (F : Vec d → Vec d) (lam ε : ℝ)
    (hg : ∀ f u : Vec d, sqn u = 1 → (g f (-mamsKick f ε u) ↔ g f u))
    (z : Vec d × Vec d) (hz : sqn z.2 = 1) :
    mamsMn2StepGuard g F lam ε (velFlip (mamsMn2MacroStep F lam ε z).1) ↔
      mamsMn2StepGuard g F lam ε z := by
  have hcancel : ∀ (h : ℝ) (x u : Vec d), (fun i => (x i + h * u i) + h * (-u) i) = x := by
    intro h x u
    funext i
    simp
  set x1 : Vec d := fun i => z.1 i + lam * (2 * ε) * z.2 i with hx1
  set k1 := mamsKick (F x1) ε z.2 with hk1
  set x2 : Vec d := fun i => x1 i + (1 - 2 * lam) * (2 * ε) * k1 i with hx2
  set k2 := mamsKick (F x2) ε k1 with hk2
  have hk1n : sqn k1 = 1 := MamsGeometry.mamsKickNormOne hd _ _ ε hz
  have hrev : mamsKick (F x2) ε (-k2) = -k1 := (MamsGeometry.mamsKickReversible hd (F x2) k1 ε hk1n).1
  have hL :
      mamsMn2StepGuard g F lam ε (velFlip (mamsMn2MacroStep F lam ε z).1) ↔
        (g (F x2) (-k2) ∧ g (F x1) (-k1)) := by
    have e1 :
        velFlip (mamsMn2MacroStep F lam ε z).1 =
          ((fun i => x2 i + lam * (2 * ε) * k2 i), -k2) := rfl
    rw [e1]
    unfold mamsMn2StepGuard mamsDrift
    simp only []
    have e2 :
        (fun i =>
            (x2 i + lam * (2 * ε) * k2 i + lam * (2 * ε) * (-k2) i) +
              (1 - 2 * lam) * (2 * ε) * (-k1) i) = x1 := by
      funext i
      simp [hx2]
    rw [hcancel, hrev, e2]
  rw [hL, hg _ _ hk1n, hg _ _ hz]
  have hR : mamsMn2StepGuard g F lam ε z ↔ (g (F x1) z.2 ∧ g (F x2) k1) := Iff.rfl
  rw [hR, and_comm]

/-- Any kick-reversal-symmetric guard `g` lifts to an `m`-step Omelyan MN2 trajectory guard
that is strictly symmetric under `velFlip ∘ mamsMn2Traj`. -/
theorem mamsMn2TrajGuard_rev {d : ℕ} (hd : 2 ≤ d) (g : Vec d → Vec d → Prop)
    (F : Vec d → Vec d) (lam ε : ℝ)
    (hg : ∀ f u : Vec d, sqn u = 1 → (g f (-mamsKick f ε u) ↔ g f u)) (m : ℕ) :
    ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      (mamsMn2TrajGuard g F lam ε m (velFlip (mamsMn2Traj F lam ε m z).1) ↔
        mamsMn2TrajGuard g F lam ε m z) := by
  have hvf : ∀ w : Vec d × Vec d, velFlip (velFlip w) = w := fun ⟨x, u⟩ => by simp [velFlip]
  induction m with
  | zero =>
      intro z _
      simp [mamsMn2TrajGuard]
  | succ m ih =>
      intro z hz
      have h1 : sqn (mamsMn2MacroStep F lam ε z).1.2 = 1 := by
        have h := MamsInvariance.mamsMn2NormOne hd F lam ε 1 z hz
        simpa [mamsMn2Traj] using h
      have hr := (MamsInvariance.mamsMn2Reversible hd F lam ε m _ h1).1
      have hr' := congrArg velFlip hr
      rw [hvf] at hr'
      have e :
          (mamsMn2Traj F lam ε (m + 1) z).1 =
            (mamsMn2Traj F lam ε m (mamsMn2MacroStep F lam ε z).1).1 := rfl
      rw [e, mamsMn2TrajGuard_succ_right, ih _ h1, hr',
        mamsMn2StepGuard_rev hd g F lam ε hg z hz, mamsMn2TrajGuard, and_comm]

/-- Discharges `hG_symm` for the exact implemented `mams.rs` trajectory guard across all
`2 m` kicks (including `f = 0` and exact poles). -/
theorem mamsRustTrajGuard_rev {d : ℕ} (hd : 2 ≤ d) (F : Vec d → Vec d) (lam ε η_max : ℝ) (m : ℕ) :
    ∀ z : Vec d × Vec d, sqn z.2 = 1 →
      (mamsMn2TrajGuard (mamsRustKickGuard η_max ε) F lam ε m (velFlip (mamsMn2Traj F lam ε m z).1) ↔
        mamsMn2TrajGuard (mamsRustKickGuard η_max ε) F lam ε m z) :=
  mamsMn2TrajGuard_rev hd _ F lam ε (fun f u hu => mamsRustKickGuard_rev hd η_max ε f u hu) m

/-- Measurability of the implemented `mams.rs` single-kick guard set. -/
theorem measurableSet_mamsRustKickGuard {d : ℕ} (η_max ε : ℝ) :
    MeasurableSet {p : Vec d × Vec d | mamsRustKickGuard η_max ε p.1 p.2} := by
  have hsqn : Measurable (sqn : Vec d → ℝ) := by unfold sqn; fun_prop
  have heucl : Measurable (euclNorm : Vec d → ℝ) := Real.continuous_sqrt.measurable.comp hsqn
  have hrad : Measurable (radProj : Vec d → Vec d) :=
    measurable_pi_iff.2 fun i => heucl.inv.mul (measurable_pi_apply i)
  have he : Measurable (fun p : Vec d × Vec d => mamsUnitForce p.1) := hrad.comp measurable_fst
  have hi : ∀ i, Measurable (fun p : Vec d × Vec d => mamsUnitForce p.1 i) :=
    fun i => (measurable_pi_apply i).comp he
  have h2 : ∀ i, Measurable (fun p : Vec d × Vec d => p.2 i) :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hstart : Measurable (fun p : Vec d × Vec d => mamsKickStartRapidity p.1 p.2) := by
    unfold mamsKickStartRapidity
    exact measurable_const.mul (Real.measurable_log.comp
      ((measurable_const.mul (hsqn.comp (measurable_pi_iff.2 fun i => (h2 i).add (hi i)))).div
        (measurable_const.mul (hsqn.comp (measurable_pi_iff.2 fun i => (h2 i).sub (hi i))))))
  have hdelta : Measurable (fun p : Vec d × Vec d => mamsKickDelta p.1 ε) :=
    (measurable_const.mul (heucl.comp measurable_fst)).div_const _
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  exact (measurableSet_le hdelta measurable_const).union
    ((measurableSet_le (habs.comp hstart) measurable_const).inter
      (measurableSet_le (habs.comp (hstart.add hdelta)) measurable_const))

private lemma measurable_mamsKick_guard {d : ℕ} (ε : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsKick p.1 ε p.2) := by
  have hsqn : Measurable (sqn : Vec d → ℝ) := by unfold sqn; fun_prop
  have heucl : Measurable (euclNorm : Vec d → ℝ) := Real.continuous_sqrt.measurable.comp hsqn
  have hdot : Measurable (fun p : Vec d × Vec d => vecDot p.1 p.2) := by unfold vecDot; fun_prop
  have hrad : Measurable (radProj : Vec d → Vec d) :=
    measurable_pi_iff.2 fun i => heucl.inv.mul (measurable_pi_apply i)
  have he : Measurable (fun p : Vec d × Vec d => mamsUnitForce p.1) := hrad.comp measurable_fst
  have hc := hdot.comp (he.prodMk measurable_snd)
  have hδ : Measurable (fun p : Vec d × Vec d => mamsKickDelta p.1 ε) :=
    (measurable_const.mul (heucl.comp measurable_fst)).div_const _
  have hch := Real.continuous_cosh.measurable.comp hδ
  have hsh := Real.continuous_sinh.measurable.comp hδ
  exact measurable_pi_iff.2 fun i =>
    (((measurable_pi_apply i).comp measurable_snd).add
      ((hsh.add (hc.mul (hch.sub measurable_const))).mul ((measurable_pi_apply i).comp he))).div
      (hch.add (hc.mul hsh))

private lemma measurable_mamsDrift_guard {d : ℕ} (h : ℝ) :
    Measurable (mamsDrift (d := d) h) := by
  unfold mamsDrift
  refine Measurable.prodMk ?_ measurable_snd
  exact measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

private def mamsGuardFp {d : ℕ} (F : Vec d → Vec d) (z : Vec d × Vec d) : Vec d × Vec d :=
  (F z.1, z.2)

private def mamsGuardKp {d : ℕ} (F : Vec d → Vec d) (ε : ℝ) (z : Vec d × Vec d) : Vec d × Vec d :=
  (z.1, mamsKick (F z.1) ε z.2)

private def mamsGuardPre2 {d : ℕ} (F : Vec d → Vec d) (lam ε : ℝ) (z : Vec d × Vec d) :
    Vec d × Vec d :=
  mamsDrift ((1 - 2 * lam) * (2 * ε)) (mamsGuardKp F ε (mamsDrift (lam * (2 * ε)) z))

private lemma measurable_mamsGuardFp {d : ℕ} {F : Vec d → Vec d} (hF : Measurable F) :
    Measurable (mamsGuardFp F) :=
  (hF.comp measurable_fst).prodMk measurable_snd

private lemma measurable_mamsGuardKp {d : ℕ} {F : Vec d → Vec d} (hF : Measurable F) (ε : ℝ) :
    Measurable (mamsGuardKp F ε) := by
  have h : Measurable (fun z : Vec d × Vec d =>
      mamsKick (mamsGuardFp F z).1 ε (mamsGuardFp F z).2) :=
    (measurable_mamsKick_guard ε).comp (measurable_mamsGuardFp hF)
  exact measurable_fst.prodMk h

private lemma measurable_mamsGuardPre2 {d : ℕ} {F : Vec d → Vec d} (hF : Measurable F) (lam ε : ℝ) :
    Measurable (mamsGuardPre2 F lam ε) :=
  (measurable_mamsDrift_guard _).comp
    ((measurable_mamsGuardKp hF ε).comp (measurable_mamsDrift_guard _))

private lemma measurable_mamsMn2MacroStep_fst {d : ℕ} {F : Vec d → Vec d} (hF : Measurable F)
    (lam ε : ℝ) :
    Measurable (fun z => (mamsMn2MacroStep F lam ε z).1) := by
  have heq : (fun z => (mamsMn2MacroStep F lam ε z).1) =
      (mamsDrift (lam * (2 * ε))) ∘ (mamsGuardKp F ε ∘ mamsGuardPre2 F lam ε) := by
    funext z
    rfl
  rw [heq]
  exact (measurable_mamsDrift_guard _).comp
    ((measurable_mamsGuardKp hF ε).comp (measurable_mamsGuardPre2 hF lam ε))

private lemma mamsMn2StepGuard_iff {d : ℕ} (g : Vec d → Vec d → Prop)
    (F : Vec d → Vec d) (lam ε : ℝ) (z : Vec d × Vec d) :
    mamsMn2StepGuard g F lam ε z ↔
      (g (mamsGuardFp F (mamsDrift (lam * (2 * ε)) z)).1
          (mamsGuardFp F (mamsDrift (lam * (2 * ε)) z)).2 ∧
        g (mamsGuardFp F (mamsGuardPre2 F lam ε z)).1
          (mamsGuardFp F (mamsGuardPre2 F lam ε z)).2) := Iff.rfl

/-- Measurability of the `m`-step Omelyan MN2 trajectory guard set for any measurable kick
guard `g`. -/
theorem measurableSet_mamsMn2TrajGuard {d : ℕ} (g : Vec d → Vec d → Prop)
    (hg : MeasurableSet {p : Vec d × Vec d | g p.1 p.2})
    (F : Vec d → Vec d) (hF : Measurable F) (lam ε : ℝ) (m : ℕ) :
    MeasurableSet {z : Vec d × Vec d | mamsMn2TrajGuard g F lam ε m z} := by
  have hstep_meas : MeasurableSet {z : Vec d × Vec d | mamsMn2StepGuard g F lam ε z} := by
    simp only [mamsMn2StepGuard_iff]
    have ha : MeasurableSet
        ((fun z => mamsGuardFp F (mamsDrift (lam * (2 * ε)) z)) ⁻¹' {p | g p.1 p.2}) :=
      measurableSet_preimage ((measurable_mamsGuardFp hF).comp (measurable_mamsDrift_guard _)) hg
    have hb : MeasurableSet
        ((fun z => mamsGuardFp F (mamsGuardPre2 F lam ε z)) ⁻¹' {p | g p.1 p.2}) :=
      measurableSet_preimage ((measurable_mamsGuardFp hF).comp (measurable_mamsGuardPre2 hF lam ε)) hg
    exact ha.inter hb
  induction m with
  | zero => simp [mamsMn2TrajGuard]
  | succ m ih =>
      have hc : MeasurableSet
          ((fun z => (mamsMn2MacroStep F lam ε z).1) ⁻¹' {z | mamsMn2TrajGuard g F lam ε m z}) :=
        measurableSet_preimage (measurable_mamsMn2MacroStep_fst hF lam ε) ih
      simp only [mamsMn2TrajGuard]
      exact hstep_meas.inter hc

/-- Full end-to-end guarded MN2 MAMS MH invariance for the exact rapidity guard as implemented
in `mams.rs` (`δ ≤ 1` branch unguarded; `δ > 1` branch guarded symmetrically by
`|η_start| ≤ η_max ∧ |η_end| ≤ η_max` at every kick of the `m`-step Omelyan MN2 trajectory):
discharges both measurability (`hG_meas`) and trajectory-reversal symmetry (`hG_symm`) across
all `m : ℕ` (including `f = 0` and exact poles). -/
theorem implemented_guard_invariant {d : ℕ} (hd : 2 ≤ d)
    (ρ : Vec d → ℝ≥0∞) (hρ : Measurable ρ) (hρTop : ∀ x, ρ x ≠ ⊤)
    (F : Vec d → Vec d) (hF : Measurable F) (lam ε η_max : ℝ) (m : ℕ) :
    letI := Classical.decPred (mamsMn2TrajGuard (mamsRustKickGuard η_max ε) F lam ε m)
    IsInvariantOp ((volume.withDensity ρ).prod (sphereUnif d))
      (guardedMamsMhExpect (mamsMn2TrajGuard (mamsRustKickGuard η_max ε) F lam ε m) ρ
        (fun z => (mamsMn2Traj F lam ε m z).1)
        (fun z => (mamsMn2Traj F lam ε m z).2)) := by
  let : DecidablePred (mamsMn2TrajGuard (mamsRustKickGuard η_max ε) F lam ε m) :=
    Classical.decPred _
  exact guarded_mams_mn2_mh_invariant hd _
    (measurableSet_mamsMn2TrajGuard _ (measurableSet_mamsRustKickGuard η_max ε) F hF lam ε m)
    ρ hρ hρTop F hF lam ε m
    (mamsRustTrajGuard_rev hd F lam ε η_max m)

/-! ## 3. Frozen-Parameter Post-Warmup MAMS Invariance (`laps_warmup_frozen_mams_invariant`) -/

/-- Frozen MAMS tuning parameters `(M, ε, L, ν)` produced at the end of warmup
(e.g., unadjusted MCLMC / LAPS ensemble tuning):
- `metric`: strictly SPD `d × d` preconditioning / mass matrix `M`,
- `stepSize`: strictly positive integrator step size `ε > 0`,
- `numSteps`: trajectory macro-step count `L : ℕ`,
- `refreshRate`: nonnegative partial spherical refresh parameter `ν ≥ 0`. -/
structure MamsFrozenParams (d : ℕ) where
  metric : SPDMetric d
  stepSize : ℝ
  stepSizePos : 0 < stepSize
  numSteps : ℕ
  refreshRate : ℝ
  refreshNonneg : 0 ≤ refreshRate

/-- Frozen-parameter post-warmup invariance after arbitrary warmup (`laps_warmup_frozen_mams_invariant`):
for ANY warmup procedure `freezeParams : W → MamsFrozenParams d` (e.g., unadjusted MCLMC/LAPS
ensemble tuning of `(M, ε, L, ν)` from warmup trace/state `w : W`), freezing `(M, ε, L, ν)`
at the end of warmup and running `n` post-warmup Metropolis-adjusted MAMS steps preserves `π`
under the explicit per-tuple invariance hypothesis `hK`.

**Scope:** Proves target stationarity of the post-warmup chain for each frozen parameter tuple
`(M, ε, L, ν)` under explicit `hK`; does not prove stationarity of the unadjusted warmup
endpoint or convergence from arbitrary non-stationary initializations. -/
theorem laps_warmup_frozen_mams_invariant {X W : Type*} [MeasurableSpace X] {d : ℕ}
    (K : MamsFrozenParams d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ p : MamsFrozenParams d, π.bind (K p) = π)
    (freezeParams : W → MamsFrozenParams d) (warmupState : W) (n : ℕ) :
    let p := freezeParams warmupState
    π.bind (kernelPow (K p) n) = π := by
  intro p
  exact kernelPow_invariant (K p) π (hK p) n

/-- Iterated-bind chain form of `laps_warmup_frozen_mams_invariant`: starting from `π` and
iterating `μ ↦ μ.bind (K p)` for any `n : ℕ` post-warmup steps with the frozen LAPS-tuned
tuple `p = (M, ε, L, ν)` preserves `π` identically. -/
theorem laps_warmup_frozen_mams_bind_invariant {X W : Type*} [MeasurableSpace X] {d : ℕ}
    (K : MamsFrozenParams d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ p : MamsFrozenParams d, π.bind (K p) = π)
    (freezeParams : W → MamsFrozenParams d) (warmupState : W) :
    let p := freezeParams warmupState
    ∀ n : ℕ, sampleChain (K p) n π = π := by
  intro p n
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sampleChain, ih]
      exact hK p

/-- Marginalized stochastic-warmup form: if an arbitrary measurable warmup distribution
`μ_warm` on a probability space `(Ω, μ_warm)` produces a random frozen MAMS parameter tuple
`freezeParams ω = (M(ω), ε(ω), L(ω), ν(ω))` and the post-warmup chain starts from `π`
independently of the warmup draw `ω`, then averaging the `n`-step post-warmup distribution
`π.bind (kernelPow (K (freezeParams ω)) n)` over `μ_warm` preserves `π` identically on every
measurable set `s` (under the explicit per-tuple invariance hypothesis `hK`). -/
theorem laps_measurable_warmup_marginal_mams_invariant {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {d : ℕ}
    (μ_warm : Measure Ω) [IsProbabilityMeasure μ_warm]
    (K : MamsFrozenParams d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ p : MamsFrozenParams d, π.bind (K p) = π)
    (freezeParams : Ω → MamsFrozenParams d) (n : ℕ) (s : Set X) :
    ∫⁻ ω, (π.bind (kernelPow (K (freezeParams ω)) n)) s ∂μ_warm = π s := by
  have hpt : ∀ ω : Ω, (π.bind (kernelPow (K (freezeParams ω)) n)) s = π s := fun ω => by
    rw [laps_warmup_frozen_mams_invariant K π hK freezeParams ω n]
  simp_rw [hpt]
  rw [lintegral_const, measure_univ, mul_one]

/-! ## 4. Concrete Non-Vacuity Witnesses (`η_max = 16`) -/

/-- Non-vacuity witness 1 (`η_max = 16`): computable rational rapidity guard agrees with
`rapidityGuardOk`, is symmetric under `(η_start, η_end) ↦ (-η_end, -η_start)` on both
passing `(3, 15)` and failing `(15, 17)` / `(-17, -15)` pairs, and rejects the physically
reachable (`δ = +2 > 0`) one-sided asymmetric pair `(-17, -15)` where `|-15| ≤ 16` holds
while `|-(-17)| ≤ 16` fails. -/
theorem witness_rapidity_guard_16 :
    rapidityGuardOkRat 16 3 15 = true ∧
      rapidityGuardOkRat 16 (-15) (-3) = true ∧
      rapidityGuardOk (16 : ℝ) 3 15 ∧
      rapidityGuardOkRat 16 15 17 = false ∧
      rapidityGuardOkRat 16 (-17) (-15) = false ∧
      (|(-15 : ℝ)| ≤ 16 ∧ ¬ (|-(-17 : ℝ)| ≤ 16)) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by norm_num, by norm_num⟩
  exact (rapidityGuardOkRat_eq_true_iff 16 3 15).mp (by decide)

/-- Non-vacuity witness 2 (`η_max = 16`, `d = 2`): concrete MAMS spherical kick at
`u = ![1, 0]`, `f = ![0, 1]`, `ε = 1` gives `η_start = 0`, `η_end = 1`, exact reversed
rapidities `(-1, 0)` at `-mamsKick f 1 u`, and satisfies `rapidityGuardOk 16` in both
directions. -/
theorem witness_mams_kick_rapidity_involution_16 :
    let u : Vec 2 := ![1, 0]
    let f : Vec 2 := ![0, 1]
    let uRev : Vec 2 := -mamsKick f 1 u
    mamsKickStartRapidity f u = 0 ∧
      mamsKickEndRapidity f u 1 = 1 ∧
      mamsKickStartRapidity f uRev = -1 ∧
      mamsKickEndRapidity f uRev 1 = 0 ∧
      rapidityGuardOk (16 : ℝ) (mamsKickStartRapidity f u) (mamsKickEndRapidity f u 1) ∧
      rapidityGuardOk (16 : ℝ) (mamsKickStartRapidity f uRev) (mamsKickEndRapidity f uRev 1) := by
  intro u f uRev
  have hu : sqn u = 1 := by
    simp [sqn, u, Fin.sum_univ_two]
  have hf : sqn f ≠ 0 := by
    simp [sqn, f, Fin.sum_univ_two]
  have hfnorm : euclNorm f = 1 := by
    simp [euclNorm, sqn, f, Fin.sum_univ_two]
  have he : mamsUnitForce f = f := by
    funext i
    simp [mamsUnitForce, radProj, hfnorm]
  have hdot : vecDot (mamsUnitForce f) u = 0 := by
    rw [he]
    simp [vecDot, f, u, Fin.sum_univ_two]
  have hlt : |vecDot (mamsUnitForce f) u| < 1 := by
    rw [hdot]
    norm_num
  have hstart : mamsKickStartRapidity f u = 0 := by
    rw [mamsKickStartRapidity_eq_half_log_alignment hf hu, hdot]
    norm_num
  have hdelta : mamsKickDelta f 1 = 1 := by
    unfold mamsKickDelta
    rw [hfnorm]
    norm_num
  have hend : mamsKickEndRapidity f u 1 = 1 := by
    unfold mamsKickEndRapidity
    rw [hstart, hdelta]
    norm_num
  have hrev := mamsKick_rapidity_rev (by norm_num : 2 ≤ 2) f u 1 hf hu hlt
  have hrev1 : mamsKickStartRapidity f uRev = -1 := by
    dsimp only [uRev]
    rw [hrev.1, hend]
  have hrev2 : mamsKickEndRapidity f uRev 1 = 0 := by
    dsimp only [uRev]
    rw [hrev.2, hstart, neg_zero]
  have hok_fwd : rapidityGuardOk (16 : ℝ) (mamsKickStartRapidity f u) (mamsKickEndRapidity f u 1) := by
    rw [hstart, hend]
    unfold rapidityGuardOk
    norm_num
  have hok_rev :
      rapidityGuardOk (16 : ℝ) (mamsKickStartRapidity f uRev) (mamsKickEndRapidity f uRev 1) :=
    (mams_rapidity_guard_involution (by norm_num : 2 ≤ 2) f u 1 16 hf hu hlt).mp hok_fwd
  exact ⟨hstart, hend, hrev1, hrev2, hok_fwd, hok_rev⟩

/-- Non-vacuity witness 3 (`η_max = 16`): gating the swap-negation involution
`(a, b) ↦ (-b, -a)` on `ℝ × ℝ` by `rapidityGuardOk 16` is a genuine involution, and a concrete
frozen `MamsFrozenParams 2` tuple `(I₂, 1/10, 8, 1/2)` satisfies
`laps_warmup_frozen_mams_invariant`. -/
theorem witness_guarded_involution_and_frozen_mams :
    let G : ℝ × ℝ → Prop := fun p => rapidityGuardOk (16 : ℝ) p.1 p.2
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, -p.1)
    let p0 : MamsFrozenParams 2 :=
      ⟨⟨1, Matrix.PosDef.one⟩, 1 / 10, by norm_num, 8, 1 / 2, by norm_num⟩
    let K : MamsFrozenParams 2 → ProbabilityTheory.Kernel ℝ ℝ := fun _ => ProbabilityTheory.Kernel.id
    @Function.Involutive (ℝ × ℝ) (letI := Classical.decPred G; guardedProposal G T) ∧
      (Measure.dirac (0 : ℝ)).bind (kernelPow (K p0) 5) = Measure.dirac (0 : ℝ) := by
  intro G T p0 K
  let : DecidablePred G := Classical.decPred G
  refine ⟨guarded_proposal_involutive G T (fun ⟨a, b⟩ => by simp [T])
    (fun ⟨a, b⟩ => (rapidityGuardOk_rev_iff 16 a b).symm), ?_⟩
  have hK : ∀ p : MamsFrozenParams 2, (Measure.dirac (0 : ℝ)).bind (K p) = Measure.dirac (0 : ℝ) := by
    intro p
    ext s hs
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
    simp [K, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hs]
  exact laps_warmup_frozen_mams_invariant K (Measure.dirac (0 : ℝ)) hK (fun _ : Unit => p0) () 5

end Cascade.Kernels.MamsRapidityGuard

end
