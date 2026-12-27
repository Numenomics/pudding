import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Exhaustion-Safe Step-Size Refresh Guard

When a warmup stage in Adaptive-WALNUTS (`numenomics-cascade/src/cascade/v06/adaptive_walnuts.rs`)
reaches `warm_deadline` or `warm_stop`, `BudgetedTarget` refuses further evaluations by returning
`-∞` and latching `exhausted = true`. Without a guard, calling `find_reasonable_step_size` at a
Stage 0/1/2 metric barrier interprets every budget-refused call as `log_accept = -∞`, halves `eps`
down to the `1e-5` clamp floor, and calls `soft_recenter(1e-5)` — wiping out all previously adapted
dual-averaging state right before production sampling begins.

This module formalizes:
1. **Scale-ratio preservation** of `shiftScale` under positive metric rescaling `r > 0`: positivity,
   exact scaling inside the clamp range, dual-averaging center consistency (`μ - logEpsBar`),
   momentum preservation (`m`, `hBar`), and strict avoidance of the `1e-5` floor.
2. **Exhaustion-safe rollback invariant** of `guardedRefresh` (and multi-barrier folds over Stage
   0/1/2 updates): exact equality with the unguarded path whenever budget is not exhausted,
   complete immunity to budget-refusal `-∞` collapse both before and mid-search, and universal
   positivity preservation.
3. **HMC leapfrog cost ratio**: preserving `eps_good` instead of collapsing to `eps_floor = 1e-5`
   cuts leapfrog evaluations per unit integration time by `eps_good / eps_floor`.
-/

namespace Cascade.Transforms.StepSizeRefreshGuard

/-- Lower clamp bound on `eps` in `PooledChainState` / `DualAveraging` (`1e-7`). -/
noncomputable def epsMin : ℝ := (1 : ℝ) / 10000000

/-- Upper clamp bound on `eps` in `PooledChainState` / `DualAveraging` (`10.0`). -/
noncomputable def epsMax : ℝ := 10

/-- Clamp floor of `find_reasonable_step_size` (`1e-5`). -/
noncomputable def epsFloor : ℝ := (1 : ℝ) / 100000

/-- Lower clamp bound on log-step-size quantities in `DualAveraging::shift_scale` (`-16.0`). -/
noncomputable def logMin : ℝ := -16

/-- Upper clamp bound on log-step-size quantities in `DualAveraging::shift_scale` (`4.0`). -/
noncomputable def logMax : ℝ := 4

/-- Closed-interval clamping `max a (min b x)`. -/
noncomputable def clamp (a b x : ℝ) : ℝ := max a (min b x)

theorem clamp_ge_left {a b x : ℝ} : a ≤ clamp a b x :=
  le_max_left a (min b x)

theorem clamp_le_right {a b x : ℝ} (hab : a ≤ b) : clamp a b x ≤ b :=
  max_le hab (min_le_left b x)

theorem clamp_eq_self {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : clamp a b x = x := by
  unfold clamp
  rw [min_eq_right hb, max_eq_right ha]

theorem clamp_mono {a b x y : ℝ} (hxy : x ≤ y) : clamp a b x ≤ clamp a b y :=
  max_le_max_left a (min_le_min_left b hxy)

theorem clamp_lt_of_lt {a b c x : ℝ} (hac : c < b) (hcx : c < x) : c < clamp a b x :=
  lt_of_lt_of_le (lt_min hac hcx) (le_max_right a (min b x))

theorem epsMin_pos : 0 < epsMin := by unfold epsMin; positivity

theorem epsFloor_pos : 0 < epsFloor := by unfold epsFloor; positivity

theorem epsMin_lt_epsFloor : epsMin < epsFloor := by
  unfold epsMin epsFloor; norm_num

theorem epsFloor_lt_epsMax : epsFloor < epsMax := by
  unfold epsFloor epsMax; norm_num

theorem epsMin_le_epsMax : epsMin ≤ epsMax := by
  unfold epsMin epsMax; norm_num

theorem logMin_le_logMax : logMin ≤ logMax := by
  unfold logMin logMax; norm_num

/-- `exp(-16) < 1e-5`, so clamping `log_eps` to `[-16, 4]` cannot force `exp` above `1e-5`
artificially, and `exp(4) > 1e-5` so the upper bound strictly exceeds the `1e-5` floor. -/
theorem log_epsFloor_lt_logMax : Real.log epsFloor < logMax := by
  have h1 : epsFloor < 1 := by unfold epsFloor; norm_num
  have h2 : Real.log epsFloor < 0 := Real.log_neg epsFloor_pos h1
  unfold logMax
  linarith

/-- Step-size and dual-averaging state of a pooled HMC/NUTS chain (`PooledChainState.eps` +
`DualAveraging`). -/
structure StepState where
  eps : ℝ
  mu : ℝ
  logEps : ℝ
  logEpsBar : ℝ
  hBar : ℝ
  m : ℕ

/-- Frozen step size read by production sampling (`DualAveraging::final_step_size`). -/
noncomputable def finalStepSize (st : StepState) : ℝ :=
  if st.m = 0 then Real.exp st.logEps else Real.exp st.logEpsBar

theorem finalStepSize_pos (st : StepState) : 0 < finalStepSize st := by
  unfold finalStepSize
  split_ifs <;> exact Real.exp_pos _

/-- Geometric-mean metric scale ratio `exp(clamp(-10, 10, 0.5 * (oldLogDet - newLogDet) / d))`,
matching `metric_scale_ratio` in `numenomics-algo/src/nuts.rs`. -/
noncomputable def metricScaleRatio (oldLogDet newLogDet : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 1
  else Real.exp (clamp (-10) 10 (0.5 * (oldLogDet - newLogDet) / (d : ℝ)))

theorem metricScaleRatio_pos (oldLogDet newLogDet : ℝ) (d : ℕ) :
    0 < metricScaleRatio oldLogDet newLogDet d := by
  unfold metricScaleRatio
  split_ifs
  · norm_num
  · exact Real.exp_pos _

/-- Smooth scale shift of step size and dual-averaging state (`PooledChainState::shift_step_size_scale`
+ `DualAveraging::shift_scale`), preserving `hBar` and `m` momentum with zero oracle evaluations. -/
noncomputable def shiftScale (st : StepState) (r : ℝ) : StepState :=
  if 0 < r then
    let delta := Real.log r
    { eps := clamp epsMin epsMax (st.eps * r)
      mu := clamp logMin logMax (st.mu + delta)
      logEps := clamp logMin logMax (st.logEps + delta)
      logEpsBar := clamp logMin logMax (st.logEpsBar + delta)
      hBar := st.hBar
      m := st.m }
  else
    st

/-- Soft recenter of step size and dual-averaging state (`DualAveraging::soft_recenter`). -/
noncomputable def softRecenter (_st : StepState) (eps' : ℝ) : StepState :=
  let e := clamp epsMin epsMax eps'
  let logE := Real.log e
  { eps := e
    mu := logE
    logEps := logE
    logEpsBar := logE
    hBar := 0
    m := 0 }

theorem softRecenter_eps_pos (st : StepState) (eps' : ℝ) :
    0 < (softRecenter st eps').eps := by
  unfold softRecenter
  exact lt_of_lt_of_le epsMin_pos clamp_ge_left

theorem softRecenter_finalStepSize_eq_eps (st : StepState) (eps' : ℝ) :
    finalStepSize (softRecenter st eps') = (softRecenter st eps').eps := by
  unfold finalStepSize softRecenter
  simp only [↓reduceIte]
  exact Real.exp_log (lt_of_lt_of_le epsMin_pos clamp_ge_left)

theorem shiftScale_eps_pos {st : StepState} (hpos : 0 < st.eps) (r : ℝ) :
    0 < (shiftScale st r).eps := by
  unfold shiftScale
  split_ifs
  · exact lt_of_lt_of_le epsMin_pos clamp_ge_left
  · exact hpos

theorem shiftScale_preserves_momentum (st : StepState) (r : ℝ) :
    (shiftScale st r).m = st.m ∧ (shiftScale st r).hBar = st.hBar := by
  unfold shiftScale
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem shiftScale_eps_exact {st : StepState} {r : ℝ} (hr : 0 < r)
    (hlo : epsMin ≤ st.eps * r) (hhi : st.eps * r ≤ epsMax) :
    (shiftScale st r).eps = st.eps * r := by
  unfold shiftScale
  simp only [hr, ↓reduceIte]
  exact clamp_eq_self hlo hhi

/-- Inside the clamp box `[-16, 4]`, `shiftScale` shifts `logEps`, `logEpsBar`, and `mu` by
`log r`, preserving the exact gap `mu - logEpsBar` and multiplying `finalStepSize` by `r`. -/
theorem shiftScale_da_consistent {st : StepState} {r : ℝ} (hr : 0 < r)
    (hmu_lo : logMin ≤ st.mu + Real.log r) (hmu_hi : st.mu + Real.log r ≤ logMax)
    (hle_lo : logMin ≤ st.logEps + Real.log r) (hle_hi : st.logEps + Real.log r ≤ logMax)
    (hlb_lo : logMin ≤ st.logEpsBar + Real.log r) (hlb_hi : st.logEpsBar + Real.log r ≤ logMax) :
    (shiftScale st r).mu - (shiftScale st r).logEpsBar = st.mu - st.logEpsBar ∧
    finalStepSize (shiftScale st r) = finalStepSize st * r := by
  unfold shiftScale finalStepSize
  simp only [hr, ↓reduceIte, clamp_eq_self hmu_lo hmu_hi, clamp_eq_self hle_lo hle_hi,
    clamp_eq_self hlb_lo hlb_hi]
  constructor
  · ring
  · split_ifs <;> rw [Real.exp_add, Real.exp_log hr]

/-- Whenever `st.eps * r > 1e-5` under a positive scale ratio `r > 0`, `shiftScale` strictly avoids
collapsing `eps` to the `1e-5` floor. -/
theorem shiftScale_eps_avoids_floor {st : StepState} {r : ℝ} (hr : 0 < r)
    (hgt : epsFloor < st.eps * r) :
    epsFloor < (shiftScale st r).eps := by
  unfold shiftScale
  simp only [hr, ↓reduceIte]
  exact clamp_lt_of_lt epsFloor_lt_epsMax hgt

/-- Whenever `finalStepSize st * r > 1e-5` under a positive scale ratio `r > 0`, `shiftScale`
strictly preserves `finalStepSize > 1e-5`. -/
theorem shiftScale_finalStepSize_avoids_floor {st : StepState} {r : ℝ} (hr : 0 < r)
    (hgt : epsFloor < finalStepSize st * r) :
    epsFloor < finalStepSize (shiftScale st r) := by
  unfold shiftScale finalStepSize at *
  simp only [hr, ↓reduceIte]
  split_ifs with hm
  · simp only [hm, ↓reduceIte] at hgt
    have hlog : Real.log epsFloor < st.logEps + Real.log r := by
      have hprod : Real.exp (st.logEps + Real.log r) = Real.exp st.logEps * r := by
        rw [Real.exp_add, Real.exp_log hr]
      have h1 : Real.log epsFloor < Real.log (Real.exp (st.logEps + Real.log r)) :=
        Real.log_lt_log epsFloor_pos (hprod.symm ▸ hgt)
      rwa [Real.log_exp] at h1
    have hcl : Real.log epsFloor < clamp logMin logMax (st.logEps + Real.log r) :=
      clamp_lt_of_lt log_epsFloor_lt_logMax hlog
    calc
      epsFloor = Real.exp (Real.log epsFloor) := (Real.exp_log epsFloor_pos).symm
      _ < Real.exp (clamp logMin logMax (st.logEps + Real.log r)) := Real.exp_lt_exp.mpr hcl
  · simp only [hm, ↓reduceIte] at hgt
    have hlog : Real.log epsFloor < st.logEpsBar + Real.log r := by
      have hprod : Real.exp (st.logEpsBar + Real.log r) = Real.exp st.logEpsBar * r := by
        rw [Real.exp_add, Real.exp_log hr]
      have h1 : Real.log epsFloor < Real.log (Real.exp (st.logEpsBar + Real.log r)) :=
        Real.log_lt_log epsFloor_pos (hprod.symm ▸ hgt)
      rwa [Real.log_exp] at h1
    have hcl : Real.log epsFloor < clamp logMin logMax (st.logEpsBar + Real.log r) :=
      clamp_lt_of_lt log_epsFloor_lt_logMax hlog
    calc
      epsFloor = Real.exp (Real.log epsFloor) := (Real.exp_log epsFloor_pos).symm
      _ < Real.exp (clamp logMin logMax (st.logEpsBar + Real.log r)) := Real.exp_lt_exp.mpr hcl

/-- Smooth scale-ratio regime `[0.35, 3.0]` where `adjust_step_size_after_metric_update` takes the
zero-eval `shift_scale` fast path even without exhaustion. -/
def isSmoothScale (r : ℝ) : Prop := (7 : ℝ) / 20 ≤ r ∧ r ≤ 3

/-- Outcome of running Hoffman–Gelman Algorithm 4 (`find_reasonable_step_size`) under a
`BudgetedTarget` guard. -/
structure ProbeOutcome where
  eps : ℝ
  exhaustedAfter : Bool

/-- Unguarded refresh (pre-fix behavior of `adjust_step_size_after_metric_update`): ignores budget
exhaustion and unconditionally commits `softRecenter st probe.eps` on any structural change. -/
noncomputable def unguardedRefresh (st : StepState) (r : ℝ) (structChanged : Bool)
    (probe : ProbeOutcome) : StepState :=
  open Classical in
  if !structChanged && decide (isSmoothScale r) then
    shiftScale st r
  else
    softRecenter st probe.eps

/-- Exhaustion-guarded refresh (fixed behavior of `refresh_steps_across_chains` +
`adjust_step_size_after_metric_update_until`):
- If smooth scale and no structural change, applies `shiftScale st r`.
- If `exhaustedBefore = true`, skips the probe completely and applies `shiftScale st r`.
- If `probe.exhaustedAfter = true`, discards the aborted probe and rolls back to `shiftScale st r`.
- Otherwise commits `softRecenter st probe.eps`. -/
noncomputable def guardedRefresh (st : StepState) (r : ℝ) (structChanged : Bool)
    (exhaustedBefore : Bool) (probe : ProbeOutcome) : StepState :=
  open Classical in
  if (!structChanged && decide (isSmoothScale r)) || exhaustedBefore || probe.exhaustedAfter then
    shiftScale st r
  else
    softRecenter st probe.eps

/-- Witness of the pre-fix failure mode: when a structural change occurs after warmup budget
exhaustion, `find_reasonable_step_size` returns `epsFloor = 1e-5` and `unguardedRefresh` collapses
both `eps` and `finalStepSize` to `1e-5` while wiping `m = 0`. -/
theorem unguardedRefresh_poison_collapses (st : StepState) (r : ℝ) :
    let out := unguardedRefresh st r true ⟨epsFloor, true⟩
    out.eps = epsFloor ∧ finalStepSize out = epsFloor ∧ out.m = 0 := by
  dsimp only
  unfold unguardedRefresh softRecenter finalStepSize
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcl : clamp epsMin epsMax epsFloor = epsFloor :=
    clamp_eq_self (le_of_lt epsMin_lt_epsFloor) (le_of_lt epsFloor_lt_epsMax)
  rw [hcl, Real.exp_log epsFloor_pos]
  exact ⟨rfl, rfl, trivial⟩

/-- Exact equivalence on unconstrained / non-exhausted runs: whenever neither `exhaustedBefore` nor
`probe.exhaustedAfter` trips, `guardedRefresh` is bit-identical to `unguardedRefresh`. -/
theorem guardedRefresh_eq_unguarded_of_not_exhausted (st : StepState) (r : ℝ)
    (structChanged : Bool) (probe : ProbeOutcome) (hnot : probe.exhaustedAfter = false) :
    guardedRefresh st r structChanged false probe =
      unguardedRefresh st r structChanged probe := by
  unfold guardedRefresh unguardedRefresh
  rw [hnot]
  simp only [Bool.or_false]

/-- Pre-search exhaustion immediately routes to `shiftScale st r`, ignoring the probe. -/
theorem guardedRefresh_exhaustedBefore_eq_shiftScale (st : StepState) (r : ℝ)
    (structChanged : Bool) (probe : ProbeOutcome) :
    guardedRefresh st r structChanged true probe = shiftScale st r := by
  unfold guardedRefresh
  simp only [Bool.or_true, Bool.true_or, ↓reduceIte]

/-- Mid-search exhaustion rolls back the aborted probe and applies `shiftScale st r` to the
pre-search state. -/
theorem guardedRefresh_exhaustedAfter_eq_shiftScale (st : StepState) (r : ℝ)
    (structChanged : Bool) (exhaustedBefore : Bool) (probe : ProbeOutcome)
    (hexh : probe.exhaustedAfter = true) :
    guardedRefresh st r structChanged exhaustedBefore probe = shiftScale st r := by
  unfold guardedRefresh
  rw [hexh]
  simp only [Bool.or_true, ↓reduceIte]

/-- Exhaustion-safe non-collapse: under either pre-search or mid-search exhaustion, `guardedRefresh`
never collapses to the `1e-5` poison floor whenever the rescaled pre-search state is above `1e-5`. -/
theorem guardedRefresh_avoids_poison_floor {st : StepState} {r : ℝ}
    {structChanged exhaustedBefore : Bool} {probe : ProbeOutcome}
    (hexh : exhaustedBefore = true ∨ probe.exhaustedAfter = true)
    (hr : 0 < r)
    (heps : epsFloor < st.eps * r)
    (hfin : epsFloor < finalStepSize st * r) :
    epsFloor < (guardedRefresh st r structChanged exhaustedBefore probe).eps ∧
    epsFloor < finalStepSize (guardedRefresh st r structChanged exhaustedBefore probe) := by
  have hshift : guardedRefresh st r structChanged exhaustedBefore probe = shiftScale st r := by
    rcases hexh with h | h
    · rw [h]; exact guardedRefresh_exhaustedBefore_eq_shiftScale st r structChanged probe
    · exact guardedRefresh_exhaustedAfter_eq_shiftScale st r structChanged exhaustedBefore probe h
  rw [hshift]
  exact ⟨shiftScale_eps_avoids_floor hr heps, shiftScale_finalStepSize_avoids_floor hr hfin⟩

/-- Universal positivity invariant: `guardedRefresh` preserves `0 < eps` and `0 < finalStepSize`
regardless of scale ratio, structural change, exhaustion flags, or probe output. -/
theorem guardedRefresh_preserves_pos {st : StepState} (hpos : 0 < st.eps)
    (r : ℝ) (structChanged exhaustedBefore : Bool) (probe : ProbeOutcome) :
    0 < (guardedRefresh st r structChanged exhaustedBefore probe).eps ∧
    0 < finalStepSize (guardedRefresh st r structChanged exhaustedBefore probe) := by
  unfold guardedRefresh
  split_ifs
  · exact ⟨shiftScale_eps_pos hpos r, finalStepSize_pos _⟩
  · exact ⟨softRecenter_eps_pos st probe.eps, finalStepSize_pos _⟩

/-- Specification of a single warmup metric-update barrier (Stage 0, 1, or 2). -/
structure BarrierStep where
  scaleRatio : ℝ
  structChanged : Bool
  exhaustedBefore : Bool
  probe : ProbeOutcome

/-- Sequential application of guarded refresh across an arbitrary list of warmup barriers. -/
noncomputable def applyBarriersGuarded (st : StepState) (bs : List BarrierStep) : StepState :=
  bs.foldl
    (fun s b => guardedRefresh s b.scaleRatio b.structChanged b.exhaustedBefore b.probe)
    st

/-- Sequential application of unguarded refresh across an arbitrary list of warmup barriers. -/
noncomputable def applyBarriersUnguarded (st : StepState) (bs : List BarrierStep) : StepState :=
  bs.foldl
    (fun s b => unguardedRefresh s b.scaleRatio b.structChanged b.probe)
    st

/-- Across any sequence of Stage 0/1/2 metric updates under arbitrary exhaustion points,
`applyBarriersGuarded` preserves strict positivity of both `eps` and `finalStepSize`. -/
theorem applyBarriersGuarded_preserves_pos (bs : List BarrierStep) :
    ∀ st : StepState, 0 < st.eps →
      0 < (applyBarriersGuarded st bs).eps ∧ 0 < finalStepSize (applyBarriersGuarded st bs) := by
  induction bs with
  | nil =>
      intro st hpos
      exact ⟨hpos, finalStepSize_pos st⟩
  | cons b rest ih =>
      intro st hpos
      exact ih _ (guardedRefresh_preserves_pos hpos b.scaleRatio b.structChanged b.exhaustedBefore b.probe).1

/-- Across any sequence of warmup barriers with no budget exhaustion, `applyBarriersGuarded` is
identically equal to `applyBarriersUnguarded`. -/
theorem applyBarriersGuarded_eq_unguarded (bs : List BarrierStep) :
    (∀ b ∈ bs, b.exhaustedBefore = false ∧ b.probe.exhaustedAfter = false) →
    ∀ st : StepState, applyBarriersGuarded st bs = applyBarriersUnguarded st bs := by
  induction bs with
  | nil =>
      intro _ st
      rfl
  | cons b rest ih =>
      intro hall st
      have hb := hall b (by simp)
      have hrest : ∀ x ∈ rest, x.exhaustedBefore = false ∧ x.probe.exhaustedAfter = false :=
        fun x hx => hall x (by simp [hx])
      simp only [applyBarriersGuarded, applyBarriersUnguarded, List.foldl_cons]
      rw [hb.1, guardedRefresh_eq_unguarded_of_not_exhausted st b.scaleRatio b.structChanged b.probe hb.2]
      exact ih hrest _

/-- HMC leapfrog cost per unit integration time: integrating distance `T > 0` at step size
`eps_good` instead of `eps_floor` reduces the leapfrog count `T / eps` by the exact factor
`eps_good / eps_floor`. -/
theorem hmc_leapfrog_cost_ratio {T epsGood epsFloor' : ℝ}
    (hT : 0 < T) (hg : 0 < epsGood) (hf : 0 < epsFloor') :
    (T / epsFloor') / (T / epsGood) = epsGood / epsFloor' := by
  field_simp

/-- When `0 < eps_floor < eps_good`, preserving `eps_good` strictly reduces leapfrog evaluations
per unit integration time. -/
theorem hmc_leapfrog_cost_strict_improvement {T epsGood epsFloor' : ℝ}
    (hT : 0 < T) (hf : 0 < epsFloor') (hgt : epsFloor' < epsGood) :
    T / epsGood < T / epsFloor' ∧ 1 < (T / epsFloor') / (T / epsGood) := by
  have hg : 0 < epsGood := lt_trans hf hgt
  constructor
  · exact div_lt_div_of_pos_left hT hf hgt
  · rw [hmc_leapfrog_cost_ratio hT hg hf]
    exact (one_lt_div hf).mpr hgt

/-- Concrete witness for the observed `bnn_cancer259` collapse (`eps_good = 0.02` vs
`eps_floor = 1e-5`): leapfrog cost per unit integration time drops by `2000×`. -/
theorem bnn_cancer_leapfrog_ratio_witness :
    ((1 : ℝ) / 50) / epsFloor = 2000 := by
  unfold epsFloor
  norm_num

end Cascade.Transforms.StepSizeRefreshGuard
