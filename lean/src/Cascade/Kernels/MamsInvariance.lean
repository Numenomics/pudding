import Cascade.Specs.Milestone3Spec
import Cascade.Kernels.MamsGeometry
import Cascade.Transforms.Pullback
import Cascade.Transforms.Normalization

/-!
# Slice 2: MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance

Proves all 6 Slice 2 targets of `Cascade.Milestone3Spec` (parameterized by Slice 1
spherical-geometry properties for Targets 8–12, and directly for Target 13):
* `mamsMn2NormOne_of`: `m`-step Omelyan MN2 trajectory preserves `S^{d-1}`.
* `mamsMn2Reversible_of`: `m`-step Omelyan MN2 trajectory is strictly time-reversible
  under `velFlip` with exact opposite log-Jacobian.
* `mamsMn2PushforwardJacobian_of`: `m`-step Omelyan MN2 trajectory pushes
  `volume.prod (sphereUnif d)` forward with exact Jacobian `exp(logJac_m)`.
* `mamsMhSkewDetailedBalance_of`: MAMS MH kernel satisfies skew-detailed balance and
  leaves `(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant.
* `mamsTransitionInvariant_of`: full `mams_transition` (step-count jitter + MN2 MH +
  partial spherical refresh) leaves `(volume.withDensity ρ).prod (sphereUnif d)` invariant.
* `mamsWhiteningChangeOfVars`: linear whitening change of variables `θ = S *ᵥ x`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.MamsInvariance

open Cascade

/-! ## Section 1: Basic measurability, `sphereUnif` support, and algebraic helpers -/

section Helpers

variable {d : ℕ}

private lemma continuous_sqn : Continuous (sqn : Vec d → ℝ) := by
  unfold sqn
  fun_prop

private lemma measurable_sqn : Measurable (sqn : Vec d → ℝ) :=
  continuous_sqn.measurable

private lemma continuous_euclNorm : Continuous (euclNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp continuous_sqn

private lemma measurable_euclNorm : Measurable (euclNorm : Vec d → ℝ) :=
  continuous_euclNorm.measurable

private lemma continuous_vecDot : Continuous (fun p : Vec d × Vec d => vecDot p.1 p.2) := by
  unfold vecDot
  fun_prop

private lemma measurable_vecDot : Measurable (fun p : Vec d × Vec d => vecDot p.1 p.2) :=
  continuous_vecDot.measurable

private lemma measurable_radProj : Measurable (radProj : Vec d → Vec d) := by
  unfold radProj
  exact measurable_pi_iff.2 fun i => measurable_euclNorm.inv.mul (measurable_pi_apply i)

private lemma isProbabilityMeasure_stdGauss (d : ℕ) :
    IsProbabilityMeasure (stdGaussMeasure d) := by
  constructor
  simp [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Normalization.lintegral_gaussStd d]

private lemma isProbabilityMeasure_sphereUnif (d : ℕ) :
    IsProbabilityMeasure (sphereUnif d) := by
  have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
  constructor
  rw [sphereUnif, Measure.map_apply measurable_radProj MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private lemma sqn_radProj_of_ne_zero {v : Vec d} (hv : v ≠ 0) : sqn (radProj v) = 1 := by
  have hpos : 0 < sqn v := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    unfold sqn
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hsum : ∑ i : Fin d, ((euclNorm v)⁻¹ * v i) ^ 2 = (euclNorm v)⁻¹ ^ 2 * sqn v := by
    unfold sqn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change ∑ i : Fin d, ((euclNorm v)⁻¹ * v i) ^ 2 = 1
  rw [hsum, euclNorm, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma volume_singleton_zero_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    (volume : Measure (Vec d)) {0} = 0 := by
  have hpi : (volume : Measure (Vec d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
  rw [hpi, show ({0} : Set (Vec d)) = Set.univ.pi (fun _ : Fin d => ({0} : Set ℝ)) by
    ext v; simp [funext_iff]]
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)

private lemma ae_sphereUnif_sqn_eq_one {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ u ∂(sphereUnif d), sqn u = 1 := by
  unfold sphereUnif
  rw [ae_map_iff measurable_radProj.aemeasurable
    (measurableSet_eq_fun measurable_sqn measurable_const)]
  have hzero : (stdGaussMeasure d) {0} = 0 := by
    unfold stdGaussMeasure
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    rw [Measure.restrict_eq_zero.2 (volume_singleton_zero_eq_zero hd)]
    simp
  have hne : ∀ᵐ v ∂(stdGaussMeasure d), v ≠ 0 := by
    rw [ae_iff]
    simpa [Set.ofPred_eq_eq_singleton] using hzero
  filter_upwards [hne] with v hv
  exact sqn_radProj_of_ne_zero hv

private lemma ae_prod_sphereUnif_sqn_eq_one {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)), sqn xu.2 = 1 := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  rw [ae_iff]
  have hset : {xu : Vec d × Vec d | ¬ sqn xu.2 = 1} = Set.univ ×ˢ {u : Vec d | ¬ sqn u = 1} := by
    ext xu; simp
  rw [hset, Measure.prod_prod]
  have h0 : (sphereUnif d) {u : Vec d | ¬ sqn u = 1} = 0 := ae_iff.1 (ae_sphereUnif_sqn_eq_one hd)
  rw [h0, mul_zero]

private lemma measurable_mamsDrift (h : ℝ) : Measurable (mamsDrift (d := d) h) := by
  unfold mamsDrift
  refine Measurable.prodMk ?_ measurable_snd
  exact measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

private lemma measurable_mamsKickDelta (ε : ℝ) :
    Measurable (fun f : Vec d => mamsKickDelta f ε) :=
  (measurable_const.mul measurable_euclNorm).div_const _

private lemma measurable_mamsKickDenom (ε : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsKickDenom p.1 ε p.2) := by
  unfold mamsKickDenom mamsUnitForce
  have hδ : Measurable (fun p : Vec d × Vec d => mamsKickDelta p.1 ε) :=
    (measurable_mamsKickDelta ε).comp measurable_fst
  have hc : Measurable (fun p : Vec d × Vec d => vecDot (radProj p.1) p.2) :=
    measurable_vecDot.comp ((measurable_radProj.comp measurable_fst).prodMk measurable_snd)
  exact (Real.continuous_cosh.measurable.comp hδ).add
    (hc.mul (Real.continuous_sinh.measurable.comp hδ))

private lemma measurable_mamsKick (ε : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsKick p.1 ε p.2) := by
  unfold mamsKick mamsUnitForce
  have hδ : Measurable (fun p : Vec d × Vec d => mamsKickDelta p.1 ε) :=
    (measurable_mamsKickDelta ε).comp measurable_fst
  have he : Measurable (fun p : Vec d × Vec d => radProj p.1) :=
    measurable_radProj.comp measurable_fst
  have hc : Measurable (fun p : Vec d × Vec d => vecDot (radProj p.1) p.2) :=
    measurable_vecDot.comp (he.prodMk measurable_snd)
  have hdenom : Measurable (fun p : Vec d × Vec d =>
      Real.cosh (mamsKickDelta p.1 ε) + vecDot (radProj p.1) p.2 * Real.sinh (mamsKickDelta p.1 ε)) :=
    (Real.continuous_cosh.measurable.comp hδ).add
      (hc.mul (Real.continuous_sinh.measurable.comp hδ))
  have hcoeff : Measurable (fun p : Vec d × Vec d =>
      Real.sinh (mamsKickDelta p.1 ε) +
        vecDot (radProj p.1) p.2 * (Real.cosh (mamsKickDelta p.1 ε) - 1)) :=
    (Real.continuous_sinh.measurable.comp hδ).add
      (hc.mul ((Real.continuous_cosh.measurable.comp hδ).sub measurable_const))
  exact measurable_pi_iff.2 fun i =>
    (((measurable_pi_apply i).comp measurable_snd).add
      (hcoeff.mul ((measurable_pi_apply i).comp he))).div hdenom

private lemma measurable_mamsKickLogJac (ε : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsKickLogJac p.1 ε p.2) :=
  measurable_const.mul (Real.measurable_log.comp (measurable_mamsKickDenom ε))

private lemma measurable_mamsKickPhase {F : Vec d → Vec d} (hF : Measurable F) (ε : ℝ) :
    Measurable (mamsKickPhase F ε) := by
  have harg : Measurable (fun xu : Vec d × Vec d => (F xu.1, xu.2)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable (fun xu : Vec d × Vec d => mamsKick (F xu.1) ε xu.2) := by
    have heq : (fun xu : Vec d × Vec d => mamsKick (F xu.1) ε xu.2) =
        (fun p : Vec d × Vec d => mamsKick p.1 ε p.2) ∘ (fun xu : Vec d × Vec d => (F xu.1, xu.2)) := by
      funext xu; rfl
    rw [heq]
    exact (measurable_mamsKick ε).comp harg
  have h2 : Measurable (fun xu : Vec d × Vec d => mamsKickLogJac (F xu.1) ε xu.2) := by
    have heq : (fun xu : Vec d × Vec d => mamsKickLogJac (F xu.1) ε xu.2) =
        (fun p : Vec d × Vec d => mamsKickLogJac p.1 ε p.2) ∘ (fun xu : Vec d × Vec d => (F xu.1, xu.2)) := by
      funext xu; rfl
    rw [heq]
    exact (measurable_mamsKickLogJac ε).comp harg
  have hphase : mamsKickPhase F ε = fun xu : Vec d × Vec d =>
      ((xu.1, mamsKick (F xu.1) ε xu.2), mamsKickLogJac (F xu.1) ε xu.2) := by
    funext xu; rfl
  rw [hphase]
  exact (measurable_fst.prodMk h1).prodMk h2

private lemma measurable_mamsMn2MacroStep {F : Vec d → Vec d} (hF : Measurable F) (lam ε : ℝ) :
    Measurable (mamsMn2MacroStep F lam ε) := by
  set dEdge := lam * (2 * ε)
  set dMid := (1 - 2 * lam) * (2 * ε)
  have hs1 : Measurable (mamsDrift (d := d) dEdge) := measurable_mamsDrift dEdge
  have hk1 : Measurable (fun xu : Vec d × Vec d => mamsKickPhase F ε (mamsDrift dEdge xu)) :=
    (measurable_mamsKickPhase hF ε).comp hs1
  have hs3 : Measurable (fun xu : Vec d × Vec d =>
      mamsDrift dMid (mamsKickPhase F ε (mamsDrift dEdge xu)).1) :=
    (measurable_mamsDrift dMid).comp (measurable_fst.comp hk1)
  have hk2 : Measurable (fun xu : Vec d × Vec d =>
      mamsKickPhase F ε (mamsDrift dMid (mamsKickPhase F ε (mamsDrift dEdge xu)).1)) :=
    (measurable_mamsKickPhase hF ε).comp hs3
  have hs5 : Measurable (fun xu : Vec d × Vec d =>
      mamsDrift dEdge
        (mamsKickPhase F ε (mamsDrift dMid (mamsKickPhase F ε (mamsDrift dEdge xu)).1)).1) :=
    (measurable_mamsDrift dEdge).comp (measurable_fst.comp hk2)
  exact hs5.prodMk ((measurable_snd.comp hk1).add (measurable_snd.comp hk2))

private lemma measurable_mamsMn2Traj {F : Vec d → Vec d} (hF : Measurable F) (lam ε : ℝ) :
    ∀ m : ℕ, Measurable (mamsMn2Traj F lam ε m)
  | 0 => measurable_id.prodMk measurable_const
  | m + 1 => by
      have hm1 := measurable_mamsMn2MacroStep hF lam ε
      have hm2 := (measurable_mamsMn2Traj hF lam ε m).comp (measurable_fst.comp hm1)
      have heq : mamsMn2Traj F lam ε (m + 1) = fun xu =>
          ((mamsMn2Traj F lam ε m (mamsMn2MacroStep F lam ε xu).1).1,
           (mamsMn2MacroStep F lam ε xu).2 + (mamsMn2Traj F lam ε m (mamsMn2MacroStep F lam ε xu).1).2) := by
        funext xu
        simp [mamsMn2Traj]
      rw [heq]
      exact (measurable_fst.comp hm2).prodMk ((measurable_snd.comp hm1).add (measurable_snd.comp hm2))

private lemma measurable_velFlip : Measurable (velFlip (d := d)) :=
  measurable_fst.prodMk measurable_snd.neg

private lemma velFlip_invol (xu : Vec d × Vec d) : velFlip (velFlip xu) = xu := by
  rcases xu with ⟨x, u⟩
  simp [velFlip]

private lemma measurable_mhAlpha :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => mhAlpha p.1 p.2 := by
  unfold mhAlpha
  have hset : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  exact Measurable.ite hset measurable_const
    (measurable_const.min (measurable_snd.div measurable_fst))

private lemma mhAlpha_mul_self {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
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

private lemma one_sub_mhAlpha_mul_self {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (1 - mhAlpha a b) * a = a - min a b := by
  rw [ENNReal.sub_mul (fun _ _ => ha), one_mul, mhAlpha_mul_self ha]

private lemma measurable_mamsPartialRefresh (c s : ℝ) :
    Measurable (fun p : Vec d × Vec d => mamsPartialRefresh c s p.1 p.2) := by
  unfold mamsPartialRefresh
  have hproj : Measurable (fun p : Vec d × Vec d => vecDot p.2 p.1) :=
    measurable_vecDot.comp (measurable_snd.prodMk measurable_fst)
  have hperp : Measurable (fun p : Vec d × Vec d => fun i => p.2 i - vecDot p.2 p.1 * p.1 i) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_snd).sub
        (hproj.mul ((measurable_pi_apply i).comp measurable_fst))
  have hnrm : Measurable (fun p : Vec d × Vec d =>
      euclNorm (fun i => p.2 i - vecDot p.2 p.1 * p.1 i)) :=
    measurable_euclNorm.comp hperp
  have hset : MeasurableSet {p : Vec d × Vec d |
      euclNorm (fun i => p.2 i - vecDot p.2 p.1 * p.1 i) = 0} :=
    (measurableSet_singleton 0).preimage hnrm
  have hthen : Measurable (fun p : Vec d × Vec d => fun i => c * p.1 i) :=
    measurable_pi_iff.2 fun i => measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  have helse : Measurable (fun p : Vec d × Vec d => fun i =>
      c * p.1 i + (s / euclNorm (fun j => p.2 j - vecDot p.2 p.1 * p.1 j)) *
        (p.2 i - vecDot p.2 p.1 * p.1 i)) :=
    measurable_pi_iff.2 fun i =>
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_const.div hnrm).mul ((measurable_pi_apply i).comp hperp))
  exact Measurable.ite hset hthen helse

private lemma measurable_mamsRefreshOp (c s : ℝ) {f : Vec d × Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (mamsRefreshOp c s f) := by
  have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
  have hpair : Measurable (fun p : (Vec d × Vec d) × Vec d => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have href : Measurable (fun p : (Vec d × Vec d) × Vec d => mamsPartialRefresh c s p.1.2 p.2) := by
    have heq : (fun p : (Vec d × Vec d) × Vec d => mamsPartialRefresh c s p.1.2 p.2) =
        (fun q : Vec d × Vec d => mamsPartialRefresh c s q.1 q.2) ∘
          (fun p : (Vec d × Vec d) × Vec d => (p.1.2, p.2)) := by
      funext p; rfl
    rw [heq]
    exact (measurable_mamsPartialRefresh c s).comp hpair
  have hmap : Measurable (fun p : (Vec d × Vec d) × Vec d =>
      (p.1.1, mamsPartialRefresh c s p.1.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk href
  have hint : Measurable (fun p : (Vec d × Vec d) × Vec d =>
      f (p.1.1, mamsPartialRefresh c s p.1.2 p.2)) := by
    have heq : (fun p : (Vec d × Vec d) × Vec d => f (p.1.1, mamsPartialRefresh c s p.1.2 p.2)) =
        f ∘ (fun p : (Vec d × Vec d) × Vec d => (p.1.1, mamsPartialRefresh c s p.1.2 p.2)) := by
      funext p; rfl
    rw [heq]
    exact hf.comp hmap
  have hop : mamsRefreshOp c s f = fun xu : Vec d × Vec d =>
      ∫⁻ ξ, f (xu.1, mamsPartialRefresh c s xu.2 ξ) ∂(stdGaussMeasure d) := by
    funext xu; rfl
  rw [hop]
  exact hint.lintegral_prod_right'

private lemma measurable_mamsMhExpect {ρ : Vec d → ℝ≥0∞} (hρ : Measurable ρ)
    {Φ : Vec d × Vec d → Vec d × Vec d} (hΦ : Measurable Φ)
    {lj : Vec d × Vec d → ℝ} (hlj : Measurable lj)
    {f : Vec d × Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (mamsMhExpect ρ Φ lj f) := by
  unfold mamsMhExpect
  have hρ0 : Measurable (fun xu : Vec d × Vec d => ρ xu.1) := hρ.comp measurable_fst
  have hρ1 : Measurable (fun xu : Vec d × Vec d =>
      ρ (Φ xu).1 * ENNReal.ofReal (Real.exp (lj xu))) :=
    (hρ.comp (measurable_fst.comp hΦ)).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hlj))
  have hα : Measurable (fun xu : Vec d × Vec d =>
      mhAlpha (ρ xu.1) (ρ (Φ xu).1 * ENNReal.ofReal (Real.exp (lj xu)))) :=
    measurable_mhAlpha.comp (hρ0.prodMk hρ1)
  exact (hα.mul (hf.comp hΦ)).add ((measurable_const.sub hα).mul (hf.comp measurable_velFlip))

private lemma lintegral_withDensity_prod_sphereUnif {ρ : Vec d → ℝ≥0∞} (hρ : Measurable ρ)
    {G : Vec d × Vec d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ xu, G xu ∂((volume.withDensity ρ).prod (sphereUnif d)) =
      ∫⁻ xu, ρ xu.1 * G xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  rw [lintegral_prod _ hG.aemeasurable]
  have hinner_meas : Measurable (fun x : Vec d => ∫⁻ u, G (x, u) ∂(sphereUnif d)) :=
    hG.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ hinner_meas]
  have hprod_meas : Measurable (fun xu : Vec d × Vec d => ρ xu.1 * G xu) :=
    (hρ.comp measurable_fst).mul hG
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  have hGx : Measurable (fun u : Vec d => G (x, u)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hGx]

end Helpers

/-! ## Section 2: Target 8 — MN2 trajectory norm preservation -/

private lemma mamsMn2MacroStep_norm_one (hNorm : Cascade.mamsKickNormOne)
    {d : ℕ} (hd : 2 ≤ d) (F : Vec d → Vec d) (lam ε : ℝ) (xu : Vec d × Vec d)
    (hu : sqn xu.2 = 1) :
    sqn (mamsMn2MacroStep F lam ε xu).1.2 = 1 := by
  unfold mamsMn2MacroStep mamsKickPhase mamsDrift
  dsimp only
  have h1 : sqn (mamsKick (F fun i => xu.1 i + lam * (2 * ε) * xu.2 i) ε xu.2) = 1 :=
    hNorm hd _ _ ε hu
  exact hNorm hd _ _ ε h1

/-- Target 8 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory preserves `S^{d-1}`,
parameterized by `Cascade.mamsKickNormOne`. -/
theorem mamsMn2NormOne_of (hNorm : Cascade.mamsKickNormOne) : Cascade.mamsMn2NormOne := by
  intro d hd F lam ε m
  induction m with
  | zero =>
      intro xu hu
      simpa [mamsMn2Traj] using hu
  | succ m ih =>
      intro xu hu
      have h1 : sqn (mamsMn2MacroStep F lam ε xu).1.2 = 1 :=
        mamsMn2MacroStep_norm_one hNorm hd F lam ε xu hu
      simpa [mamsMn2Traj] using ih (mamsMn2MacroStep F lam ε xu).1 h1

/-! ## Section 3: Target 9 — MN2 trajectory reversibility & opposite log-Jacobian -/

private lemma mamsDrift_reversible {d : ℕ} (h : ℝ) (xu : Vec d × Vec d) :
    mamsDrift h (velFlip (mamsDrift h xu)) = velFlip xu := by
  rcases xu with ⟨x, u⟩
  ext i
  · simp [mamsDrift, velFlip]
  · simp [mamsDrift, velFlip]

private lemma mamsKickPhase_reversible (hRev : Cascade.mamsKickReversible)
    {d : ℕ} (hd : 2 ≤ d) (F : Vec d → Vec d) (ε : ℝ) (xu : Vec d × Vec d)
    (hu : sqn xu.2 = 1) :
    let res := mamsKickPhase F ε xu
    let rev := mamsKickPhase F ε (velFlip res.1)
    rev.1 = velFlip xu ∧ rev.2 = -res.2 := by
  rcases xu with ⟨x, u⟩
  obtain ⟨hinv, _, hdenom⟩ := hRev hd (F x) u ε hu
  dsimp only [mamsKickPhase, velFlip]
  constructor
  · ext i
    · rfl
    · exact congrFun hinv i
  · unfold mamsKickLogJac
    have h1ne : mamsKickDenom (F x) ε u ≠ 0 := left_ne_zero_of_mul_eq_one hdenom
    have h2ne : mamsKickDenom (F x) ε (-mamsKick (F x) ε u) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hdenom
    have hlog_sum :
        Real.log (mamsKickDenom (F x) ε u) +
          Real.log (mamsKickDenom (F x) ε (-mamsKick (F x) ε u)) = 0 := by
      rw [← Real.log_mul h1ne h2ne, hdenom, Real.log_one]
    have hlog_neg :
        Real.log (mamsKickDenom (F x) ε (-mamsKick (F x) ε u)) =
          -Real.log (mamsKickDenom (F x) ε u) := by
      linarith
    rw [hlog_neg]
    ring

private lemma mamsMn2MacroStep_reversible (hNorm : Cascade.mamsKickNormOne)
    (hRev : Cascade.mamsKickReversible)
    {d : ℕ} (hd : 2 ≤ d) (F : Vec d → Vec d) (lam ε : ℝ) (xu : Vec d × Vec d)
    (hu : sqn xu.2 = 1) :
    let res := mamsMn2MacroStep F lam ε xu
    let rev := mamsMn2MacroStep F lam ε (velFlip res.1)
    rev.1 = velFlip xu ∧ rev.2 = -res.2 := by
  set dEdge := lam * (2 * ε)
  set dMid := (1 - 2 * lam) * (2 * ε)
  set s1 := mamsDrift dEdge xu
  set k1 := mamsKickPhase F ε s1
  set s3 := mamsDrift dMid k1.1
  set k2 := mamsKickPhase F ε s3
  set s5 := mamsDrift dEdge k2.1
  have hs1_norm : sqn s1.2 = 1 := hu
  have hk1_norm : sqn k1.1.2 = 1 := hNorm hd (F s1.1) s1.2 ε hs1_norm
  have hs3_norm : sqn s3.2 = 1 := hk1_norm
  have hrev_d5 : mamsDrift dEdge (velFlip s5) = velFlip k2.1 :=
    mamsDrift_reversible dEdge k2.1
  have hrev_k2 := mamsKickPhase_reversible hRev hd F ε s3 hs3_norm
  have hrev_d3 : mamsDrift dMid (velFlip s3) = velFlip k1.1 :=
    mamsDrift_reversible dMid k1.1
  have hrev_k1 := mamsKickPhase_reversible hRev hd F ε s1 hs1_norm
  have hrev_d1 : mamsDrift dEdge (velFlip s1) = velFlip xu :=
    mamsDrift_reversible dEdge xu
  have hres : mamsMn2MacroStep F lam ε xu = (s5, k1.2 + k2.2) := rfl
  have hrev : mamsMn2MacroStep F lam ε (velFlip s5) = (velFlip xu, -k2.2 + -k1.2) := by
    unfold mamsMn2MacroStep
    dsimp only
    change (mamsDrift dEdge (mamsKickPhase F ε (mamsDrift dMid
      (mamsKickPhase F ε (mamsDrift dEdge (velFlip s5))).1)).1,
      (mamsKickPhase F ε (mamsDrift dEdge (velFlip s5))).2 +
      (mamsKickPhase F ε (mamsDrift dMid
        (mamsKickPhase F ε (mamsDrift dEdge (velFlip s5))).1)).2) = _
    rw [hrev_d5, hrev_k2.1, hrev_k2.2, hrev_d3, hrev_k1.1, hrev_k1.2, hrev_d1]
  rw [hres]
  dsimp only
  rw [hrev]
  exact ⟨rfl, by ring⟩

private lemma mamsMn2Traj_succ_right {d : ℕ} (F : Vec d → Vec d) (lam ε : ℝ) :
    ∀ (m : ℕ) (xu : Vec d × Vec d),
      mamsMn2Traj F lam ε (m + 1) xu =
        let res := mamsMn2Traj F lam ε m xu
        let step := mamsMn2MacroStep F lam ε res.1
        (step.1, res.2 + step.2)
  | 0, xu => by
      simp [mamsMn2Traj]
  | m + 1, xu => by
      have ih := mamsMn2Traj_succ_right F lam ε m (mamsMn2MacroStep F lam ε xu).1
      conv_lhs => unfold mamsMn2Traj
      dsimp only
      rw [ih]
      dsimp only
      conv_rhs => unfold mamsMn2Traj
      dsimp only
      ext <;> simp [add_assoc]

/-- Target 9 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory is strictly
time-reversible under `velFlip` with exact opposite log-Jacobian, parameterized by
`Cascade.mamsKickNormOne` and `Cascade.mamsKickReversible`. -/
theorem mamsMn2Reversible_of (hNorm : Cascade.mamsKickNormOne)
    (hRev : Cascade.mamsKickReversible) : Cascade.mamsMn2Reversible := by
  intro d hd F lam ε m
  induction m with
  | zero =>
      intro xu _
      simp [mamsMn2Traj, velFlip_invol]
  | succ m ih =>
      intro xu hu
      set st1 := mamsMn2MacroStep F lam ε xu
      set st2 := mamsMn2Traj F lam ε m st1.1
      have hst1_norm : sqn st1.1.2 = 1 :=
        mamsMn2MacroStep_norm_one hNorm hd F lam ε xu hu
      have hih := ih st1.1 hst1_norm
      have hstep := mamsMn2MacroStep_reversible hNorm hRev hd F lam ε xu hu
      have htraj_eq : mamsMn2Traj F lam ε (m + 1) xu = (st2.1, st1.2 + st2.2) := rfl
      rw [htraj_eq]
      dsimp only
      rw [mamsMn2Traj_succ_right F lam ε m (velFlip st2.1)]
      dsimp only
      have hrev_tail_fst : (mamsMn2Traj F lam ε m (velFlip st2.1)).1 = velFlip st1.1 := by
        have h := congrArg velFlip hih.1
        simpa [velFlip_invol] using h
      have hrev_tail_snd : (mamsMn2Traj F lam ε m (velFlip st2.1)).2 = -st2.2 := hih.2
      rw [hrev_tail_fst, hrev_tail_snd, hstep.1, hstep.2]
      exact ⟨velFlip_invol xu, by ring⟩

/-! ## Section 4: Target 10 — MN2 trajectory pushforward Jacobian -/

private lemma mamsDrift_pushforward {d : ℕ} (h : ℝ) {g : Vec d × Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ xu, g (mamsDrift h xu) ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, g xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  have hgm : Measurable (fun xu : Vec d × Vec d => g (mamsDrift h xu)) :=
    hg.comp (measurable_mamsDrift h)
  rw [lintegral_prod_symm _ hgm.aemeasurable, lintegral_prod_symm _ hg.aemeasurable]
  congr 1
  funext u
  have hshift : ∀ x : Vec d, mamsDrift h (x, u) = (x + (fun i => h * u i), u) := fun _ => rfl
  simp_rw [hshift]
  exact lintegral_add_right_eq_self (fun x : Vec d => g (x, u)) (fun i => h * u i)

private lemma mamsKickPhase_pushforward (hJac : Cascade.mamsKickSphericalJacobian)
    {d : ℕ} (hd : 2 ≤ d) {F : Vec d → Vec d} (hF : Measurable F) (ε : ℝ)
    {g : Vec d × Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ xu, g (mamsKickPhase F ε xu).1 * ENNReal.ofReal (Real.exp (mamsKickPhase F ε xu).2)
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, g xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  have hk := measurable_mamsKickPhase hF ε
  have hint : Measurable (fun xu : Vec d × Vec d =>
      g (mamsKickPhase F ε xu).1 * ENNReal.ofReal (Real.exp (mamsKickPhase F ε xu).2)) :=
    (hg.comp (measurable_fst.comp hk)).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_snd.comp hk)))
  rw [lintegral_prod _ hint.aemeasurable, lintegral_prod _ hg.aemeasurable]
  congr 1
  funext x
  exact hJac hd (F x) ε (fun u => g (x, u)) (hg.comp (measurable_const.prodMk measurable_id))

private lemma pushforward_jac_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ₁ Φ₂ : α → α} {lj₁ lj₂ : α → ℝ}
    (hΦ₂ : Measurable Φ₂) (hlj₂ : Measurable lj₂)
    (h1 : ∀ g : α → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (Φ₁ z) * ENNReal.ofReal (Real.exp (lj₁ z)) ∂μ = ∫⁻ z, g z ∂μ)
    (h2 : ∀ g : α → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (Φ₂ z) * ENNReal.ofReal (Real.exp (lj₂ z)) ∂μ = ∫⁻ z, g z ∂μ)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (Φ₂ (Φ₁ z)) * ENNReal.ofReal (Real.exp (lj₁ z + lj₂ (Φ₁ z))) ∂μ =
      ∫⁻ z, g z ∂μ := by
  have hrewrite : ∀ z : α,
      g (Φ₂ (Φ₁ z)) * ENNReal.ofReal (Real.exp (lj₁ z + lj₂ (Φ₁ z))) =
        (g (Φ₂ (Φ₁ z)) * ENNReal.ofReal (Real.exp (lj₂ (Φ₁ z)))) *
          ENNReal.ofReal (Real.exp (lj₁ z)) := by
    intro z
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  simp_rw [hrewrite]
  have hg' : Measurable (fun w : α => g (Φ₂ w) * ENNReal.ofReal (Real.exp (lj₂ w))) :=
    (hg.comp hΦ₂).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hlj₂))
  rw [h1 _ hg', h2 _ hg]

private lemma mamsMn2MacroStep_pushforward (hJac : Cascade.mamsKickSphericalJacobian)
    {d : ℕ} (hd : 2 ≤ d) {F : Vec d → Vec d} (hF : Measurable F) (lam ε : ℝ)
    {g : Vec d × Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ xu, g (mamsMn2MacroStep F lam ε xu).1 * ENNReal.ofReal (Real.exp (mamsMn2MacroStep F lam ε xu).2)
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, g xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  set dEdge := lam * (2 * ε)
  set dMid := (1 - 2 * lam) * (2 * ε)
  have hD : ∀ (h : ℝ) (q : Vec d × Vec d → ℝ≥0∞), Measurable q →
      ∫⁻ xu, q (mamsDrift h xu) * ENNReal.ofReal (Real.exp 0)
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, q xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) := by
    intro h q hq
    simpa [Real.exp_zero] using mamsDrift_pushforward h hq
  have hK : ∀ q : Vec d × Vec d → ℝ≥0∞, Measurable q →
      ∫⁻ xu, q (mamsKickPhase F ε xu).1 * ENNReal.ofReal (Real.exp (mamsKickPhase F ε xu).2)
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, q xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) :=
    fun _ hq => mamsKickPhase_pushforward hJac hd hF ε hq
  have hKmeas := measurable_mamsKickPhase hF ε
  have hstage1 : ∀ q : Vec d × Vec d → ℝ≥0∞, Measurable q →
      ∫⁻ xu, q (mamsDrift dEdge (mamsKickPhase F ε xu).1) *
        ENNReal.ofReal (Real.exp ((mamsKickPhase F ε xu).2 + 0))
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, q xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) :=
    fun _ hq => pushforward_jac_comp (measurable_mamsDrift dEdge) measurable_const hK (hD dEdge) hq
  have hstage2 : ∀ q : Vec d × Vec d → ℝ≥0∞, Measurable q →
      ∫⁻ xu, q (mamsDrift dEdge (mamsKickPhase F ε (mamsDrift dMid xu)).1) *
        ENNReal.ofReal (Real.exp (0 + ((mamsKickPhase F ε (mamsDrift dMid xu)).2 + 0)))
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, q xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) :=
    fun _ hq => pushforward_jac_comp
      ((measurable_mamsDrift dEdge).comp (measurable_fst.comp hKmeas))
      ((measurable_snd.comp hKmeas).add measurable_const) (hD dMid) hstage1 hq
  have hstage3 : ∀ q : Vec d × Vec d → ℝ≥0∞, Measurable q →
      ∫⁻ xu, q (mamsDrift dEdge (mamsKickPhase F ε (mamsDrift dMid (mamsKickPhase F ε xu).1)).1) *
        ENNReal.ofReal (Real.exp ((mamsKickPhase F ε xu).2 +
          (0 + ((mamsKickPhase F ε (mamsDrift dMid (mamsKickPhase F ε xu).1)).2 + 0))))
        ∂((volume : Measure (Vec d)).prod (sphereUnif d)) =
      ∫⁻ xu, q xu ∂((volume : Measure (Vec d)).prod (sphereUnif d)) :=
    fun _ hq => pushforward_jac_comp
      ((measurable_mamsDrift dEdge).comp
        ((measurable_fst.comp hKmeas).comp (measurable_mamsDrift dMid)))
      (measurable_const.add (((measurable_snd.comp hKmeas).comp (measurable_mamsDrift dMid)).add
        measurable_const))
      hK hstage2 hq
  have hstage4 := pushforward_jac_comp
    ((measurable_mamsDrift dEdge).comp
      ((measurable_fst.comp hKmeas).comp
        ((measurable_mamsDrift dMid).comp (measurable_fst.comp hKmeas))))
    ((measurable_snd.comp hKmeas).add
      (measurable_const.add
        (((measurable_snd.comp hKmeas).comp
          ((measurable_mamsDrift dMid).comp (measurable_fst.comp hKmeas))).add
        measurable_const)))
    (hD dEdge) hstage3 hg
  simpa [mamsMn2MacroStep, dEdge, dMid, zero_add, add_zero] using hstage4

/-- Target 10 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory pushes
`volume.prod (sphereUnif d)` forward with exact Jacobian density `exp(logJac_m(x, u))`,
parameterized by `Cascade.mamsKickSphericalJacobian`. -/
theorem mamsMn2PushforwardJacobian_of (hJac : Cascade.mamsKickSphericalJacobian) :
    Cascade.mamsMn2PushforwardJacobian := by
  intro d hd F hF lam ε m
  induction m with
  | zero =>
      intro g _
      simp [mamsMn2Traj]
  | succ m ih =>
      intro g hg
      have htraj_meas := measurable_mamsMn2Traj hF lam ε m
      have hcomp := pushforward_jac_comp
        (Φ₁ := fun xu => (mamsMn2MacroStep F lam ε xu).1)
        (lj₁ := fun xu => (mamsMn2MacroStep F lam ε xu).2)
        (Φ₂ := fun xu => (mamsMn2Traj F lam ε m xu).1)
        (lj₂ := fun xu => (mamsMn2Traj F lam ε m xu).2)
        (measurable_fst.comp htraj_meas) (measurable_snd.comp htraj_meas)
        (fun _ hq => mamsMn2MacroStep_pushforward hJac hd hF lam ε hq) ih hg
      simpa [mamsMn2Traj] using hcomp

/-! ## Section 5: Target 11 — MAMS MH skew-detailed balance & target invariance -/

private lemma velFlip_measurePreserving (hOrth : Cascade.mamsOrthogonalInvariant) (d : ℕ) :
    MeasurePreserving (velFlip (d := d))
      ((volume : Measure (Vec d)).prod (sphereUnif d))
      ((volume : Measure (Vec d)).prod (sphereUnif d)) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  have hneg_orth : ((-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) * (-1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simp
  have hneg_mp : MeasurePreserving (fun u : Vec d => -u) (sphereUnif d) (sphereUnif d) := by
    have h := hOrth (-1 : Matrix (Fin d) (Fin d) ℝ) hneg_orth
    have heq : (fun u : Vec d => (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) = fun u : Vec d => -u := by
      funext u
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rwa [heq] at h
  exact (MeasurePreserving.id (volume : Measure (Vec d))).prod hneg_mp

/-- Target 11 (`mams.rs:1375–1420`): the MAMS MH kernel satisfies exact skew-detailed balance
and leaves `(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant, parameterized by
Slice 1 properties. -/
theorem mamsMhSkewDetailedBalance_of (hNorm : Cascade.mamsKickNormOne)
    (hRev : Cascade.mamsKickReversible) (hJac : Cascade.mamsKickSphericalJacobian)
    (hOrth : Cascade.mamsOrthogonalInvariant) : Cascade.mamsMhSkewDetailedBalance := by
  intro d hd ρ hρ hρTop F hF lam ε m
  dsimp only
  intro f hf
  set μ0 : Measure (Vec d × Vec d) := (volume : Measure (Vec d)).prod (sphereUnif d)
  set Φ : Vec d × Vec d → Vec d × Vec d := fun z => (mamsMn2Traj F lam ε m z).1
  set lj : Vec d × Vec d → ℝ := fun z => (mamsMn2Traj F lam ε m z).2
  set J : Vec d × Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (lj z))
  set Ψ : Vec d × Vec d → Vec d × Vec d := fun z => velFlip (Φ z)
  have htraj_meas := measurable_mamsMn2Traj hF lam ε m
  have hΦ_meas : Measurable Φ := measurable_fst.comp htraj_meas
  have hlj_meas : Measurable lj := measurable_snd.comp htraj_meas
  have hJ_meas : Measurable J := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hlj_meas)
  have hvel_mp := velFlip_measurePreserving hOrth d
  have hΨ_jac : ∀ g : Vec d × Vec d → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (Ψ z) * J z ∂μ0 = ∫⁻ z, g z ∂μ0 := by
    intro g hg
    have h1 := mamsMn2PushforwardJacobian_of hJac hd F hF lam ε m
      (fun z => g (velFlip z)) (hg.comp measurable_velFlip)
    rw [h1]
    exact hvel_mp.lintegral_comp hg
  -- Rewrite both sides as integrals against μ0 = volume.prod (sphereUnif d).
  rw [lintegral_withDensity_prod_sphereUnif hρ (measurable_mamsMhExpect hρ hΦ_meas hlj_meas hf),
      lintegral_withDensity_prod_sphereUnif hρ hf]
  -- Pointwise algebraic simplification of the MH integrand using ρ x ≠ ⊤.
  have hsplit : ∀ z : Vec d × Vec d,
      ρ z.1 * mamsMhExpect ρ Φ lj f z =
        min (ρ z.1) (ρ (Φ z).1 * J z) * f (Φ z) +
        (ρ z.1 - min (ρ z.1) (ρ (Φ z).1 * J z)) * f (velFlip z) := by
    intro z
    unfold mamsMhExpect
    dsimp only
    rw [mul_add, ← mul_assoc, mul_comm (ρ z.1) (mhAlpha _ _), mhAlpha_mul_self (hρTop z.1),
        ← mul_assoc, mul_comm (ρ z.1) (1 - mhAlpha _ _), one_sub_mhAlpha_mul_self (hρTop z.1)]
  simp_rw [hsplit]
  have hm_min : Measurable (fun z : Vec d × Vec d => min (ρ z.1) (ρ (Φ z).1 * J z)) :=
    (hρ.comp measurable_fst).min ((hρ.comp (measurable_fst.comp hΦ_meas)).mul hJ_meas)
  have hm_acc : Measurable (fun z : Vec d × Vec d =>
      min (ρ z.1) (ρ (Φ z).1 * J z) * f (Φ z)) :=
    hm_min.mul (hf.comp hΦ_meas)
  have hm_acc_flip : Measurable (fun z : Vec d × Vec d =>
      min (ρ z.1) (ρ (Φ z).1 * J z) * f (velFlip z)) :=
    hm_min.mul (hf.comp measurable_velFlip)
  rw [lintegral_add_left hm_acc]
  -- Skew-detailed balance on the acceptance integral via Ψ = velFlip ∘ Φ.
  have hacc_eq :
      ∫⁻ z, min (ρ z.1) (ρ (Φ z).1 * J z) * f (Φ z) ∂μ0 =
        ∫⁻ w, min (ρ w.1) (ρ (Φ w).1 * J w) * f (velFlip w) ∂μ0 := by
    rw [← hΨ_jac (fun w => min (ρ w.1) (ρ (Φ w).1 * J w) * f (velFlip w)) hm_acc_flip]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_prod_sphereUnif_sqn_eq_one hd] with z hz
    have hrev := mamsMn2Reversible_of hNorm hRev hd F lam ε m z hz
    have hΨ_invol : Ψ (Ψ z) = z := hrev.1
    have hΦ_Ψ : Φ (Ψ z) = velFlip z := by
      have h := congrArg velFlip hΨ_invol
      simpa [Ψ, velFlip_invol] using h
    have hJ_mul : J (Ψ z) * J z = 1 := by
      simp only [J, lj, Ψ, Φ]
      rw [hrev.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
    have hmin_mul : ∀ a b c : ℝ≥0∞, min a b * c = min (a * c) (b * c) := by
      intro a b c
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (by gcongr)]
      · rw [min_eq_right h, min_eq_right (by gcongr)]
    have hΨ_fst : (Ψ z).1 = (Φ z).1 := rfl
    have hvel_Ψ : velFlip (Ψ z) = Φ z := velFlip_invol (Φ z)
    have hΦ_Ψ_fst : (Φ (Ψ z)).1 = z.1 := by rw [hΦ_Ψ]; rfl
    rw [hΨ_fst, hvel_Ψ, hΦ_Ψ_fst]
    calc
      min (ρ z.1) (ρ (Φ z).1 * J z) * f (Φ z)
          = min (ρ (Φ z).1 * J z) (ρ z.1 * (J (Ψ z) * J z)) * f (Φ z) := by
            rw [hJ_mul, mul_one, min_comm]
      _ = (min (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) * J z) * f (Φ z) := by
            rw [hmin_mul (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) (J z), mul_assoc]
      _ = min (ρ (Φ z).1) (ρ z.1 * J (Ψ z)) * f (Φ z) * J z := by ring
  rw [hacc_eq, ← lintegral_add_left hm_acc_flip]
  -- Recombine acceptance and rejection terms on velFlip w, then undo velFlip.
  have hcomb : ∀ w : Vec d × Vec d,
      min (ρ w.1) (ρ (Φ w).1 * J w) * f (velFlip w) +
        (ρ w.1 - min (ρ w.1) (ρ (Φ w).1 * J w)) * f (velFlip w) =
      ρ (velFlip w).1 * f (velFlip w) := by
    intro w
    rw [← add_mul, add_tsub_cancel_of_le (min_le_left _ _)]
    rfl
  simp_rw [hcomb]
  exact hvel_mp.lintegral_comp ((hρ.comp measurable_fst).mul hf)

/-! ## Section 6: Target 12 — Full `mams_transition` invariance -/

private lemma mamsRefreshOp_invariant (hRef : Cascade.mamsPartialRefreshInvariant)
    {d : ℕ} (hd : 2 ≤ d) {ρ : Vec d → ℝ≥0∞} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsInvariantOp ((volume.withDensity ρ).prod (sphereUnif d)) (mamsRefreshOp c s) := by
  have : IsProbabilityMeasure (sphereUnif d) := isProbabilityMeasure_sphereUnif d
  intro f hf
  rw [lintegral_prod _ (measurable_mamsRefreshOp c s hf).aemeasurable,
      lintegral_prod _ hf.aemeasurable]
  congr 1
  funext x
  exact hRef hd c s hcs (fun u => f (x, u)) (hf.comp (measurable_const.prodMk measurable_id))

/-- Target 12 (`mams.rs:1150–1530`): full `mams_transition` (state-independent step-count
jittering + MN2 MH kernel + `partial_spherical_refresh_signed`) leaves
`(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant, parameterized by Slice 1
properties. -/
theorem mamsTransitionInvariant_of (hNorm : Cascade.mamsKickNormOne)
    (hRev : Cascade.mamsKickReversible) (hJac : Cascade.mamsKickSphericalJacobian)
    (hOrth : Cascade.mamsOrthogonalInvariant) (hRef : Cascade.mamsPartialRefreshInvariant) :
    Cascade.mamsTransitionInvariant := by
  intro d M hd ρ hρ hρTop F hF lam ε c s hcs steps w hw
  dsimp only
  intro f hf
  set μ := (volume.withDensity ρ).prod (sphereUnif d)
  have hrf_meas : Measurable (mamsRefreshOp c s f) := measurable_mamsRefreshOp c s hf
  have hterm_meas : ∀ j : Fin M, Measurable (fun xu : Vec d × Vec d =>
      mamsMhExpect ρ
        (fun z => (mamsMn2Traj F lam ε (steps j) z).1)
        (fun z => (mamsMn2Traj F lam ε (steps j) z).2)
        (mamsRefreshOp c s f) xu) := by
    intro j
    have htm := measurable_mamsMn2Traj hF lam ε (steps j)
    exact measurable_mamsMhExpect hρ (measurable_fst.comp htm) (measurable_snd.comp htm) hrf_meas
  have hterm_w : ∀ j : Fin M, Measurable (fun xu : Vec d × Vec d =>
      w j * mamsMhExpect ρ
        (fun z => (mamsMn2Traj F lam ε (steps j) z).1)
        (fun z => (mamsMn2Traj F lam ε (steps j) z).2)
        (mamsRefreshOp c s f) xu) :=
    fun j => measurable_const.mul (hterm_meas j)
  unfold mamsTransitionExpect
  rw [lintegral_finsetSum Finset.univ fun j _ => hterm_w j]
  calc
    ∑ j : Fin M, ∫⁻ xu, w j *
        mamsMhExpect ρ
          (fun z => (mamsMn2Traj F lam ε (steps j) z).1)
          (fun z => (mamsMn2Traj F lam ε (steps j) z).2)
          (mamsRefreshOp c s f) xu ∂μ
        = ∑ j : Fin M, w j * ∫⁻ xu,
            mamsMhExpect ρ
              (fun z => (mamsMn2Traj F lam ε (steps j) z).1)
              (fun z => (mamsMn2Traj F lam ε (steps j) z).2)
              (mamsRefreshOp c s f) xu ∂μ := by
          refine Finset.sum_congr rfl fun j _ => lintegral_const_mul (w j) (hterm_meas j)
    _ = ∑ j : Fin M, w j * ∫⁻ xu, mamsRefreshOp c s f xu ∂μ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mamsMhSkewDetailedBalance_of hNorm hRev hJac hOrth hd ρ hρ hρTop F hF lam ε
            (steps j) (mamsRefreshOp c s f) hrf_meas]
    _ = ∑ j : Fin M, w j * ∫⁻ xu, f xu ∂μ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mamsRefreshOp_invariant hRef hd c s hcs f hf]
    _ = (∑ j : Fin M, w j) * ∫⁻ xu, f xu ∂μ := by rw [← Finset.sum_mul]
    _ = ∫⁻ xu, f xu ∂μ := by rw [hw, one_mul]

/-! ## Section 7: Target 13 — Linear whitening change of variables -/

/-- Target 13 (`mams.rs:740–785`): linear whitening change of variables `θ = S *ᵥ x`. -/
theorem mamsWhiteningChangeOfVars : Cascade.mamsWhiteningChangeOfVars := by
  intro d S hS ρ hρ Tx hTx f hf
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  let e : Vec d ≃ᵐ Vec d :=
    { toFun := fun x => S *ᵥ x
      invFun := fun θ => S⁻¹ *ᵥ θ
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
      right_inv := fun θ => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
      measurable_toFun := (Matrix.toLin' S).toContinuousLinearMap.continuous.measurable
      measurable_invFun := (Matrix.toLin' S⁻¹).toContinuousLinearMap.continuous.measurable }
  let c : ℝ≥0∞ := ENNReal.ofReal |S.det|
  let ν : Measure (Vec d) := volume.withDensity (fun x => ρ (S *ᵥ x))
  have hmap : c • Measure.map e ν = volume.withDensity ρ := by
    have hpb := Pullback.pullback_generic d (affApply 0 S)
      (fun _ => (Matrix.toLin' S).toContinuousLinearMap)
      (Pullback.affApply_hasFDerivAt 0 S) (Pullback.affApply_bijective 0 S hS) ρ hρ
    have he_eq : (affApply 0 S) = (e : Vec d → Vec d) := by
      funext x
      simp [affApply]
      rfl
    have hdet : ENNReal.ofReal |(Matrix.toLin' S).toContinuousLinearMap.det| = c := by
      simp [c]
    rw [he_eq] at hpb
    simp only [hdet] at hpb
    have hwd : volume.withDensity (fun x : Vec d => ρ (e x) * c) = c • ν := by
      ext A hA
      rw [withDensity_apply _ hA, smul_apply, smul_eq_mul,
          withDensity_apply _ hA]
      simp_rw [mul_comm (ρ (e _)) c]
      exact lintegral_const_mul c (hρ.comp e.measurable)
    rw [hwd, Measure.map_smul c e.measurable.aemeasurable] at hpb
    exact hpb
  have hcov : ∀ g : Vec d → ℝ≥0∞,
      ∫⁻ θ, g θ ∂(volume.withDensity ρ) = c * ∫⁻ x, g (S *ᵥ x) ∂ν := by
    intro g
    rw [← hmap, lintegral_smul_measure, lintegral_map_equiv g e]
    rfl
  rw [hcov (fun θ => Tx (fun x => f (S *ᵥ x)) (S⁻¹ *ᵥ θ)), hcov f]
  have hcancel : ∀ x : Vec d, S⁻¹ *ᵥ (S *ᵥ x) = x := e.left_inv
  simp_rw [hcancel]
  rw [hTx (fun x => f (S *ᵥ x)) (hf.comp e.measurable)]

/-! ## Section 8: Unparameterized exports wired to `Cascade.MamsGeometry` -/

/-- Target 8 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory preserves `S^{d-1}`. -/
theorem mamsMn2NormOne : Cascade.mamsMn2NormOne :=
  mamsMn2NormOne_of Cascade.MamsGeometry.mamsKickNormOne

/-- Target 9 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory is strictly
time-reversible under `velFlip` with exact opposite log-Jacobian. -/
theorem mamsMn2Reversible : Cascade.mamsMn2Reversible :=
  mamsMn2Reversible_of Cascade.MamsGeometry.mamsKickNormOne Cascade.MamsGeometry.mamsKickReversible

/-- Target 10 (`mams.rs:794–862`): `m`-step Omelyan MN2 isokinetic trajectory pushes
`volume.prod (sphereUnif d)` forward with exact Jacobian density `exp(logJac_m(x, u))`. -/
theorem mamsMn2PushforwardJacobian : Cascade.mamsMn2PushforwardJacobian :=
  mamsMn2PushforwardJacobian_of Cascade.MamsGeometry.mamsKickSphericalJacobian

/-- Target 11 (`mams.rs:1375–1420`): the MAMS MH kernel satisfies exact skew-detailed balance
and leaves `(volume.withDensity ρ).prod (sphereUnif d)` strictly invariant. -/
theorem mamsMhSkewDetailedBalance : Cascade.mamsMhSkewDetailedBalance :=
  mamsMhSkewDetailedBalance_of
    Cascade.MamsGeometry.mamsKickNormOne
    Cascade.MamsGeometry.mamsKickReversible
    Cascade.MamsGeometry.mamsKickSphericalJacobian
    Cascade.MamsGeometry.mamsOrthogonalInvariant

/-- Target 12 (`mams.rs:1150–1530`): full `mams_transition` (step-count jitter + MN2 MH +
partial spherical refresh) leaves `(volume.withDensity ρ).prod (sphereUnif d)` invariant. -/
theorem mamsTransitionInvariant : Cascade.mamsTransitionInvariant :=
  mamsTransitionInvariant_of
    Cascade.MamsGeometry.mamsKickNormOne
    Cascade.MamsGeometry.mamsKickReversible
    Cascade.MamsGeometry.mamsKickSphericalJacobian
    Cascade.MamsGeometry.mamsOrthogonalInvariant
    Cascade.MamsGeometry.mamsPartialRefreshInvariant

end Cascade.MamsInvariance
