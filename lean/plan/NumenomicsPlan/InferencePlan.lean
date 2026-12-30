import NumenomicsPlan.Core
import Cascade.Transforms.GroupWhitening
import Cascade.Transforms.Pullback
import Cascade.Transforms.Shear
import Cascade.Transforms.DependentBasinEvidence
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.PassCerts
import NumenomicsPPL.HmmMarginal
import Mathlib.Tactic

/-!
# `NumenomicsPlan.InferencePlan` — Compositional Proof-Carrying Soundness for `inference-plan/v3`

Connects the executable 8-op JSON checker `NumenomicsPlan.checkPlan` and
`NumenomicsPlan.checkRewrite` directly to `pudding`'s measure-theoretic foundations:

1. **General density pullbacks & nested transport invariance (`groupWhitening_map_run_base`,
   `affineWhitening_map`, `affineWhitening_map_base`, `quadraticShear_map`,
   `RealizedTransport.map_pullbackMeasureOf`, `nested_pullback_totalMass`,
   `bridge_in_frozen_transport_coords`).**
2. **Certified elimination with Lean-checked `var_supports` + `support_deps`
   (`RealizedElimination.passAdmission_of_check`, `RealizedElimination.totalMass_eq`,
   `hmm_elimination_totalMass_eq`).**
3. **Production compositional soundness (`checkPlan_sound`, `checkPlan_bridgeLogZ_sound`,
   `checkPlan_basinEvidence_sound`, `checkPlan_basinEvidence_wrong_drop`,
   `checkRewrite_sound`):**
   * Carries `NormTag` (`ExactNorm` vs `UpToConstant`) across `Target`, `Eliminate`,
     `Pullback`, and `BridgeLogZ` (matching `numenomics-core/src/norm.rs` `#361`), proving
     that `ExactNorm` `BridgeLogZ` nodes target `ExactNorm` roots.
   * Certifies production basin modes `One` (default) and `IndepChains` under `PilotFrozen`
     via `Cascade.Transforms.BasinEvidence` (`DependentBasinEvidence`), while rejecting
     `BulkEss` and research-only `GuardedIndepChains`.
4. **Kernel-verified acceptance & accidental-drift rejection witnesses** covering Drift A–E,
   `NormTag` provenance rejections, discrete-support contradictions, and invalid rewrites.

All theorems are proved with zero `sorry` and strictly standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace NumenomicsPlan

/-! ## Section 1: General Density Pullbacks & Bridge in Frozen Transport Coordinates -/

/-- Exact normalizing-constant (`Set.univ`) invariance for `GroupWhitening.run es`. -/
theorem groupWhitening_map_run_base {d : ℕ}
    (es : List (Cascade.Transforms.GroupWhitening.Edge (Fin d)))
    (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    (volume.withDensity fun z =>
      p (Cascade.Transforms.GroupWhitening.run es z) *
        ENNReal.ofReal (Real.exp (Cascade.Transforms.GroupWhitening.logDet es z))) Set.univ =
    (volume.withDensity p) Set.univ := by
  have hm := congrArg (fun μ : Measure (Fin d → ℝ) => μ Set.univ)
    (Cascade.Transforms.GroupWhitening.map_run es p hp)
  simpa only [Measure.map_apply (Cascade.Transforms.GroupWhitening.measurable_run es)
    MeasurableSet.univ, Set.preimage_univ] using hm

/-- Exact pushforward change-of-variables for `AffineWhitening` (`Cascade.affApply shift S`
with `S.det ≠ 0`) on any measurable density `p`. -/
theorem affineWhitening_map {d : ℕ}
    (shift : Cascade.Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.det ≠ 0)
    (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (Cascade.affApply shift S)
      (volume.withDensity fun z => p (Cascade.affApply shift S z) * ENNReal.ofReal |S.det|) =
    volume.withDensity p := by
  have hgen := Cascade.Pullback.pullback_generic d (Cascade.affApply shift S)
    (fun _ => (Matrix.toLin' S).toContinuousLinearMap)
    (Cascade.Pullback.affApply_hasFDerivAt shift S)
    (Cascade.Pullback.affApply_bijective shift S hS) p hp
  simpa only [Cascade.Pullback.det_toContinuousLinearMap_toLin'] using hgen

/-- Exact normalizing-constant (`Set.univ`) invariance for `AffineWhitening`. -/
theorem affineWhitening_map_base {d : ℕ}
    (shift : Cascade.Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.det ≠ 0)
    (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    (volume.withDensity fun z =>
      p (Cascade.affApply shift S z) * ENNReal.ofReal |S.det|) Set.univ =
    (volume.withDensity p) Set.univ := by
  have hm := congrArg (fun μ : Measure (Fin d → ℝ) => μ Set.univ)
    (affineWhitening_map shift S hS p hp)
  have hmeas : Measurable (Cascade.affApply shift S) :=
    (Cascade.Pullback.affApply_contDiff shift S (n := 0)).continuous.measurable
  simpa only [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ] using hm

/-- Exact pushforward change-of-variables for `Cascade.QuadraticShear` (`det = 1`)
on any measurable density `p`. -/
theorem quadraticShear_map {d : ℕ}
    (sh : Cascade.QuadraticShear d) (hv : sh.Valid)
    (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map sh.apply (volume.withDensity fun z => p (sh.apply z) * ENNReal.ofReal 1) =
    volume.withDensity p := by
  have hbij : Function.Bijective sh.apply :=
    Function.bijective_iff_has_inverse.mpr
      ⟨sh.inverse, Cascade.Shear.inverse_apply sh hv, Cascade.Shear.apply_inverse sh hv⟩
  have hderiv : ∀ z, HasFDerivAt sh.apply (fderiv ℝ sh.apply z) z := fun z =>
    ((Cascade.Shear.hasFDerivAt_shear sh z).fderiv ▸ Cascade.Shear.hasFDerivAt_shear sh z)
  have hgen := Cascade.Pullback.pullback_generic d sh.apply (fun z => fderiv ℝ sh.apply z)
    hderiv hbij p hp
  have hdet1 : ∀ z, |(fderiv ℝ sh.apply z).det| = (1 : ℝ) := fun z => by
    rw [Cascade.Shear.det_fderiv_shear sh hv z, abs_one]
  simpa only [hdet1] using hgen

/-- Concrete mathematical realization of a transport in one of `v3`'s proved families
(`GroupWhitening`, `AffineWhitening`, and `QuadraticShear`). -/
inductive RealizedTransport (d : ℕ) : Family → Type
  | groupWhitening (es : List (Cascade.Transforms.GroupWhitening.Edge (Fin d))) :
      RealizedTransport d .groupWhitening
  | affineWhitening (shift : Cascade.Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.det ≠ 0) :
      RealizedTransport d .affineWhitening
  | quadraticShear (sh : Cascade.QuadraticShear d) (hv : sh.Valid) :
      RealizedTransport d .quadraticShear

/-- Forward coordinate map `z ↦ θ` of a realized transport. -/
def RealizedTransport.fwd {d : ℕ} {fam : Family} :
    RealizedTransport d fam → (Fin d → ℝ) → (Fin d → ℝ)
  | .groupWhitening es => Cascade.Transforms.GroupWhitening.run es
  | .affineWhitening shift S _ => Cascade.affApply shift S
  | .quadraticShear sh _ => sh.apply

/-- Real-valued positive Jacobian determinant factor `|det DT(z)| > 0`. -/
def RealizedTransport.absDetReal {d : ℕ} {fam : Family} :
    RealizedTransport d fam → (Fin d → ℝ) → ℝ
  | .groupWhitening es => fun z => Real.exp (Cascade.Transforms.GroupWhitening.logDet es z)
  | .affineWhitening _ S _ => fun _ => |S.det|
  | .quadraticShear _ _ => fun _ => 1

/-- `ENNReal` Jacobian determinant factor `ENNReal.ofReal |det DT(z)|`. -/
def RealizedTransport.absDetJac {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (z : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (tr.absDetReal z)

theorem RealizedTransport.absDetReal_pos {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (z : Fin d → ℝ) : 0 < tr.absDetReal z := by
  cases tr with
  | groupWhitening es => exact Real.exp_pos _
  | affineWhitening _ S hS => exact abs_pos.mpr hS
  | quadraticShear _ _ => exact one_pos

theorem RealizedTransport.measurable_fwd {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) : Measurable tr.fwd := by
  cases tr with
  | groupWhitening es => exact Cascade.Transforms.GroupWhitening.measurable_run es
  | affineWhitening shift S _ =>
    exact (Cascade.Pullback.affApply_contDiff shift S (n := 0)).continuous.measurable
  | quadraticShear sh _ =>
    exact (Cascade.Shear.contDiff_shear sh (n := 0)).continuous.measurable

theorem RealizedTransport.measurable_absDetReal {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) : Measurable tr.absDetReal := by
  cases tr with
  | groupWhitening es => exact (Cascade.Transforms.GroupWhitening.measurable_logDet es).exp
  | affineWhitening _ _ _ => exact measurable_const
  | quadraticShear _ _ => exact measurable_const

/-- Pulled-back `ENNReal` density `p(T z) * |det DT(z)|` acting on any base density `p`. -/
def RealizedTransport.pullbackDensity {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (p : (Fin d → ℝ) → ℝ≥0∞) : (Fin d → ℝ) → ℝ≥0∞ :=
  fun z => p (tr.fwd z) * tr.absDetJac z

theorem RealizedTransport.measurable_pullbackDensity {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) {p : (Fin d → ℝ) → ℝ≥0∞} (hp : Measurable p) :
    Measurable (tr.pullbackDensity p) :=
  (hp.comp tr.measurable_fwd).mul (ENNReal.measurable_ofReal.comp tr.measurable_absDetReal)

/-- Jacobian-corrected pulled-back measure `volume.withDensity (tr.pullbackDensity p)`. -/
def RealizedTransport.pullbackMeasureOf {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (p : (Fin d → ℝ) → ℝ≥0∞) : Measure (Fin d → ℝ) :=
  volume.withDensity (tr.pullbackDensity p)

/-- Pushing the pulled-back measure forward through `tr.fwd` recovers `volume.withDensity p`. -/
theorem RealizedTransport.map_pullbackMeasureOf {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map tr.fwd (tr.pullbackMeasureOf p) = volume.withDensity p := by
  cases tr with
  | groupWhitening es => exact Cascade.Transforms.GroupWhitening.map_run es p hp
  | affineWhitening shift S hS => exact affineWhitening_map shift S hS p hp
  | quadraticShear sh hv => exact quadraticShear_map sh hv p hp

/-- Exact measurable left-inverse `θ ↦ z` for every proved transport family. -/
def RealizedTransport.inv {d : ℕ} {fam : Family} :
    RealizedTransport d fam → (Fin d → ℝ) → (Fin d → ℝ)
  | .groupWhitening es => Cascade.Transforms.GroupWhitening.runInv es
  | .affineWhitening shift S _ => fun u => Matrix.mulVec S⁻¹ (u - shift)
  | .quadraticShear sh _ => sh.inverse

theorem RealizedTransport.inv_fwd {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (z : Fin d → ℝ) : tr.inv (tr.fwd z) = z := by
  cases tr with
  | groupWhitening es =>
    exact Cascade.Transforms.GroupWhitening.runInv_run es z
  | affineWhitening shift S hS =>
    change Matrix.mulVec S⁻¹ (shift + Matrix.mulVec S z - shift) = z
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), Matrix.one_mulVec]
  | quadraticShear sh hv =>
    exact Cascade.Shear.inverse_apply sh hv z

private lemma edge_measurable_inv {d : ℕ}
    (e : Cascade.Transforms.GroupWhitening.Edge (Fin d)) : Measurable e.inv := by
  have h1 := e.measurable_ls
  have h2 := e.measurable_mid
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = e.child
  · subst hi
    simp only [Cascade.Transforms.GroupWhitening.Edge.inv, Function.update_self]
    fun_prop
  · simp only [Cascade.Transforms.GroupWhitening.Edge.inv, Function.update_of_ne hi]
    fun_prop

private lemma groupWhitening_measurable_runInv {d : ℕ}
    (es : List (Cascade.Transforms.GroupWhitening.Edge (Fin d))) :
    Measurable (Cascade.Transforms.GroupWhitening.runInv es) := by
  induction es with
  | nil => exact measurable_id
  | cons e es ih => exact (edge_measurable_inv e).comp ih

theorem RealizedTransport.measurable_inv {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) : Measurable tr.inv := by
  cases tr with
  | groupWhitening es => exact groupWhitening_measurable_runInv es
  | affineWhitening shift S _ =>
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable fun u : Fin d → ℝ => Matrix.mulVec S⁻¹ (u - shift) i
    unfold Matrix.mulVec dotProduct
    fun_prop
  | quadraticShear sh _ =>
    exact (Cascade.Shear.contDiff_shearInverse sh (n := 0)).continuous.measurable

theorem RealizedTransport.pullbackMeasureOf_congr {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) {p₁ p₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (heq : volume.withDensity p₁ = volume.withDensity p₂) :
    tr.pullbackMeasureOf p₁ = tr.pullbackMeasureOf p₂ := by
  have hmap : Measure.map tr.fwd (tr.pullbackMeasureOf p₁) =
      Measure.map tr.fwd (tr.pullbackMeasureOf p₂) := by
    rw [tr.map_pullbackMeasureOf p₁ hp₁, tr.map_pullbackMeasureOf p₂ hp₂, heq]
  have hinv := congrArg (Measure.map tr.inv) hmap
  rw [Measure.map_map tr.measurable_inv tr.measurable_fwd,
    Measure.map_map tr.measurable_inv tr.measurable_fwd] at hinv
  have hcomp : tr.inv ∘ tr.fwd = id := funext tr.inv_fwd
  simpa [hcomp] using hinv

theorem RealizedTransport.pullbackMeasureOf_totalMass {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    (tr.pullbackMeasureOf p) Set.univ = (volume.withDensity p) Set.univ := by
  have hm := congrArg (fun μ : Measure (Fin d → ℝ) => μ Set.univ)
    (tr.map_pullbackMeasureOf p hp)
  simpa only [Measure.map_apply tr.measurable_fwd MeasurableSet.univ, Set.preimage_univ] using hm

theorem nested_pullback_totalMass {d : ℕ} {fam₁ fam₂ : Family}
    (tr₁ : RealizedTransport d fam₁) (tr₂ : RealizedTransport d fam₂)
    (p : (Fin d → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    (tr₂.pullbackMeasureOf (tr₁.pullbackDensity p)) Set.univ = (volume.withDensity p) Set.univ := by
  rw [tr₂.pullbackMeasureOf_totalMass _ (tr₁.measurable_pullbackDensity hp)]
  exact tr₁.pullbackMeasureOf_totalMass p hp

theorem realizedTransport_integral_eq {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam)
    {p : (Fin d → ℝ) → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ θ, 0 ≤ p θ)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p (tr.fwd z) * tr.absDetReal z
    Integrable p_z volume ∧ (∫ z, p_z z ∂volume) = ∫ θ, p θ ∂volume := by
  intro p_z
  have hmeas_pz : Measurable p_z :=
    (hp_meas.comp tr.measurable_fwd).mul tr.measurable_absDetReal
  have hnonneg_pz : ∀ z, 0 ≤ p_z z := fun z =>
    mul_nonneg (hp_nonneg _) (tr.absDetReal_pos z).le
  have hlint :
      (∫⁻ z, ENNReal.ofReal (p_z z) ∂volume) = ∫⁻ θ, ENNReal.ofReal (p θ) ∂volume := by
    have htm := tr.pullbackMeasureOf_totalMass (fun θ => ENNReal.ofReal (p θ))
      (ENNReal.measurable_ofReal.comp hp_meas)
    simp only [RealizedTransport.pullbackMeasureOf, RealizedTransport.pullbackDensity,
      RealizedTransport.absDetJac, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at htm
    rw [← htm]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (hp_nonneg _)
  have hfin_orig : (∫⁻ θ, ENNReal.ofReal (p θ) ∂volume) < ∞ := by
    have hlt := hp_int.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hp_nonneg _)] using hlt
  have hint_pz : Integrable p_z volume := by
    refine ⟨hmeas_pz.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ z, ‖p_z z‖ₑ ∂volume) = ∫⁻ z, ENNReal.ofReal (p_z z) ∂volume :=
      lintegral_congr fun z => Real.eNorm_eq_ofReal (hnonneg_pz z)
    rw [heq, hlint]
    exact hfin_orig
  refine ⟨hint_pz, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_pz) hint_pz.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int.aestronglyMeasurable,
    hlint]

/-- Evaluating Meng–Wong's bridge identity directly in frozen `z`-coordinates against
`p_z(z) = p(T z) * |det DT(z)|` yields the exact same normalizing constant `Z` and `log Z`. -/
theorem bridge_in_frozen_transport_coords {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam)
    {p q_z : (Fin d → ℝ) → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ θ, 0 ≤ p θ)
    (hp_int : Integrable p volume)
    (hZ : 0 < ∫ θ, p θ ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, Cascade.Transforms.BasinEvidence.basinTerm
        (fun w => p (tr.fwd w) * tr.absDetReal w) q_z c z *
        ((p (tr.fwd z) * tr.absDetReal z) / (∫ θ, p θ ∂volume)) ∂volume) :
    let p_z := fun z => p (tr.fwd z) * tr.absDetReal z
    let Z := ∫ θ, p θ ∂volume
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, Cascade.Transforms.BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, Cascade.Transforms.BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) := by
  intro p_z Z
  have hmass := (realizedTransport_integral_eq tr hp_meas hp_nonneg hp_int).2
  have hpz_nonneg : ∀ z, 0 ≤ p_z z := fun z => mul_nonneg (hp_nonneg _) (tr.absDetReal_pos z).le
  refine ⟨hmass, ?_⟩
  exact Cascade.Transforms.BasinEvidence.log_mass_eq_bridge volume hpz_nonneg hq_z hc hZ hB

/-! ## Section 2: Certified Elimination (`RealizedElimination`) & `PassCerts` Integration -/

/-- Measurable equivalence splitting `Fin fullDim → ℝ` into kept coordinates
`0 .. keptDim - 1` and eliminated coordinates `keptDim .. fullDim - 1`. -/
def splitEquiv (fullDim keptDim : ℕ) (hk : keptDim ≤ fullDim) :
    (Fin fullDim → ℝ) ≃ᵐ (Fin keptDim → ℝ) × (Fin (fullDim - keptDim) → ℝ) where
  toFun x :=
    (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
     fun j => x ⟨keptDim + j.val, by omega⟩)
  invFun p k :=
    if h : k.val < keptDim then p.1 ⟨k.val, h⟩
    else p.2 ⟨k.val - keptDim, by omega⟩
  left_inv x := by
    funext k
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · dsimp only
      split_ifs with h
      · rfl
      · exact (h i.isLt).elim
    · dsimp only
      split_ifs with h
      · omega
      · congr 1; ext; dsimp only; omega
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun k => ?_
    change Measurable fun p : (Fin keptDim → ℝ) × (Fin (fullDim - keptDim) → ℝ) =>
      if h : k.val < keptDim then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - keptDim, by omega⟩
    split_ifs with h
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

/-- Concrete realization of an `Eliminate` pass linking `checkPlan`'s syntactic
`var_supports` and `support_deps` directly to `NumenomicsPPL.SupportSpec` and
`NumenomicsPPL.SoundRewrite.restrictSupport_of_fst`. -/
structure RealizedElimination (fullDim keptDim : ℕ) (hk : keptDim < fullDim)
    (pass : ElimPass) (varSupports : Array VarSupport) (supportDeps : Array (Array Nat))
    (μ_parent : Measure (Fin fullDim → ℝ)) where
  rawMeasure : Measure ((Fin keptDim → ℝ) × (Fin (fullDim - keptDim) → ℝ))
  spec : NumenomicsPPL.SupportSpec (Fin fullDim)
    (Fin keptDim → ℝ) (Fin (fullDim - keptDim) → ℝ)
  bounds_sound :
    ∀ (v : Fin fullDim) (hv : v.val < supportDeps.size) (hvs : v.val < varSupports.size),
      (keptDim ≤ v.val → varSupports[v.val]'hvs = if pass.isDiscrete then .discrete else .real) →
      (supportDeps[v.val]'hv).toList.all (fun r => r < keptDim) = true →
      spec.boundsRefSnd v = false
  parent_eq : μ_parent.map (splitEquiv fullDim keptDim hk.le) =
    rawMeasure.restrict spec.jointSupport
  baseSupport_meas : MeasurableSet spec.baseSupport
  unrestrictedTarget : Measure (Fin keptDim → ℝ)
  unrestrictedKernel :
    Kernel (Fin keptDim → ℝ) ((Fin keptDim → ℝ) × (Fin (fullDim - keptDim) → ℝ))
  unrestricted : NumenomicsPPL.SoundRewrite rawMeasure unrestrictedTarget unrestrictedKernel
  fiberwise : NumenomicsPPL.IsFiberwiseKernel unrestrictedKernel
  reducedDensity : (Fin keptDim → ℝ) → ℝ≥0∞
  reducedDensity_meas : Measurable reducedDensity
  reduced_eq : unrestrictedTarget.restrict spec.baseSupport = volume.withDensity reducedDensity

theorem RealizedElimination.passAdmission_of_check {fullDim keptDim : ℕ} {hk : keptDim < fullDim}
    {pass : ElimPass} {varSupports : Array VarSupport} {supportDeps : Array (Array Nat)}
    {μ_parent : Measure (Fin fullDim → ℝ)}
    (elim : RealizedElimination fullDim keptDim hk pass varSupports supportDeps μ_parent)
    (hvsSize : varSupports.size = fullDim)
    (hsup : elimVarsSupportValid pass keptDim varSupports = true)
    (hsize : supportDeps.size = fullDim)
    (hfree : supportDepsFreeOfElim keptDim supportDeps = true) :
    elim.spec.passAdmissionFree := by
  intro v
  have hv : v.val < supportDeps.size := hsize.symm ▸ v.isLt
  have hvs : v.val < varSupports.size := hvsSize.symm ▸ v.isLt
  have hmem : supportDeps[v.val]'hv ∈ supportDeps.toList := by
    rw [← Array.getElem_toList (h := hv)]
    exact List.getElem_mem _
  have hall : (supportDeps[v.val]'hv).toList.all (fun r => r < keptDim) = true :=
    List.all_eq_true.mp hfree _ hmem
  have hsup_elim : keptDim ≤ v.val →
      varSupports[v.val]'hvs = if pass.isDiscrete then .discrete else .real := by
    intro hge
    have hidx : v.val - keptDim < (varSupports.toList.drop keptDim).length := by
      simp only [List.length_drop, Array.length_toList]
      omega
    have hdropMem : (varSupports.toList.drop keptDim)[v.val - keptDim]'hidx ∈
        varSupports.toList.drop keptDim := List.getElem_mem hidx
    have hget : (varSupports.toList.drop keptDim)[v.val - keptDim]'hidx = varSupports[v.val]'hvs := by
      rw [List.getElem_drop, ← Array.getElem_toList (h := hvs)]
      congr 1; omega
    unfold elimVarsSupportValid at hsup
    split_ifs at hsup with hdisc
    · have hbeq := List.all_eq_true.mp hsup _ hdropMem
      rw [hget] at hbeq
      simpa [hdisc] using beq_iff_eq.mp hbeq
    · have hbeq := List.all_eq_true.mp hsup _ hdropMem
      rw [hget] at hbeq
      simpa [hdisc] using beq_iff_eq.mp hbeq
  exact elim.bounds_sound v hv hvs hsup_elim hall

theorem RealizedElimination.totalMass_eq {fullDim keptDim : ℕ} {hk : keptDim < fullDim}
    {pass : ElimPass} {varSupports : Array VarSupport} {supportDeps : Array (Array Nat)}
    {μ_parent : Measure (Fin fullDim → ℝ)}
    (elim : RealizedElimination fullDim keptDim hk pass varSupports supportDeps μ_parent)
    (hvsSize : varSupports.size = fullDim)
    (hsup : elimVarsSupportValid pass keptDim varSupports = true)
    (hsize : supportDeps.size = fullDim)
    (hfree : supportDepsFreeOfElim keptDim supportDeps = true) :
    (volume.withDensity elim.reducedDensity) Set.univ = μ_parent Set.univ := by
  have hadmit : elim.spec.passAdmissionFree :=
    elim.passAdmission_of_check hvsSize hsup hsize hfree
  have : Nonempty (Fin (fullDim - keptDim) → ℝ) := ⟨fun _ => 0⟩
  have hcyl := NumenomicsPPL.jointSupport_eq_base_prod_univ elim.spec hadmit
  let r := elim.unrestricted.restrictSupport_of_fst
    elim.fiberwise elim.spec.baseSupport elim.baseSupport_meas
  calc (volume.withDensity elim.reducedDensity) Set.univ
      = (elim.unrestrictedTarget.restrict elim.spec.baseSupport) Set.univ := by rw [elim.reduced_eq]
    _ = (elim.rawMeasure.restrict (elim.spec.baseSupport ×ˢ Set.univ)) Set.univ := r.preserves_univ
    _ = (elim.rawMeasure.restrict elim.spec.jointSupport) Set.univ := by rw [← hcyl]
    _ = (μ_parent.map (splitEquiv fullDim keptDim hk.le)) Set.univ := by rw [elim.parent_eq]
    _ = μ_parent Set.univ := by
        rw [Measure.map_apply (splitEquiv fullDim keptDim hk.le).measurable MeasurableSet.univ,
          Set.preimage_univ]

/-- Discrete HMM forward-algorithm total-mass invariance (`NumenomicsPPL.hmm_marginal_sound`). -/
theorem hmm_elimination_totalMass_eq {Θ : Type*} [MeasurableSpace Θ] {n S : ℕ} [NeZero S]
    (μΘ : Measure Θ)
    (initW : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => initW θ s))
    (hA : ∀ s₁ s₂, Measurable (fun θ => A θ s₁ s₂))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s, NumenomicsPPL.hmmForwardVec (initW θ) (A θ) n (e θ) s ≠ ⊤) :
    (μΘ.withDensity fun θ => ∑ s, NumenomicsPPL.hmmForwardVec (initW θ) (A θ) n (e θ) s) Set.univ =
    ((μΘ.prod Measure.count).withDensity fun p =>
      NumenomicsPPL.hmmJointWeight (initW p.1) (A p.1) (e p.1) p.2) Set.univ :=
  (NumenomicsPPL.hmm_marginal_sound μΘ n S initW A e hπ hA he hfin).preserves_univ

/-! ## Section 3: Conditional Semantics (`PlanEnv`, `Realizes`) & `checkPlan_sound` -/

abbrev SpaceMeasure := Σ d : ℕ, Measure (Fin d → ℝ)

def SpaceMeasure.totalMass (sm : SpaceMeasure) : ℝ≥0∞ :=
  sm.2 Set.univ

abbrev PackedTransport := Σ d : ℕ, Σ fam : Family, RealizedTransport d fam

def SpaceMeasure.pushWith {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (sm : SpaceMeasure) : SpaceMeasure :=
  if h : sm.1 = d then
    ⟨d, Measure.map tr.fwd (h ▸ sm.2)⟩
  else
    sm

theorem SpaceMeasure.pushWith_eq {d : ℕ} {fam : Family}
    (tr : RealizedTransport d fam) (μ : Measure (Fin d → ℝ)) :
    SpaceMeasure.pushWith tr ⟨d, μ⟩ = ⟨d, Measure.map tr.fwd μ⟩ := by
  simp [SpaceMeasure.pushWith]

/-- Production basin-evidence multi-tilt upper-test experiment realized at a `BasinEvidence`
node (for production-certified modes `One` and `IndepChains` under `PilotFrozen`). -/
structure BasinExperiment where
  Ω_pilot : Type
  instMeasPilot : MeasurableSpace Ω_pilot
  Ω_prod : Type
  instMeasProd : MeasurableSpace Ω_prod
  κ : Type
  instFin : Fintype κ
  instNonempty : Nonempty κ
  J : Type
  instFinJ : Fintype J
  instNonemptyJ : Nonempty J
  μ_pilot : @Measure Ω_pilot instMeasPilot
  instProbPilot : @IsProbabilityMeasure Ω_pilot instMeasPilot μ_pilot
  μ_prod : @Measure Ω_prod instMeasProd
  instProbProd : @IsProbabilityMeasure Ω_prod instMeasProd μ_prod
  Q : @Cascade.Transforms.BasinEvidence.Ratios (Ω_pilot × Ω_prod)
    (@Prod.instMeasurableSpace _ _ instMeasPilot instMeasProd)
  P : κ → @Cascade.Transforms.BasinEvidence.Ratios (Ω_pilot × Ω_prod)
    (@Prod.instMeasurableSpace _ _ instMeasPilot instMeasProd)
  Z : ℝ
  hZ : 0 < Z
  W : ℝ
  hW : 0 < W
  hW_le_Z : W ≤ Z
  a : J → ℝ
  ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1
  η : ℝ
  hη : 0 ≤ η
  evalUpper : ℝ → Ω_pilot × Ω_prod → ℝ

attribute [instance] BasinExperiment.instMeasPilot BasinExperiment.instMeasProd
  BasinExperiment.instFin BasinExperiment.instNonempty
  BasinExperiment.instFinJ BasinExperiment.instNonemptyJ
  BasinExperiment.instProbPilot BasinExperiment.instProbProd

def BasinExperiment.sliceQ (ex : BasinExperiment) (p : ex.Ω_pilot) :
    Cascade.Transforms.BasinEvidence.Ratios ex.Ω_prod where
  n := ex.Q.n
  pos := ex.Q.pos
  r i y := ex.Q.r i (p, y)
  nonneg i y := ex.Q.nonneg i (p, y)
  meas i := (ex.Q.meas i).comp (measurable_const.prodMk measurable_id)

def BasinExperiment.sliceP (ex : BasinExperiment) (p : ex.Ω_pilot) (k : ex.κ) :
    Cascade.Transforms.BasinEvidence.Ratios ex.Ω_prod where
  n := (ex.P k).n
  pos := (ex.P k).pos
  r i y := (ex.P k).r i (p, y)
  nonneg i y := (ex.P k).nonneg i (p, y)
  meas i := ((ex.P k).meas i).comp (measurable_const.prodMk measurable_id)

/-- Concrete mathematical interpretation environment for `inference-plan/v3` nodes.
Note on `Cascade.targetMeasure` (`Cascade/Specs/PilotSpec.lean`): `targetMeasure ℓ` is the
**unnormalized** density measure `volume.withDensity (fun θ => ENNReal.ofReal (Real.exp (ℓ θ)))`.
Consequently `env.meas` and `env.drawsLaw` track unnormalized target measures whose normalized
probability law (when `0 < totalMass < ∞`) is `(totalMass)⁻¹ • μ`. -/
structure PlanEnv where
  targetLogDensity : (i : Nat) → Σ d : ℕ, (Fin d → ℝ) → ℝ
  meas : Nat → SpaceMeasure
  drawsLaw : Nat → SpaceMeasure
  transport : Nat → Option PackedTransport
  bridgeEstimand : Nat → ℝ≥0∞
  basinExp : Nat → BasinExperiment

/-- Conditional node realization (`RealizesNode`) for all 8 ops in `inference-plan/v3`.
Explicit realization premises assumed about the runtime (reported under `assumed` in
`plan_validator` receipts):
* `sample`: `env.drawsLaw i = env.meas measureIdx` (the sampler targets the normalized law
  corresponding to the unnormalized density measure `env.meas measureIdx`, assuming finite
  positive total mass `0 < totalMass < ∞`).
* `pushForward`: applies the exact forward diffeomorphism `tr.fwd` of the matching frozen transport.
* `bridgeLogZ`: whenever `env.drawsLaw drawsIdx = env.meas measureIdx`, the bridge estimator
  targets `(env.meas measureIdx).totalMass`. -/
def RealizesNode (env : PlanEnv) (i : Nat) : PlanNode → Prop
  | .target _ dim _ =>
      ∃ (ℓ : (Fin dim → ℝ) → ℝ),
        env.targetLogDensity i = ⟨dim, ℓ⟩ ∧
        Measurable ℓ ∧
        env.meas i = ⟨dim, Cascade.targetMeasure ℓ⟩
  | .eliminate measureIdx keptDim pass varSupports supportDeps =>
      ∀ (fullDim : ℕ) (μ_parent : Measure (Fin fullDim → ℝ)),
        env.meas measureIdx = ⟨fullDim, μ_parent⟩ →
        (hk : keptDim < fullDim) →
        varSupports.size = fullDim →
        elimVarsSupportValid pass keptDim varSupports = true →
        supportDeps.size = fullDim →
        supportDepsFreeOfElim keptDim supportDeps = true →
        ∃ elim : RealizedElimination fullDim keptDim hk pass varSupports supportDeps μ_parent,
          env.meas i = ⟨keptDim, volume.withDensity elim.reducedDensity⟩
  | .fitTransport measureIdx family frozen =>
      frozen = true →
        ∃ tr : RealizedTransport (env.meas measureIdx).1 family,
          env.transport i = some ⟨(env.meas measureIdx).1, family, tr⟩
  | .pullback measureIdx transportIdx logDet =>
      logDet = true →
        ∀ (d : ℕ) (fam : Family) (tr : RealizedTransport d fam)
          (p : (Fin d → ℝ) → ℝ≥0∞),
          Measurable p →
          env.meas measureIdx = ⟨d, volume.withDensity p⟩ →
          env.transport transportIdx = some ⟨d, fam, tr⟩ →
          env.meas i = ⟨d, tr.pullbackMeasureOf p⟩
  | .sample measureIdx _ _ =>
      env.drawsLaw i = env.meas measureIdx
  | .pushForward drawsIdx transportIdx =>
      ∀ (d : ℕ) (fam : Family) (tr : RealizedTransport d fam),
        env.transport transportIdx = some ⟨d, fam, tr⟩ →
        env.drawsLaw i = SpaceMeasure.pushWith tr (env.drawsLaw drawsIdx)
  | .bridgeLogZ measureIdx drawsIdx _ =>
      env.drawsLaw drawsIdx = env.meas measureIdx →
        env.bridgeEstimand i = (env.meas measureIdx).totalMass
  | .basinEvidence measureIdx drawsIdx mode fitScheme =>
      env.drawsLaw drawsIdx = env.meas measureIdx →
        (env.basinExp i).Z = (env.meas measureIdx).totalMass.toReal ∧
        (fitScheme = .pilotFrozen →
          (mode = .one →
            (∀ p, Nonempty (Cascade.Transforms.BasinEvidence.MarginalSample
              (env.basinExp i).μ_prod ((env.basinExp i).sliceQ p) ((env.basinExp i).sliceP p)
              (env.basinExp i).W)) ∧
            (env.basinExp i).evalUpper = fun w =>
              Cascade.Transforms.BasinEvidence.upperTest
                (env.basinExp i).Q (env.basinExp i).P 1 (env.basinExp i).a w) ∧
          (mode = .indepChains →
            (∀ p, Nonempty (Cascade.Transforms.BasinEvidence.BiasedIndepChainsSample
              (env.basinExp i).μ_prod ((env.basinExp i).sliceQ p) ((env.basinExp i).sliceP p)
              (env.basinExp i).W (env.basinExp i).η)) ∧
            (env.basinExp i).evalUpper = fun w =>
              Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased
                (env.basinExp i).Q (env.basinExp i).P (env.basinExp i).a (env.basinExp i).η w))

def Realizes (env : PlanEnv) (plan : InferencePlan) : Prop :=
  ∀ (i : Nat) (hi : i < plan.nodes.size), RealizesNode env i (plan.nodes[i]'hi)

/-- Semantic invariant established for every checked node summary `info = infos[i]`. -/
def InfoSound (env : PlanEnv) (nodes : Array PlanNode) (i : Nat) : NodeInfo → Prop
  | .baseMeasure name dim nt =>
      ∃ (ℓ : (Fin dim → ℝ) → ℝ),
        nodes[i]? = some (.target name dim nt) ∧
        env.targetLogDensity i = ⟨dim, ℓ⟩ ∧
        Measurable ℓ ∧
        env.meas i = ⟨dim, Cascade.targetMeasure ℓ⟩
  | .elimMeasure parentIdx pass rootIdx rootName rootDim localDim nt =>
      parentIdx < i ∧ rootIdx < i ∧
      (∃ vs deps, nodes[i]? = some (.eliminate parentIdx localDim pass vs deps)) ∧
      nodes[rootIdx]? = some (.target rootName rootDim nt) ∧
      (∃ (p : (Fin localDim → ℝ) → ℝ≥0∞),
        Measurable p ∧ env.meas i = ⟨localDim, volume.withDensity p⟩) ∧
      (env.meas i).totalMass = (env.meas rootIdx).totalMass
  | .pullbackMeasure parentIdx transportIdx fam rootIdx rootName rootDim localDim _ nt =>
      parentIdx < i ∧ transportIdx < i ∧ rootIdx < i ∧
      nodes[i]? = some (.pullback parentIdx transportIdx true) ∧
      nodes[rootIdx]? = some (.target rootName rootDim nt) ∧
      (∀ name dim nt, nodes[parentIdx]? = some (.target name dim nt) → parentIdx = rootIdx) ∧
      ∃ (p_parent : (Fin localDim → ℝ) → ℝ≥0∞) (tr : RealizedTransport localDim fam),
        Measurable p_parent ∧
        env.meas parentIdx = ⟨localDim, volume.withDensity p_parent⟩ ∧
        env.transport transportIdx = some ⟨localDim, fam, tr⟩ ∧
        env.meas i = ⟨localDim, tr.pullbackMeasureOf p_parent⟩ ∧
        SpaceMeasure.pushWith tr (env.meas i) = env.meas parentIdx ∧
        (env.meas i).totalMass = (env.meas rootIdx).totalMass
  | .transport measureIdx fam frozen dim =>
      measureIdx < i ∧
      (env.meas measureIdx).1 = dim ∧
      (frozen = true →
        ∃ tr : RealizedTransport dim fam, env.transport i = some ⟨dim, fam, tr⟩)
  | .draws lawIdx rootIdx rootName rootDim _ nChains _ _ isBase rootNorm =>
      lawIdx < i ∧ rootIdx < i ∧ 0 < nChains ∧
      nodes[rootIdx]? = some (.target rootName rootDim rootNorm) ∧
      env.drawsLaw i = env.meas lawIdx ∧
      (env.drawsLaw i).totalMass = (env.meas rootIdx).totalMass ∧
      (isBase = true → lawIdx = rootIdx)
  | .bridgeLogZ measureIdx drawsIdx rootIdx rootName rootDim nChains rootNorm reqNorm =>
      measureIdx < i ∧ drawsIdx < i ∧ rootIdx < i ∧ 0 < nChains ∧
      nodes[rootIdx]? = some (.target rootName rootDim rootNorm) ∧
      (reqNorm = .exactNorm → rootNorm = .exactNorm) ∧
      env.drawsLaw drawsIdx = env.meas measureIdx ∧
      (env.meas measureIdx).totalMass = (env.meas rootIdx).totalMass ∧
      env.bridgeEstimand i = (env.meas rootIdx).totalMass
  | .basinEvidence measureIdx drawsIdx rootIdx rootName rootDim nChains mode fitScheme rootNorm =>
      measureIdx < i ∧ drawsIdx < i ∧ rootIdx < i ∧ 0 < nChains ∧
      nodes[rootIdx]? = some (.target rootName rootDim rootNorm) ∧
      env.drawsLaw drawsIdx = env.meas measureIdx ∧
      (env.meas measureIdx).totalMass = (env.meas rootIdx).totalMass ∧
      (mode = .one ∨ mode = .indepChains) ∧
      fitScheme = .pilotFrozen ∧
      (env.basinExp i).Z = (env.meas rootIdx).totalMass.toReal ∧
      Cascade.Transforms.BasinEvidence.EValue
        ((env.basinExp i).μ_pilot.prod (env.basinExp i).μ_prod)
        ((env.basinExp i).evalUpper (env.basinExp i).W) ∧
      (∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω,
        (env.basinExp i).evalUpper w₁ ω ≤ (env.basinExp i).evalUpper w₂ ω) ∧
      (mode = .indepChains → (env.basinExp i).η = 0 →
        (env.basinExp i).evalUpper = fun w =>
          Cascade.Transforms.BasinEvidence.upperTestIndepChains
            (env.basinExp i).Q (env.basinExp i).P (env.basinExp i).a w)

private lemma array_getElem?_some_lt {α : Type*} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size := by
  by_contra hge
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

private lemma array_getElem_of_getElem?_some {α : Type*} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) (hi : i < a.size) : a[i]'hi = x := by
  rw [Array.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private lemma checkNodesPrefix_size {nodes : Array PlanNode} {k : Nat}
    {infos : Array NodeInfo} (h : checkNodesPrefix nodes k = .ok infos) :
    infos.size = k := by
  induction k generalizing infos with
  | zero =>
    simp [checkNodesPrefix] at h
    subst h
    rfl
  | succ k ih =>
    simp only [checkNodesPrefix] at h
    cases hpref : checkNodesPrefix nodes k with
    | error e => simp [hpref, bind, Except.bind] at h
    | ok prev =>
      simp only [hpref, bind, Except.bind] at h
      cases hnode : nodes[k]? with
      | none => simp [hnode] at h
      | some node =>
        simp only [hnode] at h
        cases hchk : checkNode prev k node with
        | error e => simp [hchk] at h
        | ok info =>
          simp only [hchk, Except.ok.injEq] at h
          subst h
          simp [ih hpref]

private lemma infoSound_measure {env : PlanEnv} {nodes : Array PlanNode}
    {idx : Nat} {mInfo : NodeInfo} {mmeta : MeasureMeta}
    (hm : mInfo.asMeasureAt? idx = some mmeta)
    (hs : InfoSound env nodes idx mInfo) :
    mmeta.rootIdx ≤ idx ∧
    nodes[mmeta.rootIdx]? = some (.target mmeta.rootName mmeta.rootDim mmeta.norm) ∧
    (∃ p : (Fin mmeta.localDim → ℝ) → ℝ≥0∞,
      Measurable p ∧ env.meas idx = ⟨mmeta.localDim, volume.withDensity p⟩) ∧
    (env.meas idx).totalMass = (env.meas mmeta.rootIdx).totalMass ∧
    (mmeta.isBase = true → idx = mmeta.rootIdx) ∧
    (∀ name dim nt, nodes[idx]? = some (.target name dim nt) → idx = mmeta.rootIdx) := by
  cases mInfo with
  | baseMeasure name dim nt =>
    simp only [NodeInfo.asMeasureAt?, Option.some.injEq] at hm
    subst hm
    obtain ⟨ℓ, hnode, _, hmeasℓ, hmeas⟩ := hs
    refine ⟨Nat.le_refl _, hnode, ?_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
    exact ⟨fun θ => ENNReal.ofReal (Real.exp (ℓ θ)),
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hmeasℓ), hmeas⟩
  | elimMeasure parentIdx pass rootIdx rootName rootDim localDim nt =>
    simp only [NodeInfo.asMeasureAt?, Option.some.injEq] at hm
    subst hm
    obtain ⟨_, hroot, ⟨vs, deps, hnodeE⟩, hnode, hp, hmass⟩ := hs
    refine ⟨Nat.le_of_lt hroot, hnode, hp, hmass, (fun h => by cases h), fun n d nt' ht => ?_⟩
    rw [hnodeE] at ht
    cases ht
  | pullbackMeasure parentIdx trIdx fam rootIdx rootName rootDim localDim elim nt =>
    simp only [NodeInfo.asMeasureAt?, Option.some.injEq] at hm
    subst hm
    obtain ⟨_, _, hroot, hnodeP, hnode, _, p_parent, tr, hp_meas, _, _, hmeasEq, _, hmass⟩ := hs
    refine ⟨Nat.le_of_lt hroot, hnode,
      ⟨tr.pullbackDensity p_parent, tr.measurable_pullbackDensity hp_meas, hmeasEq⟩,
      hmass, (fun h => by cases h), fun n d nt' ht => ?_⟩
    rw [hnodeP] at ht
    cases ht
  | transport _ _ _ _ | draws _ _ _ _ _ _ _ _ _ _
  | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
    simp [NodeInfo.asMeasureAt?] at hm

private lemma upperTest_slice (ex : BasinExperiment) (p : ex.Ω_pilot) :
    (fun y => Cascade.Transforms.BasinEvidence.upperTest ex.Q ex.P 1 ex.a ex.W (p, y)) =
      Cascade.Transforms.BasinEvidence.upperTest (ex.sliceQ p) (ex.sliceP p) 1 ex.a ex.W := by
  funext y
  unfold Cascade.Transforms.BasinEvidence.upperTest
    Cascade.Transforms.BasinEvidence.upperBet
    Cascade.Transforms.BasinEvidence.chainBet
  rfl

private lemma upperTestIndepChainsBiased_slice (ex : BasinExperiment) (p : ex.Ω_pilot) :
    (fun y => Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased ex.Q ex.P ex.a ex.η ex.W (p, y)) =
      Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased
        (ex.sliceQ p) (ex.sliceP p) ex.a ex.η ex.W := by
  funext y
  unfold Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased
    Cascade.Transforms.BasinEvidence.upperBetIndepChains
    Cascade.Transforms.BasinEvidence.chainBet
  rfl

private lemma basinExp_evalue_and_mono (ex : BasinExperiment) {mode : BasinMode}
    (hmodeOk : mode = .one ∨ mode = .indepChains)
    (hOne : mode = .one →
      (∀ p, Nonempty (Cascade.Transforms.BasinEvidence.MarginalSample
        ex.μ_prod (ex.sliceQ p) (ex.sliceP p) ex.W)) ∧
      ex.evalUpper = fun w => Cascade.Transforms.BasinEvidence.upperTest ex.Q ex.P 1 ex.a w)
    (hIndep : mode = .indepChains →
      (∀ p, Nonempty (Cascade.Transforms.BasinEvidence.BiasedIndepChainsSample
        ex.μ_prod (ex.sliceQ p) (ex.sliceP p) ex.W ex.η)) ∧
      ex.evalUpper = fun w =>
        Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased ex.Q ex.P ex.a ex.η w) :
    Cascade.Transforms.BasinEvidence.EValue (ex.μ_pilot.prod ex.μ_prod) (ex.evalUpper ex.W) ∧
    (∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω, ex.evalUpper w₁ ω ≤ ex.evalUpper w₂ ω) := by
  rcases hmodeOk with rfl | rfl
  · obtain ⟨hsamp, hbet⟩ := hOne rfl
    rw [hbet]
    refine ⟨?_, fun {w₁ w₂} hw₁ hle ω =>
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ =>
          Cascade.Transforms.BasinEvidence.upperBet_mono ex.Q ex.P (ex.ha j) one_pos hw₁ hle ω)
        (Nat.cast_nonneg _)⟩
    refine Cascade.Transforms.BasinEvidence.pilotFrozen_from_prod_evalue
      (μ_pilot := ex.μ_pilot) (μ_prod := ex.μ_prod) ?_ ?_ ?_
    · intro ω
      refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg _)
      have haj := ex.ha j
      have ha0 : 0 < ex.a j := haj.1
      have hW := ex.hW
      have hm := ex.Q.pos
      have hc : 0 < ex.a j * ex.W * ex.Q.n / 1 := by positivity
      exact mul_nonneg
        (Finset.prod_nonneg fun i _ => ha0.le.trans
          (Cascade.Transforms.BasinEvidence.qFactor_bounds haj hc (ex.Q.nonneg i ω)).1)
        (le_ciInf fun _ => (Real.exp_pos _).le)
    · exact (Finset.measurable_fun_sum Finset.univ
        (f := fun j => Cascade.Transforms.BasinEvidence.upperBet ex.Q ex.P 1 (ex.a j) ex.W)
        fun j _ => Cascade.Transforms.BasinEvidence.upperBet_measurable _ _ _ _ _).div_const _
    · intro p
      obtain ⟨sp⟩ := hsamp p
      rw [upperTest_slice]
      exact Cascade.Transforms.BasinEvidence.EValue.average fun j =>
        Cascade.Transforms.BasinEvidence.upperBet_one_valid sp ex.hW (ex.ha j)
  · obtain ⟨hsamp, hbet⟩ := hIndep rfl
    rw [hbet]
    refine ⟨?_, fun {w₁ w₂} hw₁ hle ω =>
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ =>
          div_le_div_of_nonneg_right
            (Cascade.Transforms.BasinEvidence.upperBetIndepChains_mono ex.Q ex.P (ex.ha j) hw₁ hle ω)
            (Real.exp_pos _).le)
        (Nat.cast_nonneg _)⟩
    refine Cascade.Transforms.BasinEvidence.pilotFrozen_from_prod_evalue
      (μ_pilot := ex.μ_pilot) (μ_prod := ex.μ_prod) ?_ ?_ ?_
    · intro ω
      exact div_nonneg (Finset.sum_nonneg fun j _ =>
        div_nonneg
          (Cascade.Transforms.BasinEvidence.upperBetIndepChains_nonneg _ _ (ex.ha j) ex.hW ω)
          (Real.exp_pos _).le)
        (Nat.cast_nonneg _)
    · exact (Finset.measurable_fun_sum Finset.univ
        (f := fun j ω => Cascade.Transforms.BasinEvidence.upperBetIndepChains ex.Q ex.P (ex.a j) ex.W ω /
          Real.exp ((1 / ex.a j - 1) * Fintype.card ex.κ * ex.η))
        fun j _ => (Cascade.Transforms.BasinEvidence.upperBetIndepChains_measurable _ _ _ _).div_const _)
        |>.div_const _
    · intro p
      obtain ⟨sp⟩ := hsamp p
      rw [upperTestIndepChainsBiased_slice]
      exact Cascade.Transforms.BasinEvidence.EValue.average fun j =>
        Cascade.Transforms.BasinEvidence.indepChains_upperBet_biased_evalue sp ex.hW (ex.ha j)

private lemma checkNode_sound {env : PlanEnv} {nodes : Array PlanNode}
    {infos : Array NodeInfo} {k : Nat} {node : PlanNode} {info : NodeInfo}
    (hsize : infos.size = k)
    (hprev : ∀ j (hj : j < k), InfoSound env nodes j (infos[j]'(hsize ▸ hj)))
    (hnode_eq : nodes[k]? = some node)
    (hreal : RealizesNode env k node)
    (hchk : checkNode infos k node = .ok info) :
    InfoSound env nodes k info := by
  cases node with
  | target name dim nt =>
    simp only [checkNode] at hchk
    split_ifs at hchk
    cases hchk
    obtain ⟨ℓ, hld, hmeas, hmeasEq⟩ := hreal
    exact ⟨ℓ, hnode_eq, hld, hmeas, hmeasEq⟩
  | eliminate measureIdx keptDim pass varSupports supportDeps =>
    simp only [checkNode] at hchk
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta] at hchk
        split_ifs at hchk with hdim hvslen hunb hlen hrange hfree
        cases hchk
        have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
        have hmSound := hprev measureIdx hltM
        rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
        obtain ⟨hrootLe, hnodeR, ⟨p_parent, _, hmeasParent⟩, hmassParent, _, _⟩ :=
          infoSound_measure hmeta hmSound
        have hkLt : keptDim < mmeta.localDim := by
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
            not_or, not_lt] at hdim
          omega
        have hvsSzEq : varSupports.size = mmeta.localDim := by simpa [bne_iff_ne] using hvslen
        have hunbEq : elimVarsSupportValid pass keptDim varSupports = true := by simpa using hunb
        have hszEq : supportDeps.size = mmeta.localDim := by simpa [bne_iff_ne] using hlen
        have hfreeEq : supportDepsFreeOfElim keptDim supportDeps = true := by simpa using hfree
        obtain ⟨elim, hmeasElim⟩ := hreal mmeta.localDim (volume.withDensity p_parent)
          hmeasParent hkLt hvsSzEq hunbEq hszEq hfreeEq
        have hmassElim : (env.meas k).totalMass = (env.meas mmeta.rootIdx).totalMass := by
          rw [hmeasElim, ← hmassParent, hmeasParent]
          exact elim.totalMass_eq hvsSzEq hunbEq hszEq hfreeEq
        exact ⟨hltM, Nat.lt_of_le_of_lt hrootLe hltM, ⟨varSupports, supportDeps, hnode_eq⟩, hnodeR,
          ⟨elim.reducedDensity, elim.reducedDensity_meas, hmeasElim⟩, hmassElim⟩
  | fitTransport measureIdx family frozen =>
    simp only [checkNode] at hchk
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta, Except.ok.injEq] at hchk
        subst hchk
        have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
        have hmSound := hprev measureIdx hltM
        rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
        obtain ⟨_, _, ⟨_, _, hmeasEq⟩, _, _, _⟩ := infoSound_measure hmeta hmSound
        have hdimEq : (env.meas measureIdx).1 = mmeta.localDim := by rw [hmeasEq]
        refine ⟨hltM, hdimEq, fun hf => ?_⟩
        obtain ⟨tr, htr⟩ := hreal hf
        refine ⟨hdimEq ▸ tr, ?_⟩
        generalize hd : mmeta.localDim = d at hdimEq ⊢
        cases hdimEq
        exact htr
  | pullback measureIdx transportIdx logDet =>
    simp only [checkNode] at hchk
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta] at hchk
        cases hgetTr : infos[transportIdx]? with
        | none => simp [hgetTr] at hchk
        | some trInfo =>
          simp only [hgetTr] at hchk
          cases trInfo with
          | transport trMeasure fam frozen trDim =>
            simp only at hchk
            split_ifs at hchk with h1 h2 h3
            cases hchk
            have htrMeas : trMeasure = measureIdx := by simpa [bne_iff_ne] using h1
            have hfrozen : frozen = true := by simpa using h2
            have hlogDet : logDet = true := by simpa using h3
            have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
            have hltTr : transportIdx < k := hsize ▸ array_getElem?_some_lt hgetTr
            have hmSound := hprev measureIdx hltM
            rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
            obtain ⟨hrootLe, hnodeR, ⟨p_parent, hp_meas, hmeasParent⟩, hmassParent, _, hbaseTarget⟩ :=
              infoSound_measure hmeta hmSound
            have htrSound := hprev transportIdx hltTr
            rw [array_getElem_of_getElem?_some hgetTr (hsize ▸ hltTr)] at htrSound
            obtain ⟨_, htrDimEq, htrReal⟩ := htrSound
            subst htrMeas
            have hdimEq : trDim = mmeta.localDim := by rw [← htrDimEq, hmeasParent]
            rcases hdimEq with rfl
            obtain ⟨tr, htrEq⟩ := htrReal hfrozen
            have hpbMeas : env.meas k = ⟨mmeta.localDim, tr.pullbackMeasureOf p_parent⟩ :=
              hreal hlogDet mmeta.localDim fam tr p_parent hp_meas hmeasParent htrEq
            refine ⟨hltM, hltTr, Nat.lt_of_le_of_lt hrootLe hltM,
              hlogDet ▸ hnode_eq, hnodeR, hbaseTarget,
              p_parent, tr, hp_meas, hmeasParent, htrEq, hpbMeas, ?_, ?_⟩
            · rw [hpbMeas, SpaceMeasure.pushWith_eq, tr.map_pullbackMeasureOf p_parent hp_meas,
                hmeasParent]
            · rw [hpbMeas, ← hmassParent, hmeasParent]
              exact tr.pullbackMeasureOf_totalMass p_parent hp_meas
          | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
          | draws _ _ _ _ _ _ _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
            simp at hchk
  | sample measureIdx nChains kernel =>
    simp only [checkNode] at hchk
    split_ifs at hchk with hzero
    have hpos : 0 < nChains := by simp only [beq_iff_eq] at hzero; omega
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta, Except.ok.injEq] at hchk
        subst hchk
        have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
        have hmSound := hprev measureIdx hltM
        rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
        obtain ⟨hrootLe, hnodeR, _, hmassParent, hbase, _⟩ := infoSound_measure hmeta hmSound
        exact ⟨hltM, Nat.lt_of_le_of_lt hrootLe hltM, hpos, hnodeR,
          hreal, by rw [hreal, hmassParent], hbase⟩
  | pushForward drawsIdx transportIdx =>
    simp only [checkNode] at hchk
    cases hgetD : infos[drawsIdx]? with
    | none => simp [hgetD] at hchk
    | some dInfo =>
      simp only [hgetD] at hchk
      have hltD : drawsIdx < k := hsize ▸ array_getElem?_some_lt hgetD
      have hdSound := hprev drawsIdx hltD
      rw [array_getElem_of_getElem?_some hgetD (hsize ▸ hltD)] at hdSound
      cases dInfo with
      | draws lawIdx _ _ _ _ nChains _ _ _ _ =>
        cases hgetL : infos[lawIdx]? with
        | none => simp [hgetL] at hchk
        | some lInfo =>
          simp only [hgetL] at hchk
          cases lInfo with
          | pullbackMeasure pbParent pbTransport fam pbRootIdx pbRootName pbRootDim pbLocalDim pbElim pbNorm =>
            simp only at hchk
            split_ifs at hchk with hne
            cases hchk
            have htrEqIdx : pbTransport = transportIdx := by simpa [bne_iff_ne] using hne
            subst htrEqIdx
            obtain ⟨hltLaw, _, hnPos, _, hdrawsEq, _, _⟩ := hdSound
            have hltLawK : lawIdx < k := Nat.lt_trans hltLaw hltD
            have hlSound := hprev lawIdx hltLawK
            rw [array_getElem_of_getElem?_some hgetL (hsize ▸ hltLawK)] at hlSound
            obtain ⟨hltParent, _, hltRoot, _, hnodeR, hparentBase, p_parent, tr, hp_meas,
              hmeasParent, htrEq, hpbMeas, hpushEq, hmassEq⟩ := hlSound
            have hpfLaw : env.drawsLaw k = env.meas pbParent := by
              rw [hreal pbLocalDim fam tr htrEq, hdrawsEq, hpushEq]
            have hmassParent : (env.meas pbParent).totalMass = (env.meas pbRootIdx).totalMass := by
              rw [← hmassEq, hpbMeas, hmeasParent]
              exact (tr.pullbackMeasureOf_totalMass p_parent hp_meas).symm
            have hbaseCond :
                (match infos[pbParent]? with | some (.baseMeasure _ _ _) => true | _ => false) = true →
                pbParent = pbRootIdx := by
              intro hbm
              cases hgetP : infos[pbParent]? with
              | none => simp [hgetP] at hbm
              | some pInfo =>
                rw [hgetP] at hbm
                cases pInfo with
                | baseMeasure nameP dimP normP =>
                  have hltP : pbParent < k := Nat.lt_trans hltParent hltLawK
                  have hpSound := hprev pbParent hltP
                  rw [array_getElem_of_getElem?_some hgetP (hsize ▸ hltP)] at hpSound
                  obtain ⟨_, hnodeP, _, _, _⟩ := hpSound
                  exact hparentBase nameP dimP normP hnodeP
                | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
                | transport _ _ _ _ | draws _ _ _ _ _ _ _ _ _ _
                | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
                  simp at hbm
            exact ⟨Nat.lt_trans hltParent hltLawK, Nat.lt_trans hltRoot hltLawK, hnPos,
              hnodeR, hpfLaw, by rw [hpfLaw, hmassParent], hbaseCond⟩
          | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | transport _ _ _ _ | draws _ _ _ _ _ _ _ _ _ _
          | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
            simp at hchk
      | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
      | transport _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
        simp at hchk
  | bridgeLogZ measureIdx drawsIdx reqNorm =>
    simp only [checkNode] at hchk
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta] at hchk
        cases hgetD : infos[drawsIdx]? with
        | none => simp [hgetD] at hchk
        | some dInfo =>
          simp only [hgetD] at hchk
          cases dInfo with
          | draws lawIdx _ _ _ _ nChains _ _ _ _ =>
            simp only at hchk
            split_ifs at hchk with hne hnorm
            cases hchk
            have hlawEq : measureIdx = lawIdx := Eq.symm (by simpa [bne_iff_ne] using hne)
            rcases hlawEq with rfl
            have hnormImp : reqNorm = .exactNorm → mmeta.norm = .exactNorm := by
              intro hreq
              subst hreq
              simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, not_not] at hnorm
              exact hnorm
            have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
            have hltD : drawsIdx < k := hsize ▸ array_getElem?_some_lt hgetD
            have hmSound := hprev measureIdx hltM
            rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
            obtain ⟨hrootLe, hnodeR, _, hmassEq, _, _⟩ := infoSound_measure hmeta hmSound
            have hdSound := hprev drawsIdx hltD
            rw [array_getElem_of_getElem?_some hgetD (hsize ▸ hltD)] at hdSound
            obtain ⟨_, _, hnPos, _, hdrawsEq, _, _⟩ := hdSound
            exact ⟨hltM, hltD, Nat.lt_of_le_of_lt hrootLe hltM, hnPos, hnodeR, hnormImp,
              hdrawsEq, hmassEq, (hreal hdrawsEq).trans hmassEq⟩
          | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
          | transport _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
            simp at hchk
  | basinEvidence measureIdx drawsIdx mode fitScheme =>
    simp only [checkNode] at hchk
    cases hgetM : infos[measureIdx]? with
    | none => simp [hgetM] at hchk
    | some mInfo =>
      simp only [hgetM] at hchk
      cases hmeta : mInfo.asMeasureAt? measureIdx with
      | none => simp [hmeta] at hchk
      | some mmeta =>
        simp only [hmeta] at hchk
        cases hgetD : infos[drawsIdx]? with
        | none => simp [hgetD] at hchk
        | some dInfo =>
          simp only [hgetD] at hchk
          cases dInfo with
          | draws lawIdx _ _ _ _ nChains _ _ _ _ =>
            simp only at hchk
            split_ifs at hchk with hne helim hbulk hguard hfit
            cases hchk
            have hlawEq : measureIdx = lawIdx := Eq.symm (by simpa [bne_iff_ne] using hne)
            rcases hlawEq with rfl
            have hfitEq : fitScheme = .pilotFrozen := by simpa [bne_iff_ne] using hfit
            have hmodeOk : mode = .one ∨ mode = .indepChains := by
              cases mode
              · exact Or.inl rfl
              · exact Or.inr rfl
              · simp at hguard
              · simp at hbulk
            have hltM : measureIdx < k := hsize ▸ array_getElem?_some_lt hgetM
            have hltD : drawsIdx < k := hsize ▸ array_getElem?_some_lt hgetD
            have hmSound := hprev measureIdx hltM
            rw [array_getElem_of_getElem?_some hgetM (hsize ▸ hltM)] at hmSound
            obtain ⟨hrootLe, hnodeR, _, hmassEq, _, _⟩ := infoSound_measure hmeta hmSound
            have hdSound := hprev drawsIdx hltD
            rw [array_getElem_of_getElem?_some hgetD (hsize ▸ hltD)] at hdSound
            obtain ⟨_, _, hnPos, _, hdrawsEq, _, _⟩ := hdSound
            obtain ⟨hZeq, hPilot⟩ := hreal hdrawsEq
            obtain ⟨hOne, hIndep⟩ := hPilot hfitEq
            obtain ⟨hEv, hMono⟩ := basinExp_evalue_and_mono (env.basinExp k) hmodeOk hOne hIndep
            have hIndepZero : mode = .indepChains → (env.basinExp k).η = 0 →
                (env.basinExp k).evalUpper = fun w =>
                  Cascade.Transforms.BasinEvidence.upperTestIndepChains
                    (env.basinExp k).Q (env.basinExp k).P (env.basinExp k).a w := by
              intro hmi hη0
              obtain ⟨_, hbet⟩ := hIndep hmi
              funext w ω
              rw [hbet, hη0]
              unfold Cascade.Transforms.BasinEvidence.upperTestIndepChainsBiased
                Cascade.Transforms.BasinEvidence.upperTestIndepChains
              simp
            exact ⟨hltM, hltD, Nat.lt_of_le_of_lt hrootLe hltM, hnPos, hnodeR,
              hdrawsEq, hmassEq, hmodeOk, hfitEq, by rw [hZeq, hmassEq], hEv, hMono, hIndepZero⟩
          | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
          | transport _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
            simp at hchk

private lemma checkNodesPrefix_sound {env : PlanEnv} {plan : InferencePlan}
    (hreal : Realizes env plan) {k : Nat} (hk : k ≤ plan.nodes.size)
    {infos : Array NodeInfo} (h : checkNodesPrefix plan.nodes k = .ok infos) :
    ∀ (i : Nat) (hi : i < infos.size), InfoSound env plan.nodes i (infos[i]'hi) := by
  induction k generalizing infos with
  | zero =>
    simp [checkNodesPrefix] at h
    subst h
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    simp only [checkNodesPrefix] at h
    cases hpref : checkNodesPrefix plan.nodes k with
    | error e => simp [hpref, bind, Except.bind] at h
    | ok prev =>
      simp only [hpref, bind, Except.bind] at h
      have hltSize : k < plan.nodes.size := Nat.lt_of_succ_le hk
      have hnodeSome : plan.nodes[k]? = some (plan.nodes[k]'hltSize) :=
        Array.getElem?_eq_getElem hltSize
      rw [hnodeSome] at h
      simp only at h
      cases hchk : checkNode prev k (plan.nodes[k]'hltSize) with
      | error e => simp [hchk] at h
      | ok info =>
        simp only [hchk, Except.ok.injEq] at h
        subst h
        have hprevSize : prev.size = k := checkNodesPrefix_size hpref
        have hprevSound := ih (Nat.le_of_succ_le hk) hpref
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hilt : i < prev.size
        · rw [Array.getElem_push_lt hilt]
          exact hprevSound i hilt
        · have heq : i = prev.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          have hprev' : ∀ j (hj : j < k), InfoSound env plan.nodes j (prev[j]'(hprevSize ▸ hj)) :=
            fun j hj => hprevSound j (hprevSize ▸ hj)
          have hck' : InfoSound env plan.nodes k info :=
            checkNode_sound hprevSize hprev' hnodeSome (hreal k hltSize) hchk
          simpa [hprevSize] using hck'

/-- **Main Compositional Soundness Theorem (`checkPlan_sound`):**
If `checkPlan plan = .ok infos` and `Realizes env plan`, then every node summary
`infos[i]` holds semantically in `env` across all 8 ops (`Target`, `Eliminate`,
`FitTransport`, nested `Pullback`, `Sample`, multi-layer `PushForward`, `BridgeLogZ`,
and `BasinEvidence`), including `ExactNorm` vs `UpToConstant` normalization provenance. -/
theorem checkPlan_sound {env : PlanEnv} {plan : InferencePlan} {infos : Array NodeInfo}
    (hcheck : checkPlan plan = .ok infos) (hreal : Realizes env plan) :
    infos.size = plan.nodes.size ∧
    (∀ (i : Nat) (hi : i < infos.size), InfoSound env plan.nodes i (infos[i]'hi)) := by
  unfold checkPlan at hcheck
  by_cases hs : (plan.schema != expectedSchema) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcheck
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcheck
    cases hpref : checkNodesPrefix plan.nodes plan.nodes.size with
    | error e => simp [hpref] at hcheck
    | ok pref =>
      simp only [hpref] at hcheck
      cases hout : checkOutputs plan.nodes.size plan.outputs plan.outputs.size with
      | error e => simp [hout] at hcheck
      | ok _ =>
        simp only [hout] at hcheck
        cases hcons : checkPlanConsistency plan with
        | error e => simp [hcons] at hcheck
        | ok _ =>
          simp only [hcons, Except.ok.injEq] at hcheck
          subst hcheck
          exact ⟨checkNodesPrefix_size hpref, checkNodesPrefix_sound hreal (Nat.le_refl _) hpref⟩

/-- Corollary for `BridgeLogZ`: targets exact `mass(rootTarget)` across `Eliminate` and
nested `Pullback` layers, guarantees `0 < nChains`, and guarantees
`reqNorm = .exactNorm → rootNorm = .exactNorm`. -/
theorem checkPlan_bridgeLogZ_sound {env : PlanEnv} {plan : InferencePlan}
    {infos : Array NodeInfo}
    (hcheck : checkPlan plan = .ok infos) (hreal : Realizes env plan)
    {i mIdx dIdx rootIdx rootDim nChains : Nat} {rootName : String} {rootNorm reqNorm : NormTag}
    (hi : i < infos.size)
    (hinfo : infos[i]'hi = .bridgeLogZ mIdx dIdx rootIdx rootName rootDim nChains rootNorm reqNorm) :
    0 < nChains ∧
    plan.nodes[rootIdx]? = some (.target rootName rootDim rootNorm) ∧
    (reqNorm = .exactNorm → rootNorm = .exactNorm) ∧
    env.drawsLaw dIdx = env.meas mIdx ∧
    env.bridgeEstimand i = (env.meas rootIdx).totalMass := by
  have hs := (checkPlan_sound hcheck hreal).2 i hi
  rw [hinfo] at hs
  obtain ⟨_, _, _, hnPos, hnodeR, hnormImp, hlaw, _, hest⟩ := hs
  exact ⟨hnPos, hnodeR, hnormImp, hlaw, hest⟩

/-- Corollary for production `BasinEvidence`: discharges `fitScheme = .pilotFrozen`,
`mode ∈ {.one, .indepChains}`, exact root-target mass `Z`, averaged multi-tilt `EValue` at
candidate basin mass `W ≤ Z`, and monotonicity in `w`. -/
theorem checkPlan_basinEvidence_sound {env : PlanEnv} {plan : InferencePlan}
    {infos : Array NodeInfo}
    (hcheck : checkPlan plan = .ok infos) (hreal : Realizes env plan)
    {i mIdx dIdx rootIdx rootDim nChains : Nat} {rootName : String}
    {mode : BasinMode} {fitScheme : FitScheme} {rootNorm : NormTag}
    (hi : i < infos.size)
    (hinfo : infos[i]'hi = .basinEvidence mIdx dIdx rootIdx rootName rootDim nChains mode fitScheme rootNorm) :
    let ex := env.basinExp i
    0 < nChains ∧
    (mode = .one ∨ mode = .indepChains) ∧
    fitScheme = .pilotFrozen ∧
    env.drawsLaw dIdx = env.meas mIdx ∧
    ex.Z = (env.meas rootIdx).totalMass.toReal ∧
    ex.W ≤ ex.Z ∧
    Cascade.Transforms.BasinEvidence.EValue (ex.μ_pilot.prod ex.μ_prod) (ex.evalUpper ex.W) ∧
    (∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → ∀ ω, ex.evalUpper w₁ ω ≤ ex.evalUpper w₂ ω) ∧
    (mode = .indepChains → ex.η = 0 →
      ex.evalUpper = fun w => Cascade.Transforms.BasinEvidence.upperTestIndepChains ex.Q ex.P ex.a w) := by
  intro ex
  have hs := (checkPlan_sound hcheck hreal).2 i hi
  rw [hinfo] at hs
  obtain ⟨_, _, _, hnPos, _, hlaw, _, hmode, hfit, hZeq, hEv, hMono, hIndep0⟩ := hs
  exact ⟨hnPos, hmode, hfit, hlaw, hZeq, ex.hW_le_Z, hEv, hMono, hIndep0⟩

/-- End-to-end false-drop probability bound `≤ δ` on `ex.μ_pilot.prod ex.μ_prod` for any
accepted production `BasinEvidence` node combined with valid `PilotFrozen` lower tests `R_l`. -/
theorem checkPlan_basinEvidence_wrong_drop {env : PlanEnv} {plan : InferencePlan}
    {infos : Array NodeInfo}
    (hcheck : checkPlan plan = .ok infos) (hreal : Realizes env plan)
    {i mIdx dIdx rootIdx rootDim nChains : Nat} {rootName : String}
    {mode : BasinMode} {fitScheme : FitScheme} {rootNorm : NormTag}
    (hi : i < infos.size)
    (hinfo : infos[i]'hi = .basinEvidence mIdx dIdx rootIdx rootName rootDim nChains mode fitScheme rootNorm)
    {ι T : Type*} [Fintype ι] [Fintype T] [Nonempty T]
    (R : ι → Cascade.Transforms.BasinEvidence.Ratios ((env.basinExp i).Ω_pilot × (env.basinExp i).Ω_prod))
    (href : ∀ p l, (Cascade.Transforms.BasinEvidence.Ratios.slicePilot (R l) p).Reference
      (env.basinExp i).μ_prod (env.basinExp i).Z)
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {δ τ β : ℝ} {α : ι → ℝ} (hα : ∀ l, 0 < α l) (hβ : 0 < β) (hδ : (∑ l, α l) + β ≤ δ)
    {lower upper : (env.basinExp i).Ω_pilot × (env.basinExp i).Ω_prod → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω →
      ∃ l, 1 / α l ≤ Cascade.Transforms.BasinEvidence.lowerTest (R l) t (Real.exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω →
      1 / β ≤ (env.basinExp i).evalUpper (Real.exp (upper ω)) ω) :
    ((env.basinExp i).μ_pilot.prod (env.basinExp i).μ_prod).real
      {ω | upper ω + τ < lower ω ∧ Real.exp (-τ) * (env.basinExp i).Z < (env.basinExp i).W} ≤ δ := by
  let ex := env.basinExp i
  obtain ⟨_, _, _, _, _, _, hU_ev, hU_mono, _⟩ :=
    checkPlan_basinEvidence_sound hcheck hreal hi hinfo
  have hL_ev : ∀ l, Cascade.Transforms.BasinEvidence.EValue (ex.μ_pilot.prod ex.μ_prod)
      (Cascade.Transforms.BasinEvidence.lowerTest (R l) t ex.Z) := fun l => by
    refine Cascade.Transforms.BasinEvidence.pilotFrozen_from_prod_evalue
      (μ_pilot := ex.μ_pilot) (μ_prod := ex.μ_prod) ?_ ?_ ?_
    · intro ω
      exact div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun m _ =>
        add_nonneg (sub_nonneg.mpr (ht j).2)
          (div_nonneg (mul_nonneg (ht j).1 ((R l).nonneg m ω)) ex.hZ.le)) (Nat.cast_nonneg _)
    · have := (R l).meas
      unfold Cascade.Transforms.BasinEvidence.lowerTest Cascade.Transforms.BasinEvidence.Ratios.lowerBet
      fun_prop
    · intro p
      have hslice : (fun y => Cascade.Transforms.BasinEvidence.lowerTest (R l) t ex.Z (p, y)) =
          Cascade.Transforms.BasinEvidence.lowerTest
            (Cascade.Transforms.BasinEvidence.Ratios.slicePilot (R l) p) t ex.Z := by
        funext y
        unfold Cascade.Transforms.BasinEvidence.lowerTest
          Cascade.Transforms.BasinEvidence.Ratios.lowerBet
          Cascade.Transforms.BasinEvidence.Ratios.slicePilot
        rfl
      rw [hslice]
      exact Cascade.Transforms.BasinEvidence.EValue.average fun j =>
        (Cascade.Transforms.BasinEvidence.Ratios.slicePilot (R l) p).lowerBet_valid (href p l) ex.hZ (ht j)
  have hL_anti : ∀ l {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ → ∀ ω,
      Cascade.Transforms.BasinEvidence.lowerTest (R l) t z₂ ω ≤
        Cascade.Transforms.BasinEvidence.lowerTest (R l) t z₁ ω := fun l {z₁ z₂} hz₁ hle ω =>
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (R l).lowerBet_anti (ht j) hz₁ hle ω) (Nat.cast_nonneg _)
  exact Cascade.Transforms.BasinEvidence.wrong_drop_of_evalues ex.hZ ex.hW
    hL_ev hL_anti hU_ev hU_mono hα hβ hδ hl hu

/-! ## Section 4: Generic Rewrite Equivalence (`checkRewrite_sound`) -/

/-- Two environments agree on root targets when matching `Target(name, dim, nt)` nodes
(with the exact same name, dimension, and `NormTag`) denote the exact same base target measure. -/
def TargetsAgree (envB : PlanEnv) (before : InferencePlan)
    (envA : PlanEnv) (after : InferencePlan) : Prop :=
  ∀ (i j : Nat) (name : String) (dim : Nat) (nt : NormTag),
    before.nodes[i]? = some (.target name dim nt) →
    after.nodes[j]? = some (.target name dim nt) →
    envB.meas i = envA.meas j

private lemma normalizeOutputsPrefix_spec {infos : Array NodeInfo} {outputs : Array Nat}
    {k : Nat} {norms : Array NormalizedOutput}
    (hk : k ≤ outputs.size)
    (h : normalizeOutputsPrefix infos outputs k = .ok norms) :
    ∃ (hsize : norms.size = k),
      ∀ (idx : Nat) (hidx : idx < k),
        ∃ (o : Nat) (ho : o < infos.size),
          outputs[idx]? = some o ∧
          (infos[o]'ho).normalize = some (norms[idx]'(hsize ▸ hidx)) := by
  induction k generalizing norms with
  | zero =>
    simp [normalizeOutputsPrefix] at h
    subst h
    exact ⟨rfl, fun idx hidx => (Nat.not_lt_zero idx hidx).elim⟩
  | succ k ih =>
    simp only [normalizeOutputsPrefix] at h
    cases hpref : normalizeOutputsPrefix infos outputs k with
    | error e => simp [hpref, bind, Except.bind] at h
    | ok prev =>
      simp only [hpref, bind, Except.bind] at h
      have hltOut : k < outputs.size := Nat.lt_of_succ_le hk
      have hgetOut : outputs[k]? = some (outputs[k]'hltOut) := Array.getElem?_eq_getElem hltOut
      rw [hgetOut] at h
      simp only at h
      cases hgetInfo : infos[outputs[k]'hltOut]? with
      | none => simp [hgetInfo] at h
      | some info =>
        simp only [hgetInfo] at h
        cases hnorm : info.normalize with
        | none => simp [hnorm] at h
        | some norm =>
          simp only [hnorm, Except.ok.injEq] at h
          subst h
          obtain ⟨hprevSize, hprevSpec⟩ := ih (Nat.le_of_succ_le hk) hpref
          have hnewSize : (prev.push norm).size = k + 1 := by simp [hprevSize]
          refine ⟨hnewSize, fun idx hidx => ?_⟩
          by_cases hilt : idx < k
          · obtain ⟨o, ho, hOut, hNorm⟩ := hprevSpec idx hilt
            refine ⟨o, ho, hOut, ?_⟩
            rw [Array.getElem_push_lt (by omega)]
            exact hNorm
          · have heq : idx = k := by omega
            subst heq
            have ho : outputs[idx]'hltOut < infos.size := array_getElem?_some_lt hgetInfo
            refine ⟨outputs[idx]'hltOut, ho, hgetOut, ?_⟩
            rw [array_getElem_of_getElem?_some hgetInfo ho]
            have hpush : (prev.push norm)[idx]'(hnewSize ▸ hidx) = norm := by
              subst hprevSize
              exact Array.getElem_push_eq
            rw [hpush]
            exact hnorm

def OutputEstimandsMatch (envB : PlanEnv) (oB : Nat) (envA : PlanEnv) (oA : Nat) :
    NormalizedOutput → Prop
  | .baseMeasure _ _ _ =>
      envB.meas oB = envA.meas oA
  | .baseDraws _ _ nChains _ =>
      0 < nChains ∧ envB.drawsLaw oB = envA.drawsLaw oA
  | .bridgeLogZ _ _ nChains _ _ =>
      0 < nChains ∧ envB.bridgeEstimand oB = envA.bridgeEstimand oA
  | .basinEvidence _ _ nChains mode fitScheme _ =>
      0 < nChains ∧
      (mode = .one ∨ mode = .indepChains) ∧
      fitScheme = .pilotFrozen ∧
      (envB.basinExp oB).Z = (envA.basinExp oA).Z ∧
      Cascade.Transforms.BasinEvidence.EValue
        ((envB.basinExp oB).μ_pilot.prod (envB.basinExp oB).μ_prod)
        ((envB.basinExp oB).evalUpper (envB.basinExp oB).W) ∧
      Cascade.Transforms.BasinEvidence.EValue
        ((envA.basinExp oA).μ_pilot.prod (envA.basinExp oA).μ_prod)
        ((envA.basinExp oA).evalUpper (envA.basinExp oA).W)

private lemma outputEstimandsMatch_of_normalize {envB envA : PlanEnv}
    {before after : InferencePlan}
    (hagree : TargetsAgree envB before envA after)
    {oB oA : Nat} {infoB infoA : NodeInfo} {norm : NormalizedOutput}
    (hSB : InfoSound envB before.nodes oB infoB)
    (hSA : InfoSound envA after.nodes oA infoA)
    (hNB : infoB.normalize = some norm)
    (hNA : infoA.normalize = some norm) :
    OutputEstimandsMatch envB oB envA oA norm := by
  cases infoB with
  | baseMeasure nameB dimB normB =>
    simp [NodeInfo.normalize] at hNB
    subst hNB
    cases infoA with
    | baseMeasure nameA dimA normA =>
      simp [NodeInfo.normalize] at hNA
      obtain ⟨rfl, rfl, rfl⟩ := hNA
      obtain ⟨_, hnodeB, _, _, _⟩ := hSB
      obtain ⟨_, hnodeA, _, _, _⟩ := hSA
      exact hagree oB oA nameA dimA normA hnodeB hnodeA
    | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _ | transport _ _ _ _
    | draws _ _ _ _ _ _ _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
      simp [NodeInfo.normalize] at hNA
  | elimMeasure _ _ _ _ _ _ _ => simp [NodeInfo.normalize] at hNB
  | pullbackMeasure _ _ _ _ _ _ _ _ _ => simp [NodeInfo.normalize] at hNB
  | transport _ _ _ _ => simp [NodeInfo.normalize] at hNB
  | draws lawB rootB nameB rdimB _ nChainsB _ _ isBaseB rootNormB =>
    cases isBaseB with
    | false => simp [NodeInfo.normalize] at hNB
    | true =>
      simp [NodeInfo.normalize] at hNB
      subst hNB
      cases infoA with
      | draws lawA rootA nameA rdimA _ nChainsA _ _ isBaseA rootNormA =>
        cases isBaseA with
        | false => simp [NodeInfo.normalize] at hNA
        | true =>
          simp [NodeInfo.normalize] at hNA
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hNA
          obtain ⟨_, _, hnPosB, hnodeB, hlawB, _, hbaseB⟩ := hSB
          obtain ⟨_, _, _, hnodeA, hlawA, _, hbaseA⟩ := hSA
          have hm := hagree rootB rootA nameA rdimA rootNormA hnodeB hnodeA
          exact ⟨hnPosB, by rw [hlawB, hlawA, hbaseB rfl, hbaseA rfl, hm]⟩
      | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
      | transport _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
        simp [NodeInfo.normalize] at hNA
  | bridgeLogZ _ _ rootB nameB rdimB nChainsB rootNormB reqNormB =>
    simp [NodeInfo.normalize] at hNB
    subst hNB
    cases infoA with
    | bridgeLogZ _ _ rootA nameA rdimA nChainsA rootNormA reqNormA =>
      simp [NodeInfo.normalize] at hNA
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hNA
      obtain ⟨_, _, _, hnPosB, hnodeB, _, _, _, hestB⟩ := hSB
      obtain ⟨_, _, _, _, hnodeA, _, _, _, hestA⟩ := hSA
      have hm := hagree rootB rootA nameA rdimA rootNormA hnodeB hnodeA
      dsimp only [OutputEstimandsMatch]
      exact ⟨hnPosB, by rw [hestB, hestA, hm]⟩
    | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
    | transport _ _ _ _ | draws _ _ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ =>
      simp [NodeInfo.normalize] at hNA
  | basinEvidence _ _ rootB nameB rdimB nChainsB modeB fitB rootNormB =>
    simp [NodeInfo.normalize] at hNB
    subst hNB
    cases infoA with
    | basinEvidence _ _ rootA nameA rdimA nChainsA modeA fitA rootNormA =>
      simp [NodeInfo.normalize] at hNA
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hNA
      obtain ⟨_, _, _, hnPosB, hnodeB, _, _, hmodeB, hfitB, hZB, hEvB, _, _⟩ := hSB
      obtain ⟨_, _, _, _, hnodeA, _, _, _, _, hZA, hEvA, _, _⟩ := hSA
      have hm := hagree rootB rootA nameA rdimA rootNormA hnodeB hnodeA
      dsimp only [OutputEstimandsMatch]
      exact ⟨hnPosB, hmodeB, hfitB, by rw [hZB, hZA, hm], hEvB, hEvA⟩
    | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
    | transport _ _ _ _ | draws _ _ _ _ _ _ _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ =>
      simp [NodeInfo.normalize] at hNA

/-- **Generic Rewrite Soundness Theorem (`checkRewrite_sound`):**
Certifies exact estimand equivalence across `Eliminate` + nested `Pullback` + frozen-coord
`BridgeLogZ` rewiring + dead `PushForward` pruning. -/
theorem checkRewrite_sound {envB envA : PlanEnv} {before after : InferencePlan}
    {norms : Array NormalizedOutput}
    (hrew : checkRewrite before after = .ok norms)
    (hrealB : Realizes envB before)
    (hrealA : Realizes envA after)
    (hagree : TargetsAgree envB before envA after) :
    before.outputs.size = norms.size ∧
    after.outputs.size = norms.size ∧
    ∀ (k : Nat) (hk : k < norms.size),
      ∃ (oB oA : Nat),
        before.outputs[k]? = some oB ∧
        after.outputs[k]? = some oA ∧
        OutputEstimandsMatch envB oB envA oA (norms[k]'hk) := by
  unfold checkRewrite at hrew
  simp only [bind, Except.bind] at hrew
  cases hcB : checkPlan before with
  | error e => simp [hcB] at hrew
  | ok infosB =>
    simp only [hcB] at hrew
    cases hcA : checkPlan after with
    | error e => simp [hcA] at hrew
    | ok infosA =>
      simp only [hcA] at hrew
      cases hnB : normalizeOutputs infosB before.outputs with
      | error e => simp [hnB] at hrew
      | ok normsB =>
        simp only [hnB] at hrew
        cases hnA : normalizeOutputs infosA after.outputs with
        | error e => simp [hnA] at hrew
        | ok normsA =>
          simp only [hnA] at hrew
          split_ifs at hrew with heq
          cases hrew
          have hEqArr : normsB = norms := by simpa using heq
          obtain ⟨hsizeB, hspecB⟩ := normalizeOutputsPrefix_spec (Nat.le_refl _) hnB
          obtain ⟨hsizeA, hspecA⟩ := normalizeOutputsPrefix_spec (Nat.le_refl _) hnA
          have hSoundB := (checkPlan_sound hcB hrealB).2
          have hSoundA := (checkPlan_sound hcA hrealA).2
          have hszB : before.outputs.size = norms.size := by rw [← hsizeB, hEqArr]
          have hszA : after.outputs.size = norms.size := hsizeA.symm
          refine ⟨hszB, hszA, fun k hk => ?_⟩
          obtain ⟨oB, hoB, hOutB, hNB⟩ := hspecB k (hszB ▸ hk)
          obtain ⟨oA, hoA, hOutA, hNA⟩ := hspecA k (hszA ▸ hk)
          have hNB' : (infosB[oB]'hoB).normalize = some (norms[k]'hk) := by
            rw [hNB]
            congr 1
            subst hEqArr
            rfl
          have hNA' : (infosA[oA]'hoA).normalize = some (norms[k]'hk) := by
            simpa using hNA
          exact ⟨oB, oA, hOutB, hOutA,
            outputEstimandsMatch_of_normalize hagree (hSoundB oB hoB) (hSoundA oA hoA) hNB' hNA'⟩

/-! ## Section 5: Canonical Plans & Kernel-Verified Accidental-Drift Rejections -/

/-- Canonical 3-layer nested pullback plan before Pass 1/2 optimization (`One` + `IndepChains`). -/
def canonicalNestedBefore : InferencePlan where
  schema := expectedSchema
  nodes := #[
    .target "std_normal_2d" 2 .exactNorm,
    .fitTransport 0 .groupWhitening true,
    .pullback 0 1 true,
    .fitTransport 2 .affineWhitening true,
    .pullback 2 3 true,
    .fitTransport 4 .quadraticShear true,
    .pullback 4 5 true,
    .sample 6 4 .hmc,
    .pushForward 7 5,
    .pushForward 8 3,
    .pushForward 9 1,
    .bridgeLogZ 0 10 .exactNorm,
    .basinEvidence 0 10 .one .pilotFrozen,
    .basinEvidence 0 10 .indepChains .pilotFrozen
  ]
  outputs := #[11, 12, 13]

/-- Canonical optimized 3-layer nested pullback plan (frozen-coord bridge + pruned PushForward). -/
def canonicalNestedAfter : InferencePlan where
  schema := expectedSchema
  nodes := #[
    .target "std_normal_2d" 2 .exactNorm,
    .fitTransport 0 .groupWhitening true,
    .pullback 0 1 true,
    .fitTransport 2 .affineWhitening true,
    .pullback 2 3 true,
    .fitTransport 4 .quadraticShear true,
    .pullback 4 5 true,
    .sample 6 4 .hmc,
    .bridgeLogZ 6 7 .exactNorm,
    .basinEvidence 6 7 .one .pilotFrozen,
    .basinEvidence 6 7 .indepChains .pilotFrozen
  ]
  outputs := #[8, 9, 10]

theorem canonicalNested_rewrite_accepted :
    (checkRewrite canonicalNestedBefore canonicalNestedAfter).isOk = true := by decide

theorem relativeLogZ_upToConstant_accepted :
    (checkPlan {
      schema := expectedSchema
      nodes := #[.target "stan_propto" 4 .upToConstant, .sample 0 4 .hmc, .bridgeLogZ 0 1 .upToConstant]
      outputs := #[2]
    }).isOk = true := by decide

theorem normNotExact_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "stan_propto" 4 .upToConstant, .sample 0 4 .hmc, .bridgeLogZ 0 1 .exactNorm]
      outputs := #[2]
    } = .error (.normNotExact 2 0) := by decide

theorem driftA_missingLogDet_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .fitTransport 0 .groupWhitening true, .pullback 0 1 false]
      outputs := #[2]
    } = .error (.missingLogDet 2 1) := by decide

theorem driftA_unfrozen_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .fitTransport 0 .groupWhitening false, .pullback 0 1 true]
      outputs := #[2]
    } = .error (.unfrozenTransport 2 1) := by decide

theorem driftB_bulkEss_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .sample 0 4 .hmc, .basinEvidence 0 1 .bulkEss .pilotFrozen]
      outputs := #[2]
    } = .error (.unsupportedBasinMode 2 .bulkEss) := by decide

theorem researchOnly_guardedIndepChains_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .sample 0 4 .hmc, .basinEvidence 0 1 .guardedIndepChains .pilotFrozen]
      outputs := #[2]
    } = .error (.researchOnlyBasinMode 2 .guardedIndepChains) := by decide

theorem driftC_lawMismatch_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .fitTransport 0 .groupWhitening true, .pullback 0 1 true,
        .sample 2 4 .hmc, .bridgeLogZ 0 3]
      outputs := #[4]
    } = .error (.lawMismatch 4 0 2) := by decide

theorem driftD1_dependentSupport_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "garch" 2, .eliminate 0 1 .logQuad #[.real, .real] #[#[1], #[]]]
      outputs := #[1]
    } = .error (.dependentSupport 1 1) := by decide

theorem driftD2_basinAfterEliminate_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "gp" 4, .eliminate 0 2 .denseGp #[.real, .real, .real, .real] #[#[], #[], #[], #[]],
        .sample 1 4 .hmc, .basinEvidence 1 2 .one .pilotFrozen]
      outputs := #[3]
    } = .error (.basinAfterEliminate 3 1) := by decide

theorem driftD3_boundedElim_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "half" 2, .eliminate 0 1 .logQuad #[.real, .bounded] #[#[], #[]]]
      outputs := #[1]
    } = .error (.invalidElimSupport 1 .logQuad 1) := by decide

theorem driftD3_hmmNonDiscrete_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "hmm" 2, .eliminate 0 1 .hmm #[.real, .real] #[#[], #[]]]
      outputs := #[1]
    } = .error (.invalidElimSupport 1 .hmm 1) := by decide

theorem driftE_sameChainHalfSplit_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 4, .sample 0 4 .hmc, .basinEvidence 0 1 .one .sameChainHalfSplit]
      outputs := #[2]
    } = .error (.invalidFitScheme 2 .sameChainHalfSplit) := by decide

theorem discreteKeptHmc_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "hmm" 3, .eliminate 0 2 .hmm #[.real, .discrete, .discrete] #[#[], #[], #[]],
        .sample 1 4 .hmc]
      outputs := #[2]
    } = .error (.gradientKernelOnDiscrete 2 1) := by decide

theorem discreteKeptAffine_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "hmm" 3, .eliminate 0 2 .hmm #[.real, .discrete, .discrete] #[#[], #[], #[]],
        .fitTransport 1 .affineWhitening true]
      outputs := #[2]
    } = .error (.continuousOpOnDiscrete 2 1) := by decide

theorem emptyOutputs_rejected :
    checkPlan { schema := expectedSchema, nodes := #[.target "t" 2], outputs := #[] } =
      .error .emptyOutputs := by decide

theorem targetDimConflict_rejected :
    checkPlan { schema := expectedSchema, nodes := #[.target "t" 2, .target "t" 4], outputs := #[0] } =
      .error (.targetDimConflict 1 "t" 2 4) := by decide

theorem targetNormConflict_rejected :
    checkPlan {
      schema := expectedSchema
      nodes := #[.target "t" 2 .exactNorm, .target "t" 2 .upToConstant]
      outputs := #[0]
    } = .error (.targetNormConflict 1 "t" .exactNorm .upToConstant) := by decide

theorem badRewrite_targetSwap_rejected :
    (checkRewrite
      { schema := expectedSchema, nodes := #[.target "a" 2, .sample 0 4 .hmc, .bridgeLogZ 0 1], outputs := #[2] }
      { schema := expectedSchema, nodes := #[.target "b" 2, .sample 0 4 .hmc, .bridgeLogZ 0 1], outputs := #[2] }).isOk = false := by
  decide

theorem badRewrite_modeDowngrade_rejected :
    (checkRewrite
      { schema := expectedSchema, nodes := #[.target "a" 2, .sample 0 4 .hmc, .basinEvidence 0 1 .one .pilotFrozen], outputs := #[2] }
      { schema := expectedSchema, nodes := #[.target "a" 2, .sample 0 4 .hmc, .basinEvidence 0 1 .indepChains .pilotFrozen], outputs := #[2] }).isOk = false := by
  decide

theorem badRewrite_normFlip_rejected :
    (checkRewrite
      { schema := expectedSchema, nodes := #[.target "a" 2 .exactNorm, .sample 0 4 .hmc, .bridgeLogZ 0 1 .exactNorm], outputs := #[2] }
      { schema := expectedSchema, nodes := #[.target "a" 2 .exactNorm, .sample 0 4 .hmc, .bridgeLogZ 0 1 .upToConstant], outputs := #[2] }).isOk = false := by
  decide

theorem badRewrite_baseNormFlip_rejected :
    (checkRewrite
      { schema := expectedSchema, nodes := #[.target "a" 2 .exactNorm], outputs := #[0] }
      { schema := expectedSchema, nodes := #[.target "a" 2 .upToConstant], outputs := #[0] }).isOk = false := by
  decide

theorem badRewrite_bridgeChainsDrop_rejected :
    (checkRewrite
      { schema := expectedSchema, nodes := #[.target "a" 2 .upToConstant, .sample 0 4 .hmc, .bridgeLogZ 0 1 .upToConstant], outputs := #[2] }
      { schema := expectedSchema, nodes := #[.target "a" 2 .upToConstant, .sample 0 1 .hmc, .bridgeLogZ 0 1 .upToConstant], outputs := #[2] }).isOk = false := by
  decide

end NumenomicsPlan
