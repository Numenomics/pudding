import Cascade.Transforms.Pullback

/-!
# Route A unbiasedness

* `zhat_unbiased_conditional_of`: given a frozen plan, `𝔼[Ẑ] = ∫ γ`.
* `zhat_unbiased_tower_of`: across phases, `𝔼[Ẑ | plan] = Z` for every plan and `𝔼[Ẑ] = Z`.

The tower theorem needs `pulledDensity ℓ T` to be measurable for every plan. We prove this
directly from the Rust-mirroring definitions (`measurable_pulledDensity`), so it holds for
every `T`, valid or not, and needs no smoothness hypothesis.
-/

noncomputable section

open MeasureTheory Set Matrix ProbabilityTheory
open scoped ENNReal

namespace Cascade.Unbiased

/-! ### Measurability of the Rust-mirroring maps -/

/-- A left fold whose step is jointly measurable in the parameter and the state is measurable
in the parameter, for any measurable initial state. -/
theorem measurable_foldl {X St A : Type*} [MeasurableSpace X] [MeasurableSpace St]
    (f : X → St → A → St) (hf : ∀ a, Measurable fun p : X × St => f p.1 p.2 a) :
    ∀ (l : List A) {g : X → St}, Measurable g → Measurable fun x => l.foldl (f x) (g x)
  | [], _, hg => hg
  | a :: l, _, hg => measurable_foldl f hf l ((hf a).comp (measurable_id.prodMk hg))

theorem measurable_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Measurable fun v : n → ℝ => A *ᵥ v :=
  (continuous_const.matrix_mulVec continuous_id).measurable

variable {d : ℕ}

theorem measurable_logAddExp_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => Cascade.logAddExp (f x) (g x) := by
  unfold Cascade.logAddExp
  fun_prop

theorem measurable_logSigma (ch : FunnelChild d) : Measurable ch.logSigma := by
  show Measurable fun θ => ch.logSigma θ
  cases hb : ch.logB with
  | none => simp only [FunnelChild.logSigma, hb]; fun_prop
  | some lb =>
    simp only [FunnelChild.logSigma, hb]
    exact measurable_const.mul
      (measurable_const.sub (measurable_logAddExp_comp
        (by fun_prop : Measurable fun θ : ℝ => ch.logA - 2 * ch.alpha * θ) measurable_const))

theorem measurable_muHat (ch : FunnelChild d) : Measurable ch.muHat := by
  show Measurable fun θ => ch.muHat θ
  simp only [FunnelChild.muHat]
  exact measurable_foldl (fun (θ : Vec d) acc (e : Fin d × ℝ × ℝ) => acc + e.2.1 * (θ e.1 - e.2.2))
    (fun e => by fun_prop) ch.locParents measurable_const

theorem measurable_forward (F : FunnelTransform d) : Measurable F.forward := by
  show Measurable fun u => F.forward u
  simp only [FunnelTransform.forward]
  refine measurable_foldl (fun u st i => F.fwdStep u st i) (fun i => ?_) F.order
    (measurable_id.prodMk measurable_const)
  cases hc : F.childSlot i with
  | none => simpa [FunnelTransform.fwdStep, hc] using measurable_snd
  | some ch =>
    simp only [FunnelTransform.fwdStep, hc]
    have hθ : Measurable fun p : Vec d × (Vec d × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
    have hls : Measurable fun p : Vec d × (Vec d × ℝ) => ch.logSigma (p.2.1 ch.parentIdx) :=
      (measurable_logSigma ch).comp ((measurable_pi_apply _).comp hθ)
    have hmu : Measurable fun p : Vec d × (Vec d × ℝ) => ch.muHat p.2.1 :=
      (measurable_muHat ch).comp hθ
    have hu : Measurable fun p : Vec d × (Vec d × ℝ) => p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    exact (measurable_update'.comp (hθ.prodMk (hmu.add ((Real.measurable_exp.comp hls).mul hu)))).prodMk
      ((measurable_snd.comp measurable_snd).add hls)

theorem measurable_shear_delta (sh : QuadraticShear d) : Measurable sh.delta := by
  show Measurable fun v => sh.delta v
  simp only [QuadraticShear.delta]
  refine measurable_foldl
    (fun (v : Fin sh.r → ℝ) (δ : Fin sh.r → ℝ) (e : Fin sh.r × Fin sh.r × ℝ) =>
      Function.update δ e.1 (δ e.1 + e.2.2 * v e.2.1 * v e.2.1))
    (fun e => ?_) sh.coeffs measurable_const
  exact measurable_update'.comp (measurable_snd.prodMk (by fun_prop))

theorem measurable_shear_apply (sh : QuadraticShear d) : Measurable sh.apply := by
  show Measurable fun z => z + sh.Q *ᵥ sh.delta (sh.Qᵀ *ᵥ z)
  exact measurable_id.add
    ((measurable_mulVec _).comp ((measurable_shear_delta sh).comp (measurable_mulVec _)))

theorem measurable_frozen_apply (T : FrozenTransform d) : Measurable T.apply :=
  (measurable_fst.comp (measurable_forward T.funnel)).comp
    ((Pullback.affApply_contDiff (n := 0) T.shift T.S).continuous.measurable.comp
      (measurable_shear_apply T.shear))

theorem measurable_logDetRust (T : FrozenTransform d) : Measurable T.logDetRust := by
  show Measurable fun z => T.funnel.logDet (affApply T.shift T.S (T.shear.apply z)) +
    Real.log |T.S.det|
  exact ((measurable_snd.comp (measurable_forward T.funnel)).comp
    ((Pullback.affApply_contDiff (n := 0) T.shift T.S).continuous.measurable.comp
      (measurable_shear_apply T.shear))).add measurable_const

/-- The pulled-back density is measurable for every frozen `T` and measurable `ℓ`. -/
theorem measurable_pulledDensity {ℓ : Vec d → ℝ} (hℓ : Measurable ℓ) (T : FrozenTransform d) :
    Measurable (pulledDensity ℓ T) :=
  ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((hℓ.comp (measurable_frozen_apply T)).add (measurable_logDetRust T)))

/-! ### Conditional unbiasedness -/

theorem zhat_unbiased_conditional_of (hq : Cascade.Spec.q0_density) :
    Cascade.Spec.zhat_unbiased_conditional := by
  intro d K charts hmix γ hγ M hM Ω _ P _ zs hzs hlaw _
  obtain ⟨hcont, hpos, -⟩ := hq d K charts hmix
  have hq0m : Measurable fun z => ENNReal.ofReal (q0 charts z) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hw : Measurable (isWeight γ charts) := hγ.div hq0m
  have hone : ∀ i, ∫⁻ ω, isWeight γ charts (zs i ω) ∂P = ∫⁻ z, γ z := by
    intro i
    rw [← lintegral_map hw (hzs i), hlaw i, q0Measure,
      lintegral_withDensity_eq_lintegral_mul _ hq0m hw]
    congr 1
    funext z
    simp only [Pi.mul_apply, isWeight]
    exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (hpos z)).ne' ENNReal.ofReal_ne_top
  have hwi : ∀ i, Measurable fun ω => isWeight γ charts (zs i ω) := fun i => hw.comp (hzs i)
  simp only [zHat]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hwi i),
    lintegral_finsetSum _ (fun i _ => hwi i)]
  simp only [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : M ≠ 0))
    (ENNReal.natCast_ne_top M), one_mul]

/-! ### Tower property -/

theorem zhat_unbiased_tower_of (hq : Cascade.Spec.q0_density)
    (he : Cascade.Spec.evidence_invariant) : Cascade.Spec.zhat_unbiased_tower := by
  intro d ℓ hℓ Ω₁ Ω₂ _ _ P₁ P₂ _ _ plan zs hplan hzs hlaw hind hae
  have hcond : ∀ ω₁, ∫⁻ ω₂, zHat (plan ω₁).M
      (isWeight (pulledDensity ℓ (plan ω₁).T) (plan ω₁).charts)
        (fun i => zs (plan ω₁) i ω₂) ∂P₂ = ∫⁻ θ, ENNReal.ofReal (Real.exp (ℓ θ)) := by
    intro ω₁
    obtain ⟨hT, hmix, hM⟩ := hplan ω₁
    rw [zhat_unbiased_conditional_of hq d _ (plan ω₁).charts hmix _
      (measurable_pulledDensity hℓ _) _ hM P₂ (zs (plan ω₁)) (hzs _) (hlaw ω₁) (hind ω₁)]
    exact he d _ hT ℓ hℓ
  refine ⟨hcond, ?_⟩
  rw [lintegral_prod _ hae]
  simp only [hcond, lintegral_const, measure_univ, mul_one]

end Cascade.Unbiased
