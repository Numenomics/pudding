import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.DenseGpDerivative
import NumenomicsPPL.ResidualComposition

/-! # Dense GP elimination on the original latent coordinates -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace NumenomicsPPL

namespace DenseGp

variable {Θ : Type*} [MeasurableSpace Θ] {n d : ℕ}

/-- The retained measure absorbs priors, Jacobians and other factors independent of f.
Inputs and observations have the same finite row index as f. -/
structure Model (Θ : Type*) [MeasurableSpace Θ] (n d : ℕ) where
  X : Fin n → Vec d
  y : Vec n
  jitter : ℝ
  α : Θ → ℝ
  ℓ : Θ → ℝ
  σ : Θ → ℝ
  m : Θ → Vec n
  hj : 0 < jitter
  ha : Measurable α
  hl : Measurable ℓ
  hs : Measurable σ
  hm : Measurable m
  length_pos : ∀ θ, 0 < ℓ θ
  noise_pos : ∀ θ, 0 < σ θ

private lemma log_meas {A : Θ → Mat n} {x : Θ → Vec n}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (hx : Measurable x) :
    Measurable (fun θ => logPdf (A θ) (x θ)) := by
  have hd := measurable_det_fin hA
  have hi (i : Fin n) : Measurable (fun θ => ((A θ)⁻¹ *ᵥ x θ) i) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← cramer_eq_adjugate_mulVec, cramer_apply]
    refine hd.inv.mul (measurable_det_fin fun j k => ?_)
    by_cases h : k = i
    · simpa [updateCol_apply, h, Function.comp_def] using (measurable_pi_apply j).comp hx
    · simpa [updateCol_apply, h] using hA j k
  have hq : Measurable (fun θ => x θ ⬝ᵥ (A θ)⁻¹ *ᵥ x θ) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hx).mul (hi i)
  exact (measurable_const.sub (hd.log.div_const 2)).sub (hq.div_const 2)

namespace Model

variable (M : Model Θ n d)

def K (θ : Θ) := prior M.X (M.α θ) (M.ℓ θ) M.jitter
def S (θ : Θ) := M.σ θ ^ 2 • (1 : Mat n)

theorem prior_spd (θ : Θ) : (M.K θ).PosDef := prior_posDef _ _ _ M.hj

theorem noise_spd (θ : Θ) : (M.S θ).PosDef :=
  PosDef.one.smul (pow_pos (M.noise_pos θ) 2)

private lemma hK (i j : Fin n) : Measurable (fun θ => M.K θ i j) := by
  simp only [K, prior, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rbf, of_apply]
  have ha := M.ha
  have hl := M.hl
  fun_prop

private lemma hS (i j : Fin n) : Measurable (fun θ => M.S θ i j) := by
  simp only [S, Matrix.smul_apply, smul_eq_mul]
  have hs := M.hs
  fun_prop

def joint (p : Θ × Vec n) := pdf (M.K p.1) (p.2 - M.m p.1) * pdf (M.S p.1) (M.y - p.2)

def evidence (θ : Θ) := pdf (M.K θ + M.S θ) (M.y - M.m θ)

def conditional (θ : Θ) (f : Vec n) :=
  pdf (post (M.K θ) (M.S θ)) (f - (M.m θ + gain (M.K θ) (M.S θ) *ᵥ (M.y - M.m θ)))

theorem joint_eq (θ : Θ) (f : Vec n) :
    M.joint (θ, f) = M.evidence θ * M.conditional θ f := by
  simpa [joint, evidence, conditional, sub_add_eq_sub_sub] using
    pdf_factorization (M.prior_spd θ) (M.noise_spd θ) (M.y - M.m θ) (f - M.m θ)

theorem log_marginal (θ : Θ) :
    Real.log (∫⁻ f, M.joint (θ, f)).toReal =
      logPdf (M.K θ + M.S θ) (M.y - M.m θ) := by
  simp only [joint]
  rw [marginal (M.prior_spd θ) (M.noise_spd θ), pdf, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp]

/-- Derivative of the integral itself in log space, along a real parameter path. -/
theorem log_marginal_deriv (P : Model ℝ n d) {t dα dℓ dσ : ℝ} {dm : Vec n}
    (ha : HasDerivAt P.α dα t) (hl : HasDerivAt P.ℓ dℓ t) (hs : HasDerivAt P.σ dσ t)
    (hm : ∀ i, HasDerivAt (fun s => P.m s i) (dm i) t) :
    let C := P.K t + P.S t
    let a := C⁻¹ *ᵥ (P.y - P.m t)
    let D := tangent P.X (P.α t) (P.ℓ t) (P.σ t) dα dℓ dσ
    HasDerivAt (fun s => Real.log (∫⁻ f, P.joint (s, f)).toReal)
      ((a ⬝ᵥ D *ᵥ a - trace (C⁻¹ * D)) / 2 + dm ⬝ᵥ a) t := by
  simp_rw [P.log_marginal]
  exact marginal_deriv P.X P.y P.hj ha hl hs hm (P.length_pos t)

private lemma joint_meas : Measurable M.joint := by
  have h₁ := log_meas (A := fun p : Θ × Vec n => M.K p.1)
    (fun i j => (M.hK i j).comp measurable_fst) (measurable_snd.sub (M.hm.comp measurable_fst))
  have h₂ := log_meas (A := fun p : Θ × Vec n => M.S p.1)
    (x := fun p => M.y - p.2) (fun i j => (M.hS i j).comp measurable_fst)
    (measurable_const.sub measurable_snd)
  exact h₁.exp.ennreal_ofReal.mul h₂.exp.ennreal_ofReal

private lemma evidence_meas : Measurable M.evidence :=
  (log_meas (A := fun θ => M.K θ + M.S θ) (x := fun θ => M.y - M.m θ)
    (fun i j => (M.hK i j).add (M.hS i j)) (measurable_const.sub M.hm)).exp.ennreal_ofReal

private lemma conditional_meas : Measurable (fun p : Θ × Vec n => M.conditional p.1 p.2) := by
  have he (p : Θ × Vec n) : M.conditional p.1 p.2 = M.joint p / M.evidence p.1 := by
    obtain ⟨θ, f⟩ := p
    rw [M.joint_eq, mul_comm, ENNReal.mul_div_cancel_right
      (show M.evidence θ ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      ENNReal.ofReal_ne_top]
  simp_rw [he]
  exact M.joint_meas.div (M.evidence_meas.comp measurable_fst)

/-- Simulate independent centered GP and noise draws, then correct the simulated residual. -/
def reconstruct : Kernel Θ (Vec n) where
  toFun θ := ((volume.withDensity (pdf (M.K θ))).prod (volume.withDensity (pdf (M.S θ)))).map
    (matheron (M.K θ) (M.S θ) (M.m θ) M.y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have he (θ : Θ) :
        (((volume.withDensity (pdf (M.K θ))).prod (volume.withDensity (pdf (M.S θ)))).map
          (matheron (M.K θ) (M.S θ) (M.m θ) M.y)) s = ∫⁻ f in s, M.conditional θ f := by
      rw [matheron_map (M.prior_spd θ) (M.noise_spd θ), withDensity_apply _ hs]
      rfl
    simp_rw [he]
    exact M.conditional_meas.lintegral_prod_right'

theorem reconstruct_apply (θ : Θ) :
    M.reconstruct θ = volume.withDensity (M.conditional θ) :=
  matheron_map (M.prior_spd θ) (M.noise_spd θ) _ _

instance : IsMarkovKernel M.reconstruct := by
  refine ⟨fun θ => ⟨?_⟩⟩
  rw [M.reconstruct_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact shift_normalized (post_posDef (M.prior_spd θ) (M.noise_spd θ)) _

end Model
end DenseGp

open DenseGp

variable {Θ : Type*} [MeasurableSpace Θ] {n d : ℕ}

/-- Native Pass 4 rewrite. The base measure includes all retained factors. -/
def denseGp_sound (μ : Measure Θ) (M : Model Θ n d) :
    SoundRewrite (Θ × Vec n) Θ ((μ.prod volume).withDensity M.joint) where
  ν := μ.withDensity M.evidence
  K := Kernel.id ×ₖ M.reconstruct
  markov := inferInstance
  sound := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul μ M.evidence_meas (Kernel.measurable_coe _ hs),
      withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (M.joint_meas.indicator hs).aemeasurable]
    refine lintegral_congr fun θ => ?_
    simp only [Pi.mul_apply]
    rw [Kernel.id_prod_apply' _ _ hs, M.reconstruct_apply,
      withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs),
      ← lintegral_const_mul' _ _ (show M.evidence θ ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun f => ?_
    by_cases h : (θ, f) ∈ s <;> simp [h, M.joint_eq]

theorem denseGp_fiberwise (μ : Measure Θ) (M : Model Θ n d) :
    IsFiberwiseKernel (denseGp_sound μ M).K := by
  intro θ s hs
  change (Kernel.id ×ₖ M.reconstruct) θ _ = _
  rw [Kernel.id_prod_apply' _ _ (hs.prod MeasurableSet.univ)]
  by_cases h : θ ∈ s <;> simp [h, Set.preimage, Set.indicator]

end NumenomicsPPL
