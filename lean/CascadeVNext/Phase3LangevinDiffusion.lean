import CascadeVNext.Phase3LangevinDiffusionSpec
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CascadeVNext.Phase3LangevinDiffusion

open CascadeVNext.Phase3LangevinDiffusionSpec

theorem leapfrog_symplectic_area_preserving : LeapfrogSymplecticAreaPreservingProp := by
  intro h g1 g2
  simp only []
  rw [Matrix.det_mul, Matrix.det_mul]
  simp [Matrix.det_fin_two_of]

theorem leapfrog_time_reversibility_1d : LeapfrogTimeReversibility1DProp := by
  intro g h q p
  dsimp only
  have e : q + h * (p - h / 2 * g q) +
      h * (-(p - h / 2 * g q - h / 2 * g (q + h * (p - h / 2 * g q))) -
        h / 2 * g (q + h * (p - h / 2 * g q))) = q := by ring
  rw [e]
  ext <;> simp

theorem harmonic_oscillator_leapfrog_modified_hamiltonian :
    HarmonicOscillatorLeapfrogModifiedHamiltonianProp := by
  intro ω h q p
  simp only []
  ring

theorem ou_process_stationary_variance_exact : OuProcessStationaryVarianceExactProp := by
  intro θ σ dt v0 hθ hσ hdt
  simp only []
  have ha0 : 0 < Real.exp (-θ * dt) := Real.exp_pos _
  have ha1 : Real.exp (-θ * dt) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨⟨ha0, ha1⟩, by ring, ?_⟩
  intro hne
  set a := Real.exp (-θ * dt)
  set vInf := σ ^ 2 / (2 * θ)
  have hx : 0 < |v0 - vInf| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have e : a ^ 2 * v0 + (1 - a ^ 2) * vInf - vInf = a ^ 2 * (v0 - vInf) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have : a ^ 2 < 1 := by nlinarith
  nlinarith

theorem ula_gaussian_asymptotic_bias : UlaGaussianAsymptoticBiasProp := by
  intro τ h hτ hh hhτ
  simp only []
  have hpos : 0 < 1 - h * τ / 2 := by linarith
  have h1 : 2 * h / (1 - (1 - h * τ) ^ 2) = 1 / (τ * (1 - h * τ / 2)) := by
    have hd : 1 - (1 - h * τ) ^ 2 = h * τ * (2 - h * τ) := by ring
    have h2 : 0 < 2 - h * τ := by linarith
    rw [hd]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_pos (mul_pos hh hτ) hτ]

theorem mala_gaussian_log_acceptance_error : MalaGaussianLogAcceptanceErrorProp := by
  intro τ h x y hh
  simp only []
  field_simp
  ring

theorem gaussian_fisher_divergence_closed_form : GaussianFisherDivergenceClosedFormProp := by
  intro μ₁ μ₂ s1 s2 h1 h2
  simp only []
  refine ⟨by positivity, ?_, ?_⟩
  · intro hz
    have a0 : 0 ≤ ((μ₁ - μ₂) / s2) ^ 2 := by positivity
    have b0 : 0 ≤ (1 / s1 - 1 / s2) ^ 2 * s1 := by positivity
    have ha : ((μ₁ - μ₂) / s2) ^ 2 = 0 := by linarith
    have hb : (1 / s1 - 1 / s2) ^ 2 * s1 = 0 := by linarith
    have ha' : (μ₁ - μ₂) / s2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha
    have hb' : (1 / s1 - 1 / s2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · exact absurd h h1.ne'
    have hb'' : 1 / s1 - 1 / s2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb'
    rw [div_eq_zero_iff] at ha'
    refine ⟨?_, ?_⟩
    · rcases ha' with h | h
      · linarith
      · exact absurd h h2.ne'
    · have : 1 / s1 = 1 / s2 := by linarith
      simpa using this
  · rintro ⟨rfl, rfl⟩
    simp

theorem gaussian_log_sobolev_shift_equality : GaussianLogSobolevShiftEqualityProp := by
  intro μ s hs
  simp only []
  refine ⟨?_, by positivity⟩
  field_simp

end CascadeVNext.Phase3LangevinDiffusion

#print axioms CascadeVNext.Phase3LangevinDiffusion.leapfrog_symplectic_area_preserving
#print axioms CascadeVNext.Phase3LangevinDiffusion.leapfrog_time_reversibility_1d
#print axioms CascadeVNext.Phase3LangevinDiffusion.harmonic_oscillator_leapfrog_modified_hamiltonian
#print axioms CascadeVNext.Phase3LangevinDiffusion.ou_process_stationary_variance_exact
#print axioms CascadeVNext.Phase3LangevinDiffusion.ula_gaussian_asymptotic_bias
#print axioms CascadeVNext.Phase3LangevinDiffusion.mala_gaussian_log_acceptance_error
#print axioms CascadeVNext.Phase3LangevinDiffusion.gaussian_fisher_divergence_closed_form
#print axioms CascadeVNext.Phase3LangevinDiffusion.gaussian_log_sobolev_shift_equality
