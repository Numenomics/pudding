/-
  Cascade vNext — Phase 3 Wave 7 Batch R proofs (R1–R8).
  Proves the frozen specs in `CascadeVNext.Phase3VariationalSpec`.
-/

import CascadeVNext.Phase3VariationalSpec
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3Variational

open MeasureTheory
open scoped BigOperators

/-! ## Shared finite-sum inequalities -/

/-- Gibbs' inequality: `KL(q ‖ r) ≥ 0` for positive probability vectors. -/
lemma gibbs {ι : Type*} [Fintype ι] (q r : ι → ℝ) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hsq : ∑ i, q i = 1) (hsr : ∑ i, r i = 1) :
    0 ≤ ∑ i, q i * Real.log (q i / r i) := by
  have h : ∀ i, q i * Real.log (r i / q i) ≤ r i - q i := fun i => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hr i) (hq i))
    calc q i * Real.log (r i / q i) ≤ q i * (r i / q i - 1) :=
          mul_le_mul_of_nonneg_left h1 (hq i).le
      _ = r i - q i := by have := (hq i).ne'; field_simp <;> ring
  have h2 : ∀ i, q i * Real.log (q i / r i) = -(q i * Real.log (r i / q i)) := fun i => by
    rw [Real.log_div (hq i).ne' (hr i).ne', Real.log_div (hr i).ne' (hq i).ne']; ring
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_sub_distrib, hsq, hsr] at hs
  simp only [h2, Finset.sum_neg_distrib]
  linarith

/-- Finite Jensen inequality for `log`. -/
lemma jensen_log {ι : Type*} [Fintype ι] (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsa : ∑ i, a i = 1) (hx : ∀ i, 0 < x i) :
    ∑ i, a i * Real.log (x i) ≤ Real.log (∑ i, a i * x i) := by
  have hS : 0 < ∑ i, a i * x i := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < a i := by
      by_contra h
      push_neg at h
      have : ∑ i, a i ≤ 0 := Finset.sum_nonpos h
      linarith
    exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j) (hx j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hx i)⟩
  set S := ∑ i, a i * x i with hSdef
  have h : ∀ i, a i * Real.log (x i) ≤ a i * Real.log S + a i * x i / S - a i := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hx i) hS)
    rw [Real.log_div (hx i).ne' hS.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (ha i)
    have e1 : a i * (x i / S - 1) = a i * x i / S - a i := by ring
    have e2 : a i * (Real.log (x i) - Real.log S) = a i * Real.log (x i) - a i * Real.log S := by
      ring
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← hSdef, hsa, div_self hS.ne'] at hs
  linarith

lemma univ_nonempty_of_sum_eq_one {ι : Type*} [Fintype ι] (q : ι → ℝ) (h : ∑ i, q i = 1) :
    (Finset.univ : Finset ι).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.sum_empty] at h
  exact zero_ne_one h

/-! ## R1 -/

lemma cavi_core {m n : ℕ} (p : Fin m → Fin n → ℝ) (q₁ : Fin m → ℝ) (r : Fin n → ℝ)
    (u : Fin m → ℝ) (Z : ℝ) (qStar : Fin m → ℝ)
    (hp : ∀ i j, 0 < p i j) (hq : ∀ i, 0 < q₁ i) (hq1 : ∑ i, q₁ i = 1)
    (hr : ∀ j, 0 < r j) (hr1 : ∑ j, r j = 1)
    (hu : ∀ i, u i = Real.exp (∑ j, r j * Real.log (p i j))) (hZ : Z = ∑ i, u i)
    (hqS : ∀ i, qStar i = u i / Z) :
    ∑ i, ∑ j, (qStar i * r j) * Real.log ((qStar i * r j) / p i j) ≤
      ∑ i, ∑ j, (q₁ i * r j) * Real.log ((q₁ i * r j) / p i j) := by
  have hne := univ_nonempty_of_sum_eq_one q₁ hq1
  have hupos : ∀ i, 0 < u i := fun i => by rw [hu]; exact Real.exp_pos _
  have hZpos : 0 < Z := by rw [hZ]; exact Finset.sum_pos (fun i _ => hupos i) hne
  have hqSpos : ∀ i, 0 < qStar i := fun i => by rw [hqS]; exact div_pos (hupos i) hZpos
  have hqSsum : ∑ i, qStar i = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hqS i), ← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hlogS : ∀ i, Real.log (qStar i) = (∑ j, r j * Real.log (p i j)) - Real.log Z := by
    intro i
    rw [hqS, Real.log_div (hupos i).ne' hZpos.ne', hu, Real.log_exp]
  set R := ∑ j, r j * Real.log (r j) with hR
  have key : ∀ q : Fin m → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 →
      ∑ i, ∑ j, (q i * r j) * Real.log ((q i * r j) / p i j) =
        ∑ i, q i * Real.log (q i / qStar i) + R - Real.log Z := by
    intro q hqp hqs
    have per : ∀ i j, (q i * r j) * Real.log ((q i * r j) / p i j) =
        q i * Real.log (q i) * r j + q i * (r j * Real.log (r j)) -
          q i * (r j * Real.log (p i j)) := by
      intro i j
      rw [Real.log_div (mul_pos (hqp i) (hr j)).ne' (hp i j).ne',
        Real.log_mul (hqp i).ne' (hr j).ne']
      ring
    have inner : ∀ i, ∑ j, (q i * r j) * Real.log ((q i * r j) / p i j) =
        q i * Real.log (q i / qStar i) + q i * R - q i * Real.log Z := by
      intro i
      rw [Finset.sum_congr rfl (fun j _ => per i j), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hr1,
        Real.log_div (hqp i).ne' (hqSpos i).ne', hlogS, ← hR]
      ring
    rw [Finset.sum_congr rfl (fun i _ => inner i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hqs]
    ring
  rw [key qStar hqSpos hqSsum, key q₁ hq hq1]
  have h0 : ∑ i, qStar i * Real.log (qStar i / qStar i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (hqSpos i).ne', Real.log_one, mul_zero]
  have hg := gibbs q₁ qStar hq hqSpos hq1 hqSsum
  linarith

theorem mean_field_cavi_coordinate_optimal :
    Phase3VariationalSpec.MeanFieldCaviCoordinateOptimalProp := by
  unfold Phase3VariationalSpec.MeanFieldCaviCoordinateOptimalProp
  intro m n p q₁ r hp hq hq1 hr hr1 u Z qStar
  exact cavi_core p q₁ r u Z qStar hp hq hq1 hr hr1 (fun _ => rfl) rfl (fun _ => rfl)

/-! ## R2 -/

lemma tempered_core {n : ℕ} (π₀ L q : Fin n → ℝ) (β : ℝ) (unnorm : Fin n → ℝ) (Z : ℝ)
    (pβ : Fin n → ℝ) (elbo : ℝ)
    (hπ : ∀ i, 0 < π₀ i) (hL : ∀ i, 0 < L i) (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1)
    (hun : ∀ i, unnorm i = π₀ i * Real.exp (β * Real.log (L i))) (hZ : Z = ∑ i, unnorm i)
    (hp : ∀ i, pβ i = unnorm i / Z)
    (helbo : elbo = ∑ i, q i * (Real.log (π₀ i) + β * Real.log (L i) - Real.log (q i))) :
    (elbo = Real.log Z - ∑ i, q i * Real.log (q i / pβ i)) ∧ (elbo ≤ Real.log Z) := by
  have hne := univ_nonempty_of_sum_eq_one q hq1
  have hunpos : ∀ i, 0 < unnorm i := fun i => by
    rw [hun]; exact mul_pos (hπ i) (Real.exp_pos _)
  have hZpos : 0 < Z := by rw [hZ]; exact Finset.sum_pos (fun i _ => hunpos i) hne
  have hppos : ∀ i, 0 < pβ i := fun i => by rw [hp]; exact div_pos (hunpos i) hZpos
  have hpsum : ∑ i, pβ i = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hp i), ← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hlogp : ∀ i, Real.log (pβ i) = Real.log (π₀ i) + β * Real.log (L i) - Real.log Z := by
    intro i
    rw [hp, Real.log_div (hunpos i).ne' hZpos.ne', hun,
      Real.log_mul (hπ i).ne' (Real.exp_pos _).ne', Real.log_exp]
  have per : ∀ i, q i * Real.log (q i / pβ i) =
      -(q i * (Real.log (π₀ i) + β * Real.log (L i) - Real.log (q i))) + q i * Real.log Z := by
    intro i
    rw [Real.log_div (hq i).ne' (hppos i).ne', hlogp]
    ring
  have h1 : elbo = Real.log Z - ∑ i, q i * Real.log (q i / pβ i) := by
    rw [helbo, Finset.sum_congr rfl (fun i _ => per i), Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, hq1]
    ring
  refine ⟨h1, ?_⟩
  have hg := gibbs q pβ hq hppos hq1 hpsum
  linarith

theorem tempered_elbo_identity_and_bound :
    Phase3VariationalSpec.TemperedElboIdentityAndBoundProp := by
  unfold Phase3VariationalSpec.TemperedElboIdentityAndBoundProp
  intro n π₀ L q β hπ hL hq hq1 unnorm Z pβ elbo
  exact tempered_core π₀ L q β unnorm Z pβ elbo hπ hL hq hq1 (fun _ => rfl) rfl (fun _ => rfl) rfl

/-! ## R3 -/

theorem iwelbo_two_sample_tightening :
    Phase3VariationalSpec.IwelboTwoSampleTighteningProp := by
  unfold Phase3VariationalSpec.IwelboTwoSampleTighteningProp
  intro n p w hp hp1 hw
  have pair : ∀ f : Fin n → ℝ,
      ∑ i, ∑ j, p i * p j * ((f i + f j) / 2) = ∑ i, p i * f i := by
    intro f
    have e : ∀ i j, p i * p j * ((f i + f j) / 2) =
        (p i * f i) * p j / 2 + p i * (p j * f j) / 2 := by intros; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
      hp1, mul_one, one_mul]
    ring
  constructor
  · have amgm : ∀ i j, (Real.log (w i) + Real.log (w j)) / 2 ≤
        Real.log ((w i + w j) / 2) := by
      intro i j
      have h1 : Real.log (w i * w j) ≤ Real.log (((w i + w j) / 2) ^ 2) :=
        Real.log_le_log (mul_pos (hw i) (hw j)) (by nlinarith [sq_nonneg (w i - w j)])
      rw [Real.log_mul (hw i).ne' (hw j).ne', Real.log_pow] at h1
      push_cast at h1
      linarith
    calc ∑ i, p i * Real.log (w i)
        = ∑ i, ∑ j, p i * p j * ((Real.log (w i) + Real.log (w j)) / 2) :=
          (pair (fun i => Real.log (w i))).symm
      _ ≤ ∑ i, ∑ j, p i * p j * Real.log ((w i + w j) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (amgm i j) (mul_nonneg (hp i) (hp j))
  · have hsum : ∑ x : Fin n × Fin n, p x.1 * p x.2 = 1 := by
      simp only [Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum, hp1, one_mul]
    have J := jensen_log (ι := Fin n × Fin n) (fun x => p x.1 * p x.2)
      (fun x => (w x.1 + w x.2) / 2) (fun x => mul_nonneg (hp x.1) (hp x.2)) hsum
      (fun x => by have := hw x.1; have := hw x.2; positivity)
    beta_reduce at J
    simp only [Fintype.sum_prod_type] at J
    rw [pair w] at J
    exact J

/-! ## R4 -/

lemma mixture_core {n : ℕ} (p₁ p₂ q m : Fin n → ℝ) (js : ℝ)
    (h₁ : ∀ i, 0 < p₁ i) (h₂ : ∀ i, 0 < p₂ i) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, m i = (1 / 2) * p₁ i + (1 / 2) * p₂ i)
    (hjs : js = (1 / 2) * (∑ i, p₁ i * Real.log (p₁ i / m i)) +
        (1 / 2) * (∑ i, p₂ i * Real.log (p₂ i / m i))) :
    ∑ i, m i * Real.log (m i / q i) =
      (1 / 2) * (∑ i, p₁ i * Real.log (p₁ i / q i)) +
        (1 / 2) * (∑ i, p₂ i * Real.log (p₂ i / q i)) - js := by
  have hmpos : ∀ i, 0 < m i := fun i => by
    rw [hm]; have := h₁ i; have := h₂ i; positivity
  have e : ∀ i, m i * Real.log (m i / q i) =
      (1 / 2) * (p₁ i * Real.log (p₁ i / q i)) + (1 / 2) * (p₂ i * Real.log (p₂ i / q i)) -
        ((1 / 2) * (p₁ i * Real.log (p₁ i / m i)) +
          (1 / 2) * (p₂ i * Real.log (p₂ i / m i))) := by
    intro i
    rw [Real.log_div (hmpos i).ne' (hq i).ne', Real.log_div (h₁ i).ne' (hq i).ne',
      Real.log_div (h₂ i).ne' (hq i).ne', Real.log_div (h₁ i).ne' (hmpos i).ne',
      Real.log_div (h₂ i).ne' (hmpos i).ne', hm i]
    ring
  rw [hjs, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]

theorem mixture_forward_kl_js_decomposition :
    Phase3VariationalSpec.MixtureForwardKLJsDecompositionProp := by
  unfold Phase3VariationalSpec.MixtureForwardKLJsDecompositionProp
  intro n p₁ p₂ q h₁ h₂ hq m js
  exact mixture_core p₁ p₂ q m js h₁ h₂ hq (fun _ => rfl) rfl

/-! ## R5 -/

lemma chi2_core {n : ℕ} (p q : Fin n → ℝ) (chi2 : ℝ)
    (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hchi : chi2 = ∑ i, (p i - q i) ^ 2 / q i) :
    (0 ≤ chi2) ∧ (chi2 = 0 ↔ ∀ i, p i = q i) ∧
      (Real.log (∑ i, (p i) ^ 2 / q i) = Real.log (1 + chi2)) := by
  have hnn : ∀ i, 0 ≤ (p i - q i) ^ 2 / q i := fun i => div_nonneg (sq_nonneg _) (hq i).le
  refine ⟨?_, ?_, ?_⟩
  · rw [hchi]; exact Finset.sum_nonneg (fun i _ => hnn i)
  · rw [hchi, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)]
    constructor
    · intro h i
      have := h i (Finset.mem_univ _)
      rcases div_eq_zero_iff.mp this with h' | h'
      · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h')
      · exact absurd h' (hq i).ne'
    · intro h i _
      rw [h i, sub_self]
      simp
  · congr 1
    have per : ∀ i, (p i) ^ 2 / q i = (p i - q i) ^ 2 / q i + 2 * p i - q i := by
      intro i; have := (hq i).ne'; field_simp <;> ring
    rw [Finset.sum_congr rfl (fun i _ => per i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1, hq1, ← hchi]
    ring

theorem chi2_nonneg_zero_iff_and_renyi2 :
    Phase3VariationalSpec.Chi2NonnegZeroIffAndRenyi2Prop := by
  unfold Phase3VariationalSpec.Chi2NonnegZeroIffAndRenyi2Prop
  intro n p q _hp hq hp1 hq1 chi2
  exact chi2_core p q chi2 hq hp1 hq1 rfl

/-! ## R6 -/

lemma ot_core {ι : Type*} [Fintype ι] (c γ : ι → ℝ) (ε : ℝ) (Z : ℝ) (γS : ι → ℝ)
    (hε : 0 < ε) (hγ : ∀ x, 0 < γ x) (hγ1 : ∑ x, γ x = 1)
    (hZ : Z = ∑ x, Real.exp (-c x / ε)) (hγS : ∀ x, γS x = Real.exp (-c x / ε) / Z) :
    (∑ x, γS x * c x + ε * ∑ x, γS x * Real.log (γS x) = -ε * Real.log Z) ∧
    (-ε * Real.log Z ≤ ∑ x, γ x * c x + ε * ∑ x, γ x * Real.log (γ x)) := by
  have hne := univ_nonempty_of_sum_eq_one γ hγ1
  have hZpos : 0 < Z := by rw [hZ]; exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne
  have hSpos : ∀ x, 0 < γS x := fun x => by rw [hγS]; exact div_pos (Real.exp_pos _) hZpos
  have hSsum : ∑ x, γS x = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hγS i), ← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hlog : ∀ x, Real.log (γS x) = -c x / ε - Real.log Z := by
    intro x
    rw [hγS, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hεne := hε.ne'
  constructor
  · have e : ∀ x, γS x * c x + ε * (γS x * Real.log (γS x)) = γS x * (-ε * Real.log Z) := by
      intro x; rw [hlog]; field_simp <;> ring
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => e x),
      ← Finset.sum_mul, hSsum, one_mul]
  · have per : ∀ x, ε * (γ x * Real.log (γ x / γS x)) =
        γ x * c x + ε * (γ x * Real.log (γ x)) + γ x * (ε * Real.log Z) := by
      intro x
      rw [Real.log_div (hγ x).ne' (hSpos x).ne', hlog]
      field_simp <;> ring
    have key : ε * ∑ x, γ x * Real.log (γ x / γS x) =
        ∑ x, γ x * c x + ε * ∑ x, γ x * Real.log (γ x) + ε * Real.log Z := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun x _ => per x), Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hγ1, one_mul, ← Finset.mul_sum]
    have hg := mul_nonneg hε.le (gibbs γ γS hγ hSpos hγ1 hSsum)
    linarith

theorem entropic_ot_gibbs_optimal :
    Phase3VariationalSpec.EntropicOtGibbsOptimalProp := by
  unfold Phase3VariationalSpec.EntropicOtGibbsOptimalProp
  intro m n c γ ε hε hγ hγ1 Z γStar
  have hZ : Z = ∑ x : Fin m × Fin n, Real.exp (-c x.1 x.2 / ε) := by
    simp only [Z, Fintype.sum_prod_type]
  obtain ⟨h1, h2⟩ := ot_core (fun x : Fin m × Fin n => c x.1 x.2) (fun x => γ x.1 x.2) ε Z
    (fun x => γStar x.1 x.2) hε (fun x => hγ x.1 x.2)
    (by simp only [Fintype.sum_prod_type]; exact hγ1) hZ (fun _ => rfl)
  beta_reduce at h1 h2
  simp only [Fintype.sum_prod_type] at h1 h2
  exact ⟨h1, h2⟩

/-! ## R7 -/

theorem natural_gradient_reparam_invariance_1d :
    Phase3VariationalSpec.NaturalGradientReparamInvariance1DProp := by
  unfold Phase3VariationalSpec.NaturalGradientReparamInvariance1DProp
  intro Iθ dLθ g' hI hg Iφ dLφ
  have hsq : 0 < g' ^ 2 := lt_of_le_of_ne (sq_nonneg g') (Ne.symm (pow_ne_zero 2 hg))
  refine ⟨mul_pos hI hsq, ?_⟩
  show g' * (dLθ * g' / (Iθ * g' ^ 2)) = dLθ / Iθ
  have := hI.ne'
  field_simp <;> ring

/-! ## R8 -/

theorem laplace_evidence_gaussian_1d :
    Phase3VariationalSpec.LaplaceEvidenceGaussian1DProp := by
  unfold Phase3VariationalSpec.LaplaceEvidenceGaussian1DProp
  intro ℓ₀ μ τ hτ
  have h : (fun x : ℝ => Real.exp (ℓ₀ - (τ / 2) * (x - μ) ^ 2)) =
      fun x => Real.exp ℓ₀ * Real.exp (-(τ / 2) * (x - μ) ^ 2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h, integral_const_mul]
  have h2 := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => Real.exp (-(τ / 2) * x ^ 2)) μ
  beta_reduce at h2
  rw [h2, integral_gaussian]
  have hτ' := hτ.ne'
  rw [show Real.pi / (τ / 2) = 2 * Real.pi / τ by field_simp <;> ring]

#print axioms mean_field_cavi_coordinate_optimal
#print axioms tempered_elbo_identity_and_bound
#print axioms iwelbo_two_sample_tightening
#print axioms mixture_forward_kl_js_decomposition
#print axioms chi2_nonneg_zero_iff_and_renyi2
#print axioms entropic_ot_gibbs_optimal
#print axioms natural_gradient_reparam_invariance_1d
#print axioms laplace_evidence_gaussian_1d

end CascadeVNext.Phase3Variational
