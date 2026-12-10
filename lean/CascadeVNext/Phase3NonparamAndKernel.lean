/-
  Cascade vNext — Phase 3 Wave 8 Batch W proofs (W1–W8).
-/

import CascadeVNext.Phase3NonparamAndKernelSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace CascadeVNext.Phase3NonparamAndKernel

open scoped BigOperators
open CascadeVNext.Phase3NonparamAndKernelSpec

theorem psd_kernel_cauchy_schwarz : PsdKernelCauchySchwarzProp := by
  intro α k _hsym hpsd x y
  have hxx : 0 ≤ k x x := by
    have := hpsd 1 0 x x
    nlinarith
  have hyy : 0 ≤ k y y := by
    have := hpsd 1 0 y y
    nlinarith
  refine ⟨hxx, ?_⟩
  have h1 := hpsd (k y y) (-k x y) x y
  have h2 := hpsd (-k x y) (k x x) x y
  rcases hyy.lt_or_eq with hy | hy
  · have : 0 ≤ k y y * (k x x * k y y - k x y ^ 2) := by nlinarith
    nlinarith [(mul_nonneg_iff_of_pos_left hy).mp this]
  · rcases hxx.lt_or_eq with hx | hx
    · have : 0 ≤ k x x * (k x x * k y y - k x y ^ 2) := by nlinarith
      nlinarith [(mul_nonneg_iff_of_pos_left hx).mp this]
    · have h3 := hpsd 1 (-k x y) x y
      rw [← hx, ← hy] at h3 ⊢
      nlinarith

theorem mmd_squared_nonneg_and_expansion : MmdSquaredNonnegAndExpansionProp := by
  intro n k p q hk hpsd
  refine ⟨hpsd (fun i => p i - q i), ?_⟩
  have hsym : ∑ i, ∑ j, q i * k i j * p j = ∑ i, ∑ j, p i * k i j * q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hk j i]; ring
  simp_rw [show ∀ i j, (p i - q i) * k i j * (p j - q j) =
      p i * k i j * p j - p i * k i j * q j - q i * k i j * p j + q i * k i j * q j
      from fun i j => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

theorem gaussian_rbf_kernel_properties : GaussianRbfKernelPropertiesProp := by
  intro ℓ x y hℓ k
  simp only [k]
  have hden : 0 < 2 * ℓ ^ 2 := by positivity
  have harg : -(x - y) ^ 2 / (2 * ℓ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le
  refine ⟨by rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring], by simp, ⟨Real.exp_pos _,
    Real.exp_le_one_iff.mpr harg⟩, ?_⟩
  rw [Real.exp_eq_one_iff]
  constructor
  · intro h
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · have : (x - y) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
    · linarith
  · intro h; subst h; simp

theorem kernel_psd_cone_and_feature_closure : KernelPsdConeAndFeatureClosureProp := by
  refine ⟨?_, ?_⟩
  · intro n k₁ k₂ a b v ha hb h1 h2
    simp_rw [show ∀ i j, v i * (a * k₁ i j + b * k₂ i j) * v j =
        a * (v i * k₁ i j * v j) + b * (v i * k₂ i j * v j) from fun i j => by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · intro n φ v
    have : ∑ i, ∑ j, v i * (φ i * φ j) * v j = (∑ i, v i * φ i) * (∑ j, v j * φ j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_self_nonneg _

theorem ksd_squared_nonneg_finite : KsdSquaredNonnegFiniteProp := by
  intro n k q s hk
  exact hk (fun i => q i * s i)

theorem empirical_cdf_monotone_bounds : EmpiricalCdfMonotoneBoundsProp := by
  intro n x hn ecdf
  simp only [ecdf]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun t => ⟨by positivity, ?_⟩, fun s t hst => ?_, fun t ht => ?_⟩
  · rw [div_le_one hnr]
    have := Finset.card_le_univ (Finset.univ.filter (fun i => x i ≤ t))
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  · have h : (Finset.univ.filter (fun i => x i ≤ s)).card ≤
        (Finset.univ.filter (fun i => x i ≤ t)).card :=
      Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        linarith)
    gcongr
  · rw [Finset.filter_true_of_mem (fun i _ => ht i), Finset.card_univ, Fintype.card_fin]
    exact div_self hnr.ne'

theorem kaplan_meier_survival_nelson_aalen_bound :
    KaplanMeierSurvivalNelsonAalenBoundProp := by
  intro h k hh S
  simp only [S]
  have hnn : ∀ t, 0 ≤ 1 - h t := fun t => by linarith [(hh t).2]
  refine ⟨⟨Finset.prod_nonneg fun t _ => hnn t,
    Finset.prod_le_one₀ (fun t _ => hnn t) (fun t _ => by linarith [(hh t).1])⟩, ?_, ?_⟩
  · rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun t _ => hnn t)
      (by linarith [(hh k).1])
  · calc ∏ t ∈ Finset.range k, (1 - h t)
        ≤ ∏ t ∈ Finset.range k, Real.exp (-h t) :=
          Finset.prod_le_prod₀ (fun t _ => hnn t)
            (fun t _ => by linarith [Real.add_one_le_exp (-h t)])
      _ = Real.exp (-(∑ t ∈ Finset.range k, h t)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem dirichlet_process_stick_breaking_sum : DirichletProcessStickBreakingSumProp := by
  intro v m hv w
  simp only [w]
  have hnn : ∀ j, 0 ≤ 1 - v j := fun j => by linarith [(hv j).2]
  have hid : ∀ m, (∑ k ∈ Finset.range m, v k * ∏ j ∈ Finset.range k, (1 - v j)) +
      (∏ k ∈ Finset.range m, (1 - v k)) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      linear_combination ih
  refine ⟨fun k => mul_nonneg (hv k).1 (Finset.prod_nonneg fun j _ => hnn j), hid m, ?_⟩
  linarith [hid m, Finset.prod_nonneg (s := Finset.range m) fun j _ => hnn j]

end CascadeVNext.Phase3NonparamAndKernel

#print axioms CascadeVNext.Phase3NonparamAndKernel.psd_kernel_cauchy_schwarz
#print axioms CascadeVNext.Phase3NonparamAndKernel.mmd_squared_nonneg_and_expansion
#print axioms CascadeVNext.Phase3NonparamAndKernel.gaussian_rbf_kernel_properties
#print axioms CascadeVNext.Phase3NonparamAndKernel.kernel_psd_cone_and_feature_closure
#print axioms CascadeVNext.Phase3NonparamAndKernel.ksd_squared_nonneg_finite
#print axioms CascadeVNext.Phase3NonparamAndKernel.empirical_cdf_monotone_bounds
#print axioms CascadeVNext.Phase3NonparamAndKernel.kaplan_meier_survival_nelson_aalen_bound
#print axioms CascadeVNext.Phase3NonparamAndKernel.dirichlet_process_stick_breaking_sum
