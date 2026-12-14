import Cascade.Specs.Milestone2Spec
import Cascade.Transforms.Pullback
import Cascade.Transforms.Normalization

/-!
# Slice 1: `∇ log q_0`, Leapfrog HMC, & Single- and Multi-Chart SMC Mutation

Proves all 7 Slice 1 targets of `Cascade.Milestone2Spec`:
* `gradLogQ0_eq`: exact Fréchet derivative of `z ↦ log q_0(z)`.
* `chartResp_valid`: Student-`t_3` chart responsibilities are strictly positive and sum to `1`.
* `leapfrog_volume_preserving`: `n`-step leapfrog is a `C¹` bijection with `|det DΦ_n| = 1`.
* `leapfrog_reversible`: `n`-step leapfrog is time-reversible under `R(q, p) = (q, -p)`.
* `hmc_mh_invariant`: general involutive, volume-preserving HMC MH invariance.
* `smc_single_chart_hmc_invariant`: single-chart tempered HMC invariance.
* `smc_multichart_aux_hmc_invariant`: multi-chart auxiliary-chart HMC invariance.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.Leapfrog

open Cascade

/-! ## Section 1: Exact Fréchet derivative `∇_z log q_0(z)` -/

section GradLogQ0

variable {d : ℕ}

/-- Coordinate projection `v ↦ v i` as a continuous linear functional. -/
private abbrev prj (i : Fin d) : Vec d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

/-- Linear functional `h ↦ ∑ i, v i * h i` corresponding to gradient vector `v : Vec d`. -/
private def gradCLM (v : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, (v i) • prj i

@[simp] private lemma gradCLM_apply (v h : Vec d) :
    gradCLM v h = ∑ i : Fin d, v i * h i := by
  simp [gradCLM, prj, smul_eq_mul]

private lemma gradCLM_add (u v : Vec d) : gradCLM (u + v) = gradCLM u + gradCLM v := by
  ext h
  simp only [gradCLM_apply, FunLike.coe_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma gradCLM_smul (c : ℝ) (v : Vec d) : gradCLM (c • v) = c • gradCLM v := by
  ext h
  simp only [gradCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]

private lemma gradCLM_sum {ι : Type*} (s : Finset ι) (f : ι → Vec d) :
    gradCLM (∑ k ∈ s, f k) = ∑ k ∈ s, gradCLM (f k) := by
  ext h
  simp only [gradCLM_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma gradCLM_comp_toLin' (A : Matrix (Fin d) (Fin d) ℝ) (g : Vec d) :
    (gradCLM g).comp (Matrix.toLin' A).toContinuousLinearMap = gradCLM (Aᵀ *ᵥ g) := by
  ext h
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, gradCLM_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hasFDerivAt_sqn (ε : Vec d) :
    HasFDerivAt (sqn : Vec d → ℝ) (gradCLM (fun i => 2 * ε i)) ε := by
  unfold sqn
  have hterm : ∀ i : Fin d, HasFDerivAt (fun x : Vec d => x i ^ 2) ((2 * ε i) • prj i) ε := by
    intro i
    have h1 : HasFDerivAt (fun x : Vec d => x i) (prj i) ε := hasFDerivAt_apply (𝕜 := ℝ) i ε
    simpa [mul_comm, pow_one, mul_smul] using h1.pow 2
  simpa [gradCLM] using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i

private lemma hasFDerivAt_gaussStd (ε : Vec d) :
    HasFDerivAt (gaussStd d) (gradCLM (fun i => -(gaussStd d ε) * ε i)) ε := by
  have h1 : HasFDerivAt (fun x : Vec d => -0.5 * sqn x)
      ((-0.5 : ℝ) • gradCLM (fun i => 2 * ε i)) ε :=
    (hasFDerivAt_sqn ε).const_mul (-0.5)
  have h2 : HasFDerivAt (gaussStd d)
      ((2 * π) ^ (-(d : ℝ) / 2) • (Real.exp (-0.5 * sqn ε) •
        ((-0.5 : ℝ) • gradCLM (fun i => 2 * ε i)))) ε :=
    (h1.exp).const_mul ((2 * π) ^ (-(d : ℝ) / 2))
  have hderiv :
      (2 * π) ^ (-(d : ℝ) / 2) • (Real.exp (-0.5 * sqn ε) •
        ((-0.5 : ℝ) • gradCLM (fun i => 2 * ε i))) =
      gradCLM (fun i => -(gaussStd d ε) * ε i) := by
    ext h
    simp only [gaussStd, gradCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rwa [hderiv] at h2

private lemma hasFDerivAt_studentT {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (ε : Vec d) :
    HasFDerivAt (studentT d ν s)
      (gradCLM (fun i => -(studentT d ν s ε) * ((ν + (d : ℝ)) / (ν * s ^ 2 + sqn ε)) * ε i)) ε := by
  set c : ℝ := Real.Gamma ((ν + d) / 2) / (Real.Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * s ^ d)
  set β : ℝ := ν * s ^ 2
  set p : ℝ := -(ν + d) / 2
  have hβ : 0 < β := by positivity
  have hu_pos : 0 < 1 + sqn ε / β := by
    have := Normalization.sqn_nonneg ε
    positivity
  have hβq_pos : 0 < β + sqn ε := by
    have := Normalization.sqn_nonneg ε
    positivity
  have hu : HasFDerivAt (fun x : Vec d => 1 + sqn x / β)
      (β⁻¹ • gradCLM (fun i => 2 * ε i)) ε := by
    have hdiv : HasFDerivAt (fun x : Vec d => sqn x / β) (β⁻¹ • gradCLM (fun i => 2 * ε i)) ε := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_sqn ε).const_mul β⁻¹
    simpa using hdiv.const_add (1 : ℝ)
  have hrpow : HasDerivAt (fun t : ℝ => t ^ p) (p * (1 + sqn ε / β) ^ (p - 1)) (1 + sqn ε / β) :=
    Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
  have hcomp : HasFDerivAt (studentT d ν s)
      (c • ((p * (1 + sqn ε / β) ^ (p - 1)) • (β⁻¹ • gradCLM (fun i => 2 * ε i)))) ε := by
    have hfun : studentT d ν s = fun x => c * (1 + sqn x / β) ^ p := rfl
    rw [hfun]
    exact (hrpow.comp_hasFDerivAt ε hu).const_mul c
  have hpow_eq : (1 + sqn ε / β) ^ (p - 1) = (1 + sqn ε / β) ^ p / (1 + sqn ε / β) := by
    rw [Real.rpow_sub hu_pos, Real.rpow_one]
  have hderiv :
      c • ((p * (1 + sqn ε / β) ^ (p - 1)) • (β⁻¹ • gradCLM (fun i => 2 * ε i))) =
      gradCLM (fun i => -(studentT d ν s ε) * ((ν + (d : ℝ)) / (ν * s ^ 2 + sqn ε)) * ε i) := by
    ext h
    simp only [studentT, c, β, p, gradCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, hpow_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 1 + sqn ε / (ν * s ^ 2) = (ν * s ^ 2 + sqn ε) / (ν * s ^ 2) := by
      field_simp
    rw [h1]
    have hne1 : ν * s ^ 2 ≠ 0 := hβ.ne'
    have hne2 : ν * s ^ 2 + sqn ε ≠ 0 := hβq_pos.ne'
    field_simp
  rwa [hderiv] at hcomp

private lemma hasDerivAt_cauchy1 (t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 / (π * 2 * (1 + (x / 2) ^ 2)))
      (-(2 * t / (4 + t ^ 2)) * (1 / (π * 2 * (1 + (t / 2) ^ 2)))) t := by
  have hdenom_pos : 0 < π * 2 * (1 + (t / 2) ^ 2) := by positivity
  have h4_pos : 0 < 4 + t ^ 2 := by positivity
  have hinner : HasDerivAt (fun x : ℝ => 1 + (x / 2) ^ 2) (t / 2) t := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => (x / 2) ^ 2) (2 * (t / 2) ^ 1 * (1 / 2)) t := h1.pow 2
    convert h2.const_add (1 : ℝ) using 1
    ring
  have hmul : HasDerivAt (fun x : ℝ => π * 2 * (1 + (x / 2) ^ 2)) (π * 2 * (t / 2)) t :=
    hinner.const_mul (π * 2)
  have hinv := hmul.inv hdenom_pos.ne'
  have heq : (fun x : ℝ => 1 / (π * 2 * (1 + (x / 2) ^ 2))) =
      fun x => (π * 2 * (1 + (x / 2) ^ 2))⁻¹ := by
    funext x; rw [one_div]
  rw [heq]
  convert hinv using 1
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1t : 1 + (t / 2) ^ 2 ≠ 0 := by positivity
  have h4t : 4 + t ^ 2 ≠ 0 := h4_pos.ne'
  field_simp
  ring

private lemma hasFDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Vec d → ℝ) (f' : ι → Vec d →L[ℝ] ℝ) (ε : Vec d)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) ε) :
    HasFDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j ε) • f' i) ε := by
  induction s using Finset.induction with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) ε
  | insert a s ha ih =>
    have hfa : HasFDerivAt (f a) (f' a) ε := hf a (Finset.mem_insert_self a s)
    have hfs : HasFDerivAt (fun x => ∏ i ∈ s, f i x)
        (∑ i ∈ s, (∏ j ∈ s.erase i, f j ε) • f' i) ε :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := hfa.mul hfs
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [hfun]
    have hderiv :
        f a ε • (∑ i ∈ s, (∏ j ∈ s.erase i, f j ε) • f' i) + (∏ i ∈ s, f i ε) • f' a =
        ∑ i ∈ insert a s, (∏ j ∈ (insert a s).erase i, f j ε) • f' i := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_smul]
    rwa [hderiv] at hprod

private lemma hasFDerivAt_cauchyProd2 (ε : Vec d) :
    HasFDerivAt (cauchyProd d 2)
      (gradCLM (fun j => -(2 * cauchyProd d 2 ε * ε j / (4 + ε j ^ 2)))) ε := by
  let g : Fin d → Vec d → ℝ := fun j x => 1 / (π * 2 * (1 + (x j / 2) ^ 2))
  let g' : Fin d → Vec d →L[ℝ] ℝ :=
    fun j => (-(2 * ε j / (4 + ε j ^ 2)) * g j ε) • prj j
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (g j) (g' j) ε := by
    intro j _
    have hc := (hasDerivAt_cauchy1 (ε j)).comp_hasFDerivAt ε (hasFDerivAt_apply (𝕜 := ℝ) j ε)
    exact hc
  have hprod : HasFDerivAt (cauchyProd d 2)
      (∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, g i ε) • g' j) ε :=
    hasFDerivAt_finset_prod Finset.univ g g' ε hg
  have hderiv :
      ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, g i ε) • g' j =
      gradCLM (fun j => -(2 * cauchyProd d 2 ε * ε j / (4 + ε j ^ 2))) := by
    ext h
    simp only [gradCLM_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, g', prj, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (∏ i ∈ Finset.univ.erase j, g i ε) * g j ε = cauchyProd d 2 ε := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i => g i ε) (Finset.mem_univ j)]
      rfl
    calc
      (∏ i ∈ Finset.univ.erase j, g i ε) * (-(2 * ε j / (4 + ε j ^ 2)) * g j ε * h j)
          = -(2 * ((∏ i ∈ Finset.univ.erase j, g i ε) * g j ε) * ε j / (4 + ε j ^ 2)) * h j := by
              ring
      _ = -(2 * cauchyProd d 2 ε * ε j / (4 + ε j ^ 2)) * h j := by rw [hmul]
  rwa [hderiv] at hprod

private lemma hasFDerivAt_comp5 (ε : Vec d) :
    HasFDerivAt (comp5 d)
      (gradCLM (fun j =>
        (-(0.50 * gaussStd d ε)
         - (0.25 * studentT d 7 1.15 ε) * ((7 + (d : ℝ)) / (7 * 1.15 ^ 2 + sqn ε))
         - (0.15 * studentT d 3 1.5 ε) * ((3 + (d : ℝ)) / (3 * 1.5 ^ 2 + sqn ε))
         - (0.05 * studentT d 1 2 ε) * ((1 + (d : ℝ)) / (1 * 2 ^ 2 + sqn ε))) * ε j
        - 2 * (0.05 * cauchyProd d 2 ε) * ε j / (4 + ε j ^ 2))) ε := by
  have h0 := (hasFDerivAt_gaussStd ε).const_mul (0.50 : ℝ)
  have h1 := (hasFDerivAt_studentT (ν := 7) (s := 1.15) (by norm_num) (by norm_num) ε).const_mul (0.25 : ℝ)
  have h2 := (hasFDerivAt_studentT (ν := 3) (s := 1.5) (by norm_num) (by norm_num) ε).const_mul (0.15 : ℝ)
  have h3 := (hasFDerivAt_studentT (ν := 1) (s := 2) (by norm_num) (by norm_num) ε).const_mul (0.05 : ℝ)
  have h4 := (hasFDerivAt_cauchyProd2 ε).const_mul (0.05 : ℝ)
  have hsum : HasFDerivAt (comp5 d) _ ε := (((h0.add h1).add h2).add h3).add h4
  have hderiv :
      ((((0.50 : ℝ) • gradCLM (fun i => -(gaussStd d ε) * ε i) +
         (0.25 : ℝ) • gradCLM (fun i => -(studentT d 7 1.15 ε) * ((7 + (d : ℝ)) / (7 * 1.15 ^ 2 + sqn ε)) * ε i)) +
        (0.15 : ℝ) • gradCLM (fun i => -(studentT d 3 1.5 ε) * ((3 + (d : ℝ)) / (3 * 1.5 ^ 2 + sqn ε)) * ε i)) +
       (0.05 : ℝ) • gradCLM (fun i => -(studentT d 1 2 ε) * ((1 + (d : ℝ)) / (1 * 2 ^ 2 + sqn ε)) * ε i)) +
      (0.05 : ℝ) • gradCLM (fun j => -(2 * cauchyProd d 2 ε * ε j / (4 + ε j ^ 2))) =
      gradCLM (fun j =>
        (-(0.50 * gaussStd d ε)
         - (0.25 * studentT d 7 1.15 ε) * ((7 + (d : ℝ)) / (7 * 1.15 ^ 2 + sqn ε))
         - (0.15 * studentT d 3 1.5 ε) * ((3 + (d : ℝ)) / (3 * 1.5 ^ 2 + sqn ε))
         - (0.05 * studentT d 1 2 ε) * ((1 + (d : ℝ)) / (1 * 2 ^ 2 + sqn ε))) * ε j
        - 2 * (0.05 * cauchyProd d 2 ε) * ε j / (4 + ε j ^ 2)) := by
    ext h
    simp only [gradCLM_apply, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [hderiv] at hsum

private lemma hasFDerivAt_chartEps (ch : Chart d) (z : Vec d) :
    HasFDerivAt ch.eps (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap z := by
  have heq : ch.eps = fun x => (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap (x - ch.center) := by
    funext x; simp [Chart.eps, Matrix.toLin'_apply]
  rw [heq]
  simpa using ((Matrix.toLin' ch.L⁻¹).toContinuousLinearMap.hasFDerivAt).comp z
    ((hasFDerivAt_id z).sub_const ch.center)

/-- S1.1: `gradLogQ0` is the exact Fréchet derivative of `z ↦ log q_0(z)`. -/
theorem gradLogQ0_eq : Cascade.Milestone2Spec.gradLogQ0_eq := by
  intro d K charts hv z
  have hq0_pos : 0 < q0 charts z := (Normalization.q0_density d K charts hv).2.1 z
  have hq0_ne : q0 charts z ≠ 0 := hq0_pos.ne'
  let pref : Fin K → ℝ := fun k => (charts k).weight * |(charts k).L.det|⁻¹
  let g_eps_raw : Fin K → Vec d := fun k j =>
    let ε := (charts k).eps z
    let q := sqn ε
    (-(0.50 * gaussStd d ε)
     - (0.25 * studentT d 7 1.15 ε) * ((7 + (d : ℝ)) / (7 * 1.15 ^ 2 + q))
     - (0.15 * studentT d 3 1.5 ε) * ((3 + (d : ℝ)) / (3 * 1.5 ^ 2 + q))
     - (0.05 * studentT d 1 2 ε) * ((1 + (d : ℝ)) / (1 * 2 ^ 2 + q))) * ε j
    - 2 * (0.05 * cauchyProd d 2 ε) * ε j / (4 + ε j ^ 2)
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun x => pref k * comp5 d ((charts k).eps x))
        (gradCLM (pref k • ((charts k).L⁻¹ᵀ *ᵥ g_eps_raw k))) z := by
    intro k
    have hc := (hasFDerivAt_comp5 ((charts k).eps z)).comp z (hasFDerivAt_chartEps (charts k) z)
    rw [gradCLM_comp_toLin'] at hc
    have hcm := hc.const_mul (pref k)
    rw [← gradCLM_smul] at hcm
    exact hcm
  have hq0_deriv : HasFDerivAt (q0 charts)
      (gradCLM (∑ k : Fin K, pref k • ((charts k).L⁻¹ᵀ *ᵥ g_eps_raw k))) z := by
    have hfun : q0 charts = fun x => ∑ k : Fin K, pref k * comp5 d ((charts k).eps x) := by
      funext x; rfl
    rw [hfun, gradCLM_sum]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
  have hlog := hq0_deriv.log hq0_ne
  change HasFDerivAt (fun x => Real.log (q0 charts x)) (gradCLM (gradLogQ0 charts z)) z
  have hderiv :
      (q0 charts z)⁻¹ • gradCLM (∑ k : Fin K, pref k • ((charts k).L⁻¹ᵀ *ᵥ g_eps_raw k)) =
      gradCLM (gradLogQ0 charts z) := by
    rw [← gradCLM_smul]
    congr 1
    funext i
    simp only [gradLogQ0, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum,
      Matrix.mulVec, dotProduct, pref, g_eps_raw]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [hderiv] at hlog

end GradLogQ0

/-! ## Section 2: Student-`t_3` chart responsibilities -/

section ChartResp

variable {d K : ℕ}

theorem chartRespRaw_pos (charts : Fin K → Chart d) (hv : MixtureValid charts)
    (k : Fin K) (z : Vec d) : 0 < chartRespRaw charts k z := by
  unfold chartRespRaw
  have hw := hv.weight_pos k
  have hdet : 0 < |(charts k).L.det|⁻¹ := inv_pos.mpr (abs_pos.mpr (hv.det_ne k))
  have hbase : 0 < 1 + sqn ((charts k).eps z) / 3 := by
    have := Normalization.sqn_nonneg ((charts k).eps z)
    positivity
  have hrpow : 0 < (1 + sqn ((charts k).eps z) / 3) ^ (-((d : ℝ) + 3) / 2) :=
    Real.rpow_pos_of_pos hbase _
  positivity

theorem chartRespRaw_sum_pos (charts : Fin K → Chart d) (hv : MixtureValid charts) (z : Vec d) :
    0 < ∑ j : Fin K, chartRespRaw charts j z := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (hv.weight_sum ▸ one_ne_zero)
  exact Finset.sum_pos (fun k _ => chartRespRaw_pos charts hv k z) hne

theorem continuous_chartRespRaw (charts : Fin K → Chart d) (k : Fin K) :
    Continuous (chartRespRaw charts k) := by
  unfold chartRespRaw
  have hsq : Continuous (fun z : Vec d => sqn ((charts k).eps z)) :=
    (Normalization.continuous_sqn d).comp (Normalization.continuous_eps (charts k))
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun z => Or.inl ?_)
  have := Normalization.sqn_nonneg ((charts k).eps z)
  positivity

theorem continuous_chartResp (charts : Fin K → Chart d) (hv : MixtureValid charts) (k : Fin K) :
    Continuous (chartResp charts k) := by
  unfold chartResp
  refine (continuous_chartRespRaw charts k).div
    (continuous_finsetSum _ fun j _ => continuous_chartRespRaw charts j)
    fun z => (chartRespRaw_sum_pos charts hv z).ne'

/-- S1.2: Student-`t_3` chart responsibilities are strictly positive and sum to `1`. -/
theorem chartResp_valid : Cascade.Milestone2Spec.chartResp_valid := by
  intro d K charts hv z
  have hsum := chartRespRaw_sum_pos charts hv z
  refine ⟨fun k => div_pos (chartRespRaw_pos charts hv k z) hsum, ?_⟩
  unfold chartResp
  rw [← Finset.sum_div, div_self hsum.ne']

end ChartResp

/-! ## Section 3: Block linear maps and determinants on `Vec d × Vec d` -/

section BlockCLM

variable {d : ℕ}

/-- Linear equivalence `Vec d × Vec d ≃ₗ[ℝ] (Fin d ⊕ Fin d → ℝ)`. -/
private def prodEquivSum : (Vec d × Vec d) ≃ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun qp := Sum.elim qp.1 qp.2
  invFun v := (fun i => v (Sum.inl i), fun i => v (Sum.inr i))
  map_add' x y := by funext s; cases s <;> rfl
  map_smul' c x := by funext s; cases s <;> rfl
  left_inv qp := by cases qp; rfl
  right_inv v := by funext s; cases s <;> rfl

/-- Block continuous linear map `(q, p) ↦ (A q + B p, C q + D p)` on `Vec d × Vec d`. -/
private def blockCLM (A B C D : Vec d →L[ℝ] Vec d) : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) :=
  (A.comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) +
    B.comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))).prod
  (C.comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) +
    D.comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)))

@[simp] private lemma blockCLM_apply (A B C D : Vec d →L[ℝ] Vec d) (qp : Vec d × Vec d) :
    blockCLM A B C D qp = (A qp.1 + B qp.2, C qp.1 + D qp.2) := rfl

private lemma toMatrix'_conj_blockCLM (A B C D : Vec d →L[ℝ] Vec d) :
    LinearMap.toMatrix' (prodEquivSum.conj (blockCLM A B C D : (Vec d × Vec d) →ₗ[ℝ] (Vec d × Vec d))) =
      Matrix.fromBlocks
        (LinearMap.toMatrix' (A : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (B : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (C : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (D : Vec d →ₗ[ℝ] Vec d)) := by
  have hsingle : ∀ j : Fin d, (fun i : Fin d => if i = j then (1 : ℝ) else 0) = Pi.single j 1 := by
    intro j; funext i; simp [Pi.single_apply]
  have hzero : (fun _ : Fin d => (0 : ℝ)) = (0 : Vec d) := rfl
  ext s t
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      simp [LinearMap.toMatrix'_apply, prodEquivSum, blockCLM, Pi.single_apply, Sum.elim, hsingle, hzero]
    | inr j =>
      simp [LinearMap.toMatrix'_apply, prodEquivSum, blockCLM, Pi.single_apply, Sum.elim, hsingle, hzero]
  | inr i =>
    cases t with
    | inl j =>
      simp [LinearMap.toMatrix'_apply, prodEquivSum, blockCLM, Pi.single_apply, Sum.elim, hsingle, hzero]
    | inr j =>
      simp [LinearMap.toMatrix'_apply, prodEquivSum, blockCLM, Pi.single_apply, Sum.elim, hsingle, hzero]

private lemma blockCLM_det (A B C D : Vec d →L[ℝ] Vec d) :
    (blockCLM A B C D).det =
      (Matrix.fromBlocks
        (LinearMap.toMatrix' (A : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (B : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (C : Vec d →ₗ[ℝ] Vec d))
        (LinearMap.toMatrix' (D : Vec d →ₗ[ℝ] Vec d))).det := by
  change LinearMap.det (blockCLM A B C D : (Vec d × Vec d) →ₗ[ℝ] (Vec d × Vec d)) = _
  rw [← LinearMap.det_conj _ prodEquivSum, ← LinearMap.det_toMatrix']
  change (LinearMap.toMatrix' (prodEquivSum.conj (blockCLM A B C D : (Vec d × Vec d) →ₗ[ℝ] (Vec d × Vec d)))).det = _
  rw [toMatrix'_conj_blockCLM]

private lemma blockCLM_det_lower (C : Vec d →L[ℝ] Vec d) :
    (blockCLM (ContinuousLinearMap.id ℝ (Vec d)) 0 C (ContinuousLinearMap.id ℝ (Vec d))).det = 1 := by
  rw [blockCLM_det]
  have h0 : LinearMap.toMatrix' ((0 : Vec d →L[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d) = 0 := by
    ext i j; simp [LinearMap.toMatrix'_apply]
  have h1 : LinearMap.toMatrix' ((ContinuousLinearMap.id ℝ (Vec d)) : Vec d →ₗ[ℝ] Vec d) = 1 := by
    ext i j; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [h0, h1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma blockCLM_det_upper (B : Vec d →L[ℝ] Vec d) :
    (blockCLM (ContinuousLinearMap.id ℝ (Vec d)) B 0 (ContinuousLinearMap.id ℝ (Vec d))).det = 1 := by
  rw [blockCLM_det]
  have h0 : LinearMap.toMatrix' ((0 : Vec d →L[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d) = 0 := by
    ext i j; simp [LinearMap.toMatrix'_apply]
  have h1 : LinearMap.toMatrix' ((ContinuousLinearMap.id ℝ (Vec d)) : Vec d →ₗ[ℝ] Vec d) = 1 := by
    ext i j; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [h0, h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private lemma blockCLM_det_diag (A D : Vec d →L[ℝ] Vec d) :
    (blockCLM A 0 0 D).det = A.det * D.det := by
  rw [blockCLM_det]
  have h0 : LinearMap.toMatrix' ((0 : Vec d →L[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d) = 0 := by
    ext i j; simp [LinearMap.toMatrix'_apply]
  rw [h0, Matrix.det_fromBlocks_zero₁₂]
  simp only [ContinuousLinearMap.det, LinearMap.det_toMatrix']

private def momFlipCLM : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) :=
  blockCLM (ContinuousLinearMap.id ℝ (Vec d)) 0 0 (-ContinuousLinearMap.id ℝ (Vec d))

private lemma momFlip_eq_clm : (momFlip : Vec d × Vec d → Vec d × Vec d) = momFlipCLM := by
  funext qp; simp [momFlip, momFlipCLM]

private lemma momFlip_hasFDerivAt (qp : Vec d × Vec d) :
    HasFDerivAt (momFlip : Vec d × Vec d → Vec d × Vec d) momFlipCLM qp := by
  rw [momFlip_eq_clm]; exact momFlipCLM.hasFDerivAt

private lemma momFlip_contDiff : ContDiff ℝ 1 (momFlip : Vec d × Vec d → Vec d × Vec d) := by
  rw [momFlip_eq_clm]; exact momFlipCLM.contDiff

private lemma momFlip_det_abs (qp : Vec d × Vec d) :
    |(fderiv ℝ (momFlip : Vec d × Vec d → Vec d × Vec d) qp).det| = 1 := by
  rw [(momFlip_hasFDerivAt qp).fderiv, momFlipCLM, blockCLM_det_diag]
  have hid : (ContinuousLinearMap.id ℝ (Vec d)).det = 1 := by
    simp [ContinuousLinearMap.det]
  have hneg : (-ContinuousLinearMap.id ℝ (Vec d)).det = (-1 : ℝ) ^ Module.finrank ℝ (Vec d) := by
    change LinearMap.det (-(LinearMap.id : Vec d →ₗ[ℝ] Vec d)) = _
    rw [show -(LinearMap.id : Vec d →ₗ[ℝ] Vec d) = ((-1 : ℝ) • LinearMap.id) from
      (neg_one_smul ℝ LinearMap.id).symm, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hid, one_mul, hneg, abs_pow, abs_neg, abs_one, one_pow]

end BlockCLM

/-! ## Section 4: Leapfrog volume preservation and time-reversibility -/

section LeapfrogProps

variable {d : ℕ}

private lemma kickMap_comp (g : Vec d → Vec d) (s : Vec d) (h₁ h₂ : ℝ) (qp : Vec d × Vec d) :
    kickMap g s h₁ (kickMap g s h₂ qp) = kickMap g s (h₁ + h₂) qp := by
  ext i
  · simp [kickMap]
  · simp [kickMap]; ring

private lemma kickMap_zero (g : Vec d → Vec d) (s : Vec d) (qp : Vec d × Vec d) :
    kickMap g s 0 qp = qp := by
  ext i <;> simp [kickMap]

private lemma kickMap_bijective (g : Vec d → Vec d) (s : Vec d) (h : ℝ) :
    Function.Bijective (kickMap g s h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨kickMap g s (-h), fun qp => ?_, fun qp => ?_⟩
  · rw [kickMap_comp, neg_add_cancel, kickMap_zero]
  · rw [kickMap_comp, add_neg_cancel, kickMap_zero]

private lemma kickMap_contDiff {g : Vec d → Vec d} (hg : ContDiff ℝ 1 g) (s : Vec d) (h : ℝ) :
    ContDiff ℝ 1 (kickMap g s h) := by
  unfold kickMap
  refine contDiff_fst.prodMk (contDiff_pi.2 fun i => ?_)
  exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp contDiff_snd).add
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp (hg.comp contDiff_fst)))

private lemma kickMap_det {g : Vec d → Vec d} (hg : ContDiff ℝ 1 g) (s : Vec d) (h : ℝ)
    (qp : Vec d × Vec d) : (fderiv ℝ (kickMap g s h) qp).det = 1 := by
  let φ : Vec d → Vec d := fun q i => h * s i * g q i
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_pi.2 fun i => contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp hg)
  have hφ_d : HasFDerivAt φ (fderiv ℝ φ qp.1) qp.1 :=
    (hφ_cd.differentiable one_ne_zero qp.1).hasFDerivAt
  have hfst : HasFDerivAt (fun x : Vec d × Vec d => x.1)
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) qp :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := qp)
  have hsnd_id : HasFDerivAt (fun x : Vec d × Vec d => x.2)
      (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) qp :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := qp)
  have hsnd : HasFDerivAt (fun x : Vec d × Vec d => x.2 + φ x.1)
      (ContinuousLinearMap.snd ℝ (Vec d) (Vec d) +
        (fderiv ℝ φ qp.1).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))) qp :=
    hsnd_id.add (hφ_d.comp qp hfst)
  have hprod := hfst.prodMk hsnd
  have heq : kickMap g s h = fun x => (x.1, x.2 + φ x.1) := by
    funext x; ext i <;> rfl
  have hderiv :
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod
        (ContinuousLinearMap.snd ℝ (Vec d) (Vec d) +
          (fderiv ℝ φ qp.1).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))) =
      blockCLM (ContinuousLinearMap.id ℝ (Vec d)) 0 (fderiv ℝ φ qp.1)
        (ContinuousLinearMap.id ℝ (Vec d)) := by
    apply ContinuousLinearMap.ext
    intro ⟨dq, dp⟩
    simp [blockCLM, add_comm]
  rw [← heq, hderiv] at hprod
  rw [hprod.fderiv, blockCLM_det_lower]

private lemma driftMap_comp (s : Vec d) (h₁ h₂ : ℝ) (qp : Vec d × Vec d) :
    driftMap s h₁ (driftMap s h₂ qp) = driftMap s (h₁ + h₂) qp := by
  ext i
  · simp [driftMap]; ring
  · simp [driftMap]

private lemma driftMap_zero (s : Vec d) (qp : Vec d × Vec d) :
    driftMap s 0 qp = qp := by
  ext i <;> simp [driftMap]

private lemma driftMap_bijective (s : Vec d) (h : ℝ) :
    Function.Bijective (driftMap s h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨driftMap s (-h), fun qp => ?_, fun qp => ?_⟩
  · rw [driftMap_comp, neg_add_cancel, driftMap_zero]
  · rw [driftMap_comp, add_neg_cancel, driftMap_zero]

private lemma driftMap_contDiff (s : Vec d) (h : ℝ) :
    ContDiff ℝ 1 (driftMap s h) := by
  unfold driftMap
  refine (contDiff_pi.2 fun i => ?_).prodMk contDiff_snd
  exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp contDiff_fst).add
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp contDiff_snd))

private lemma driftMap_det (s : Vec d) (h : ℝ) (qp : Vec d × Vec d) :
    (fderiv ℝ (driftMap s h) qp).det = 1 := by
  let ψ : Vec d →L[ℝ] Vec d := ContinuousLinearMap.pi fun i => (h * s i) • prj i
  have hdrift : HasFDerivAt (driftMap s h)
      (blockCLM (ContinuousLinearMap.id ℝ (Vec d)) ψ 0
        (ContinuousLinearMap.id ℝ (Vec d))) qp := by
    have heq : driftMap s h =
        (blockCLM (ContinuousLinearMap.id ℝ (Vec d)) ψ 0 (ContinuousLinearMap.id ℝ (Vec d))) := by
      funext x; ext i <;> simp [driftMap, blockCLM, ψ, prj, smul_eq_mul]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [hdrift.fderiv, blockCLM_det_upper]

private lemma leapfrogStep_props {g : Vec d → Vec d} (hg : ContDiff ℝ 1 g) (s : Vec d) (ε : ℝ) :
    Function.Bijective (leapfrogStep g s ε) ∧
    ContDiff ℝ 1 (leapfrogStep g s ε) ∧
    ∀ qp : Vec d × Vec d, (fderiv ℝ (leapfrogStep g s ε) qp).det = 1 := by
  have hk_bij := kickMap_bijective g s (ε / 2)
  have hd_bij := driftMap_bijective s ε
  have hk_cd := kickMap_contDiff hg s (ε / 2)
  have hd_cd := driftMap_contDiff s ε
  have hfun : leapfrogStep g s ε = kickMap g s (ε / 2) ∘ driftMap s ε ∘ kickMap g s (ε / 2) := rfl
  refine ⟨?_, ?_, fun qp => ?_⟩
  · rw [hfun]; exact hk_bij.comp (hd_bij.comp hk_bij)
  · rw [hfun]; exact hk_cd.comp (hd_cd.comp hk_cd)
  · have h1 := (hk_cd.differentiable one_ne_zero qp).hasFDerivAt
    have h2 := (hd_cd.differentiable one_ne_zero (kickMap g s (ε / 2) qp)).hasFDerivAt
    have h3 := (hk_cd.differentiable one_ne_zero (driftMap s ε (kickMap g s (ε / 2) qp))).hasFDerivAt
    have hc : HasFDerivAt (leapfrogStep g s ε)
        ((fderiv ℝ (kickMap g s (ε / 2)) (driftMap s ε (kickMap g s (ε / 2) qp))).comp
          ((fderiv ℝ (driftMap s ε) (kickMap g s (ε / 2) qp)).comp
            (fderiv ℝ (kickMap g s (ε / 2)) qp))) qp :=
      h3.comp qp (h2.comp qp h1)
    rw [hc.fderiv, Pullback.clm_det_comp, Pullback.clm_det_comp,
      kickMap_det hg, driftMap_det, kickMap_det hg, mul_one, mul_one]

/-- S1.3: `n`-step diagonal-preconditioned leapfrog is a `C¹` bijection with `|det DΦ_n| = 1`. -/
theorem leapfrog_volume_preserving : Cascade.Milestone2Spec.leapfrog_volume_preserving := by
  intro d g hg s ε n
  obtain ⟨hbij, hcd, hdet⟩ := leapfrogStep_props hg s ε
  suffices h :
      Function.Bijective (leapfrog g s ε n) ∧
      ContDiff ℝ 1 (leapfrog g s ε n) ∧
      ∀ qp : Vec d × Vec d, (fderiv ℝ (leapfrog g s ε n) qp).det = 1 by
    exact ⟨h.1, h.2.1, fun qp => by rw [h.2.2 qp, abs_one]⟩
  induction n with
  | zero =>
    refine ⟨Function.bijective_id, contDiff_id, fun qp => ?_⟩
    simp [leapfrog, fderiv_id, ContinuousLinearMap.det]
  | succ n ih =>
    obtain ⟨hbij_n, hcd_n, hdet_n⟩ := ih
    have hsucc : leapfrog g s ε (n + 1) = leapfrogStep g s ε ∘ leapfrog g s ε n := by
      funext qp; exact Function.iterate_succ_apply' (leapfrogStep g s ε) n qp
    rw [hsucc]
    refine ⟨hbij.comp hbij_n, hcd.comp hcd_n, fun qp => ?_⟩
    have h1 := (hcd_n.differentiable one_ne_zero qp).hasFDerivAt
    have h2 := (hcd.differentiable one_ne_zero (leapfrog g s ε n qp)).hasFDerivAt
    rw [(h2.comp qp h1).fderiv, Pullback.clm_det_comp, hdet, hdet_n, mul_one]

private lemma momFlip_invol (qp : Vec d × Vec d) : momFlip (momFlip qp) = qp := by
  ext i <;> simp [momFlip]

private lemma momFlip_kickMap (g : Vec d → Vec d) (s : Vec d) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (kickMap g s h (momFlip qp)) = kickMap g s (-h) qp := by
  ext i
  · simp [momFlip, kickMap]
  · simp [momFlip, kickMap]; ring

private lemma momFlip_driftMap (s : Vec d) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (driftMap s h (momFlip qp)) = driftMap s (-h) qp := by
  ext i <;> simp [momFlip, driftMap]

private lemma leapfrogStep_reversible (g : Vec d → Vec d) (s : Vec d) (ε : ℝ) (qp : Vec d × Vec d) :
    momFlip (leapfrogStep g s ε (momFlip (leapfrogStep g s ε qp))) = qp := by
  unfold leapfrogStep
  calc
    momFlip (kickMap g s (ε / 2) (driftMap s ε (kickMap g s (ε / 2)
        (momFlip (kickMap g s (ε / 2) (driftMap s ε (kickMap g s (ε / 2) qp)))))))
        = momFlip (kickMap g s (ε / 2) (momFlip (momFlip (driftMap s ε (momFlip
            (momFlip (kickMap g s (ε / 2) (momFlip
              (kickMap g s (ε / 2) (driftMap s ε (kickMap g s (ε / 2) qp))))))))))) := by
            simp only [momFlip_invol]
    _ = kickMap g s (-(ε / 2)) (driftMap s (-ε) (kickMap g s (-(ε / 2))
          (kickMap g s (ε / 2) (driftMap s ε (kickMap g s (ε / 2) qp))))) := by
          rw [momFlip_kickMap, momFlip_driftMap, momFlip_kickMap]
    _ = qp := by
          rw [kickMap_comp, neg_add_cancel, kickMap_zero,
              driftMap_comp, neg_add_cancel, driftMap_zero,
              kickMap_comp, neg_add_cancel, kickMap_zero]

/-- S1.4: `n`-step leapfrog is exactly time-reversible under momentum reflection `R(q, p) = (q, -p)`. -/
theorem leapfrog_reversible : Cascade.Milestone2Spec.leapfrog_reversible := by
  intro d g s ε n
  induction n with
  | zero => intro qp; exact momFlip_invol qp
  | succ n ih =>
    intro qp
    unfold leapfrog at ih ⊢
    rw [Function.iterate_succ_apply (leapfrogStep g s ε) n,
        Function.iterate_succ_apply' (leapfrogStep g s ε) n qp]
    have hstep : leapfrogStep g s ε (momFlip (leapfrogStep g s ε ((leapfrogStep g s ε)^[n] qp))) =
        momFlip ((leapfrogStep g s ε)^[n] qp) := by
      have h := congrArg momFlip (leapfrogStep_reversible g s ε ((leapfrogStep g s ε)^[n] qp))
      simpa [momFlip_invol] using h
    rw [hstep, ih qp]

end LeapfrogProps

/-! ## Section 5: HMC MH detailed balance, single-chart & multi-chart SMC HMC invariance -/

section HmcInvariance

variable {d : ℕ}

private lemma isProbabilityMeasure_stdGauss (d : ℕ) :
    IsProbabilityMeasure (stdGaussMeasure d) := by
  constructor
  simp [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Normalization.lintegral_gaussStd d]

private lemma isAddHaarMeasure_volume_prod (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Vec d × Vec d)) := by
  rw [Measure.volume_eq_prod]
  exact {}

private lemma gaussStd_neg (p : Vec d) : gaussStd d (-p) = gaussStd d p := by
  unfold gaussStd sqn
  simp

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

private lemma hmc_integrand_eq {ρz gp w' f1 f2 : ℝ≥0∞} (hρz : ρz ≠ ⊤) (hgp : gp ≠ ⊤) :
    ρz * (gp * (mhAlpha (ρz * gp) w' * f1 + (1 - mhAlpha (ρz * gp) w') * f2)) =
      min (ρz * gp) w' * f1 + (ρz * gp - min (ρz * gp) w') * f2 := by
  have ha : ρz * gp ≠ ⊤ := ENNReal.mul_ne_top hρz hgp
  rw [← mul_assoc, mul_add, ← mul_assoc, mul_comm (ρz * gp) (mhAlpha _ _), mhAlpha_mul_self ha,
      ← mul_assoc, mul_comm (ρz * gp) (1 - mhAlpha _ _), one_sub_mhAlpha_mul_self ha]

private lemma measurable_mhAlpha :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => mhAlpha p.1 p.2 := by
  unfold mhAlpha
  have hset : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  exact Measurable.ite hset measurable_const
    (measurable_const.min (measurable_snd.div measurable_fst))

private lemma measurable_hmcKernelExpect {ρ : Vec d → ℝ≥0∞} (hρ : Measurable ρ)
    {Φ : Vec d × Vec d → Vec d × Vec d} (hΦ : Measurable Φ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (hmcKernelExpect ρ Φ f) := by
  have : IsProbabilityMeasure (stdGaussMeasure d) := isProbabilityMeasure_stdGauss d
  unfold hmcKernelExpect
  have hgauss : Measurable (fun p : Vec d => ENNReal.ofReal (gaussStd d p)) :=
    (Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  have hw_old : Measurable (fun zp : Vec d × Vec d => ρ zp.1 * ENNReal.ofReal (gaussStd d zp.2)) :=
    (hρ.comp measurable_fst).mul (hgauss.comp measurable_snd)
  have hw_new : Measurable (fun zp : Vec d × Vec d =>
      ρ (Φ zp).1 * ENNReal.ofReal (gaussStd d (Φ zp).2)) :=
    (hρ.comp (measurable_fst.comp hΦ)).mul (hgauss.comp (measurable_snd.comp hΦ))
  have hα : Measurable (fun zp : Vec d × Vec d =>
      mhAlpha (ρ zp.1 * ENNReal.ofReal (gaussStd d zp.2))
              (ρ (Φ zp).1 * ENNReal.ofReal (gaussStd d (Φ zp).2))) :=
    measurable_mhAlpha.comp (hw_old.prodMk hw_new)
  have hint : Measurable (fun zp : Vec d × Vec d =>
      let qp' := Φ zp
      let α := mhAlpha (ρ zp.1 * ENNReal.ofReal (gaussStd d zp.2))
                       (ρ qp'.1 * ENNReal.ofReal (gaussStd d qp'.2))
      α * f qp'.1 + (1 - α) * f zp.1) :=
    (hα.mul (hf.comp (measurable_fst.comp hΦ))).add
      ((measurable_const.sub hα).mul (hf.comp measurable_fst))
  exact hint.lintegral_prod_right'

private lemma lintegral_comp_volPreserving {Ψ : Vec d × Vec d → Vec d × Vec d}
    (hcd : ContDiff ℝ 1 Ψ) (hbij : Function.Bijective Ψ)
    (hdet : ∀ qp, |(fderiv ℝ Ψ qp).det| = 1)
    (g : Vec d × Vec d → ℝ≥0∞) :
    ∫⁻ qp, g (Ψ qp) ∂volume = ∫⁻ qp, g qp ∂volume := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Vec d × Vec d)) :=
    isAddHaarMeasure_volume_prod d
  have hdiff := hcd.differentiable one_ne_zero
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Vec d × Vec d))) MeasurableSet.univ
    (fun qp _ => (hdiff qp).hasFDerivAt.hasFDerivWithinAt) hbij.1.injOn g
  rw [Set.image_univ, hbij.2.range_eq] at key
  simp only [Measure.restrict_univ] at key
  rw [key]
  congr 1
  funext qp
  rw [hdet qp, ENNReal.ofReal_one, one_mul]

/-- S1.5: General involutive, volume-preserving HMC MH detailed balance & target invariance. -/
theorem hmc_mh_invariant : Cascade.Milestone2Spec.hmc_mh_invariant := by
  intro d ρ hρ hρ_fin Φ hΦ_cd hΦ_bij hΦ_det hΦ_rev f hf
  have hΦ_meas : Measurable Φ := hΦ_cd.continuous.measurable
  have hgauss_meas : Measurable (fun p : Vec d => ENNReal.ofReal (gaussStd d p)) :=
    (Normalization.continuous_gaussStd d).measurable.ennreal_ofReal
  -- Define the volume-preserving involution Ψ = momFlip ∘ Φ.
  let Ψ : Vec d × Vec d → Vec d × Vec d := momFlip ∘ Φ
  have hΨ_cd : ContDiff ℝ 1 Ψ := momFlip_contDiff.comp hΦ_cd
  have hΨ_invol : ∀ qp, Ψ (Ψ qp) = qp := hΦ_rev
  have hΨ_bij : Function.Bijective Ψ :=
    Function.bijective_iff_has_inverse.2 ⟨Ψ, hΨ_invol, hΨ_invol⟩
  have hΨ_det : ∀ qp, |(fderiv ℝ Ψ qp).det| = 1 := by
    intro qp
    have h1 := (hΦ_cd.differentiable one_ne_zero qp).hasFDerivAt
    have h2 := momFlip_hasFDerivAt (Φ qp)
    rw [(h2.comp qp h1).fderiv, Pullback.clm_det_comp, abs_mul,
      ← (momFlip_hasFDerivAt (Φ qp)).fderiv, momFlip_det_abs, hΦ_det qp, one_mul]
  -- Joint target weight w(z, p) = ρ(z) * gaussStd(p).
  let w : Vec d × Vec d → ℝ≥0∞ := fun qp => ρ qp.1 * ENNReal.ofReal (gaussStd d qp.2)
  have hw_meas : Measurable w := (hρ.comp measurable_fst).mul (hgauss_meas.comp measurable_snd)
  have hw_Ψ : ∀ qp, w (Ψ qp) = ρ (Φ qp).1 * ENNReal.ofReal (gaussStd d (Φ qp).2) := by
    intro qp
    simp only [w, Ψ, Function.comp_apply, momFlip, gaussStd_neg]
  have hΨ_fst : ∀ qp, (Ψ qp).1 = (Φ qp).1 := fun _ => rfl
  -- Expand LHS into a double integral over (z, p).
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ (measurable_hmcKernelExpect hρ hΦ_meas hf),
      lintegral_withDensity_eq_lintegral_mul volume hρ hf]
  -- Rewrite inner integral with respect to stdGaussMeasure as integral w.r.t. volume.
  have hinner : ∀ z : Vec d,
      ρ z * hmcKernelExpect ρ Φ f z =
        ∫⁻ p : Vec d,
          min (w (z, p)) (w (Ψ (z, p))) * f (Ψ (z, p)).1 +
          (w (z, p) - min (w (z, p)) (w (Ψ (z, p)))) * f z ∂volume := by
    intro z
    unfold hmcKernelExpect stdGaussMeasure
    have hmeas_p : Measurable fun p : Vec d =>
        let qp' := Φ (z, p)
        let α := mhAlpha (ρ z * ENNReal.ofReal (gaussStd d p))
                         (ρ qp'.1 * ENNReal.ofReal (gaussStd d qp'.2))
        α * f qp'.1 + (1 - α) * f z := by
      have hΦz : Measurable fun p : Vec d => Φ (z, p) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
      have hw1 : Measurable fun p : Vec d => ρ z * ENNReal.ofReal (gaussStd d p) :=
        measurable_const.mul hgauss_meas
      have hw2 : Measurable fun p : Vec d => ρ (Φ (z, p)).1 * ENNReal.ofReal (gaussStd d (Φ (z, p)).2) :=
        (hρ.comp (measurable_fst.comp hΦz)).mul (hgauss_meas.comp (measurable_snd.comp hΦz))
      have hαp : Measurable fun p : Vec d =>
          mhAlpha (ρ z * ENNReal.ofReal (gaussStd d p))
                  (ρ (Φ (z, p)).1 * ENNReal.ofReal (gaussStd d (Φ (z, p)).2)) :=
        measurable_mhAlpha.comp (hw1.prodMk hw2)
      exact (hαp.mul (hf.comp (measurable_fst.comp hΦz))).add
        ((measurable_const.sub hαp).mul measurable_const)
    rw [lintegral_withDensity_eq_lintegral_mul volume hgauss_meas hmeas_p,
        ← lintegral_const_mul' (ρ z) _ (hρ_fin z)]
    congr 1
    funext p
    simp only [Pi.mul_apply, hw_Ψ (z, p), hΨ_fst (z, p)]
    exact hmc_integrand_eq (hρ_fin z) ENNReal.ofReal_ne_top
  simp only [Pi.mul_apply]
  simp_rw [hinner]
  -- Combine into product integral via Tonelli.
  have hm_acc : Measurable fun qp : Vec d × Vec d => min (w qp) (w (Ψ qp)) * f (Ψ qp).1 :=
    (hw_meas.min (hw_meas.comp hΨ_cd.continuous.measurable)).mul
      (hf.comp (measurable_fst.comp hΨ_cd.continuous.measurable))
  have hm_rej : Measurable fun qp : Vec d × Vec d => (w qp - min (w qp) (w (Ψ qp))) * f qp.1 :=
    (hw_meas.sub (hw_meas.min (hw_meas.comp hΨ_cd.continuous.measurable))).mul
      (hf.comp measurable_fst)
  have hm_acc_self : Measurable fun qp : Vec d × Vec d => min (w qp) (w (Ψ qp)) * f qp.1 :=
    (hw_meas.min (hw_meas.comp hΨ_cd.continuous.measurable)).mul (hf.comp measurable_fst)
  have hton := lintegral_prod (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))
    (fun qp : Vec d × Vec d =>
      min (w qp) (w (Ψ qp)) * f (Ψ qp).1 + (w qp - min (w qp) (w (Ψ qp))) * f qp.1)
    (hm_acc.add hm_rej).aemeasurable
  rw [← Measure.volume_eq_prod] at hton
  rw [← hton, lintegral_add_left hm_acc]
  -- Apply volume-preserving involution Ψ to the acceptance integral.
  have hacc_eq :
      ∫⁻ qp, min (w qp) (w (Ψ qp)) * f (Ψ qp).1 ∂volume =
        ∫⁻ qp, min (w qp) (w (Ψ qp)) * f qp.1 ∂volume := by
    have hcov := lintegral_comp_volPreserving hΨ_cd hΨ_bij hΨ_det
      (fun qp => min (w qp) (w (Ψ qp)) * f qp.1)
    rw [← hcov]
    congr 1
    funext qp
    rw [hΨ_invol qp, min_comm]
  rw [hacc_eq, ← lintegral_add_left hm_acc_self]
  -- Recombine min(w, w') + (w - min(w, w')) = w.
  have hcomb : ∀ qp : Vec d × Vec d,
      min (w qp) (w (Ψ qp)) * f qp.1 + (w qp - min (w qp) (w (Ψ qp))) * f qp.1 =
        w qp * f qp.1 := by
    intro qp
    rw [← add_mul, add_tsub_cancel_of_le (min_le_left _ _)]
  simp_rw [hcomb]
  -- Integrate out momentum p using ∫⁻ gaussStd = 1.
  rw [Measure.volume_eq_prod,
      lintegral_prod (fun qp : Vec d × Vec d => w qp * f qp.1)
        (show Measurable fun qp : Vec d × Vec d => w qp * f qp.1 from
          hw_meas.mul (hf.comp measurable_fst)).aemeasurable]
  congr 1
  funext z
  have hsplit : ∀ p : Vec d, w (z, p) * f z = (ρ z * f z) * ENNReal.ofReal (gaussStd d p) := by
    intro p; simp only [w]; ring
  simp_rw [hsplit]
  rw [lintegral_const_mul _ hgauss_meas, Normalization.lintegral_gaussStd d, mul_one]

/-- S1.6: Single-chart `smc_hmc_step` leaves the tempered target `γ_β(z) dz` invariant for every `β`. -/
theorem smc_single_chart_hmc_invariant : Cascade.Milestone2Spec.smc_single_chart_hmc_invariant := by
  intro d K charts hv γ hγ g hg s β ε n f hf
  have hρ_meas : Measurable fun z : Vec d => ENNReal.ofReal (temperedDensity charts γ β z) := by
    unfold temperedDensity
    have hq0 : Measurable (q0 charts) := (Normalization.q0_density d K charts hv).1.measurable
    exact ((hq0.pow_const (1 - β)).mul (hγ.pow_const β)).ennreal_ofReal
  obtain ⟨hbij, hcd, hdet⟩ := leapfrog_volume_preserving d g hg s ε n
  exact hmc_mh_invariant d _ hρ_meas (fun _ => ENNReal.ofReal_ne_top)
    (leapfrog g s ε n) hcd hbij hdet (leapfrog_reversible d g s ε n) f hf

/-! ### Chart-whitened leapfrog properties and multi-chart auxiliary HMC invariance -/

private lemma chartWhitenedLeapfrog_props (ch : Chart d) (hdet : ch.L.det ≠ 0)
    (g_w : Vec d → Vec d) (hg : ContDiff ℝ 1 g_w) (ε : ℝ) (n : ℕ) :
    Function.Bijective (chartWhitenedLeapfrog ch g_w ε n) ∧
    ContDiff ℝ 1 (chartWhitenedLeapfrog ch g_w ε n) ∧
    (∀ zp : Vec d × Vec d, |(fderiv ℝ (chartWhitenedLeapfrog ch g_w ε n) zp).det| = 1) ∧
    (∀ zp : Vec d × Vec d,
      momFlip (chartWhitenedLeapfrog ch g_w ε n (momFlip (chartWhitenedLeapfrog ch g_w ε n zp))) = zp) := by
  have hu : IsUnit ch.L.det := isUnit_iff_ne_zero.2 hdet
  let lift : Vec d × Vec d → Vec d × Vec d := fun zp => (ch.eps zp.1, zp.2)
  let unlift : Vec d × Vec d → Vec d × Vec d := fun wp => (ch.center + ch.L *ᵥ wp.1, wp.2)
  have hlu : ∀ zp, unlift (lift zp) = zp := by
    intro ⟨z, p⟩
    ext i
    · simp [lift, unlift, Chart.eps, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
    · rfl
  have hul : ∀ wp, lift (unlift wp) = wp := by
    intro ⟨w, p⟩
    ext i
    · simp [lift, unlift, Chart.eps, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
    · rfl
  have hlift_bij : Function.Bijective lift :=
    Function.bijective_iff_has_inverse.2 ⟨unlift, hlu, hul⟩
  have hunlift_bij : Function.Bijective unlift :=
    Function.bijective_iff_has_inverse.2 ⟨lift, hul, hlu⟩
  have hlift_cd : ContDiff ℝ 1 lift := by
    have h1 : ContDiff ℝ 1 ch.eps := by
      have heq : ch.eps = fun z => (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap (z - ch.center) := by
        funext z; simp [Chart.eps, Matrix.toLin'_apply]
      rw [heq]
      exact (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (h1.comp contDiff_fst).prodMk contDiff_snd
  have hunlift_cd : ContDiff ℝ 1 unlift := by
    have h1 : ContDiff ℝ 1 (fun w => ch.center + ch.L *ᵥ w) :=
      Pullback.affApply_contDiff ch.center ch.L
    exact (h1.comp contDiff_fst).prodMk contDiff_snd
  have hlift_fderiv : ∀ zp, HasFDerivAt lift
      (blockCLM (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap 0 0
        (ContinuousLinearMap.id ℝ (Vec d))) zp := by
    intro zp
    have h1 : HasFDerivAt (fun x : Vec d × Vec d => ch.eps x.1)
        ((Matrix.toLin' ch.L⁻¹).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))) zp :=
      (hasFDerivAt_chartEps ch zp.1).comp zp
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := zp))
    have h2 : HasFDerivAt (fun x : Vec d × Vec d => x.2)
        (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) zp :=
      hasFDerivAt_snd (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := zp)
    have hprod := h1.prodMk h2
    have hd :
        (((Matrix.toLin' ch.L⁻¹).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))).prod
          (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))) =
        blockCLM (Matrix.toLin' ch.L⁻¹).toContinuousLinearMap 0 0
          (ContinuousLinearMap.id ℝ (Vec d)) := by
      apply ContinuousLinearMap.ext
      intro ⟨dq, dp⟩
      simp [blockCLM]
    rwa [hd] at hprod
  have hunlift_fderiv : ∀ wp, HasFDerivAt unlift
      (blockCLM (Matrix.toLin' ch.L).toContinuousLinearMap 0 0
        (ContinuousLinearMap.id ℝ (Vec d))) wp := by
    intro wp
    have h1 : HasFDerivAt (fun x : Vec d × Vec d => affApply ch.center ch.L x.1)
        ((Matrix.toLin' ch.L).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))) wp :=
      (Pullback.affApply_hasFDerivAt ch.center ch.L wp.1).comp wp
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := wp))
    have h2 : HasFDerivAt (fun x : Vec d × Vec d => x.2)
        (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) wp :=
      hasFDerivAt_snd (𝕜 := ℝ) (E := Vec d) (F := Vec d) (p := wp)
    have hprod := h1.prodMk h2
    have hd :
        (((Matrix.toLin' ch.L).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))).prod
          (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))) =
        blockCLM (Matrix.toLin' ch.L).toContinuousLinearMap 0 0
          (ContinuousLinearMap.id ℝ (Vec d)) := by
      apply ContinuousLinearMap.ext
      intro ⟨dq, dp⟩
      simp [blockCLM]
    rwa [hd] at hprod
  obtain ⟨hlf_bij, hlf_cd, hlf_det⟩ := leapfrog_volume_preserving d g_w hg (fun _ => 1) ε n
  have hfun : chartWhitenedLeapfrog ch g_w ε n =
      unlift ∘ leapfrog g_w (fun _ => 1) ε n ∘ lift := rfl
  refine ⟨?_, ?_, fun zp => ?_, fun zp => ?_⟩
  · rw [hfun]; exact hunlift_bij.comp (hlf_bij.comp hlift_bij)
  · rw [hfun]; exact hunlift_cd.comp (hlf_cd.comp hlift_cd)
  · have h1 := hlift_fderiv zp
    have h2 := (hlf_cd.differentiable one_ne_zero (lift zp)).hasFDerivAt
    have h3 := hunlift_fderiv (leapfrog g_w (fun _ => 1) ε n (lift zp))
    have hc := h3.comp zp (h2.comp zp h1)
    rw [show chartWhitenedLeapfrog ch g_w ε n = unlift ∘ leapfrog g_w (fun _ => 1) ε n ∘ lift from rfl,
      hc.fderiv, Pullback.clm_det_comp, Pullback.clm_det_comp,
      blockCLM_det_diag, blockCLM_det_diag,
      Pullback.det_toContinuousLinearMap_toLin', Pullback.det_toContinuousLinearMap_toLin']
    have hid : (ContinuousLinearMap.id ℝ (Vec d)).det = 1 := by simp [ContinuousLinearMap.det]
    have hinv : ch.L⁻¹.det = ch.L.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hid, mul_one, mul_one, hinv, abs_mul, abs_mul, hlf_det (lift zp), one_mul,
      abs_inv, mul_inv_cancel₀ (abs_pos.mpr hdet).ne']
  · have hcomm_unlift : ∀ x, momFlip (unlift x) = unlift (momFlip x) := fun _ => rfl
    simp only [hfun, Function.comp_apply, hcomm_unlift, hul]
    rw [leapfrog_reversible, hlu]

/-- S1.7: Multi-chart auxiliary-chart-preconditioned HMC leaves `ρ(z) dz` exactly invariant. -/
theorem smc_multichart_aux_hmc_invariant : Cascade.Milestone2Spec.smc_multichart_aux_hmc_invariant := by
  intro d K charts hv ρ hρ hρ_fin g_w hg ε n f hf
  have hresp_meas : ∀ k, Measurable (fun z => ENNReal.ofReal (chartResp charts k z)) :=
    fun k => (continuous_chartResp charts hv k).measurable.ennreal_ofReal
  have hterm_meas : ∀ k, Measurable fun z =>
      ENNReal.ofReal (chartResp charts k z) *
        hmcKernelExpect
          (fun x => ρ x * ENNReal.ofReal (chartResp charts k x))
          (chartWhitenedLeapfrog (charts k) (g_w k) ε n) f z := by
    intro k
    obtain ⟨_, hcd, _, _⟩ := chartWhitenedLeapfrog_props (charts k) (hv.det_ne k) (g_w k) (hg k) ε n
    exact (hresp_meas k).mul
      (measurable_hmcKernelExpect (hρ.mul (hresp_meas k)) hcd.continuous.measurable hf)
  have hsum_meas : Measurable (multichartAuxHmcExpect charts ρ g_w ε n f) := by
    unfold multichartAuxHmcExpect
    exact Finset.measurable_sum Finset.univ fun k _ => hterm_meas k
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ hsum_meas,
      lintegral_withDensity_eq_lintegral_mul volume hρ hf]
  simp only [Pi.mul_apply]
  have hdist : ∀ z : Vec d,
      ρ z * multichartAuxHmcExpect charts ρ g_w ε n f z =
        ∑ k : Fin K,
          (ρ z * ENNReal.ofReal (chartResp charts k z)) *
            hmcKernelExpect
              (fun x => ρ x * ENNReal.ofReal (chartResp charts k x))
              (chartWhitenedLeapfrog (charts k) (g_w k) ε n) f z := by
    intro z
    unfold multichartAuxHmcExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hdist]
  rw [lintegral_finsetSum Finset.univ fun k _ => by
    obtain ⟨_, hcd, _, _⟩ := chartWhitenedLeapfrog_props (charts k) (hv.det_ne k) (g_w k) (hg k) ε n
    exact (hρ.mul (hresp_meas k)).mul
      (measurable_hmcKernelExpect (hρ.mul (hresp_meas k)) hcd.continuous.measurable hf)]
  have hper_k : ∀ k : Fin K,
      ∫⁻ z, (ρ z * ENNReal.ofReal (chartResp charts k z)) *
        hmcKernelExpect
          (fun x => ρ x * ENNReal.ofReal (chartResp charts k x))
          (chartWhitenedLeapfrog (charts k) (g_w k) ε n) f z ∂volume =
      ∫⁻ z, (ρ z * ENNReal.ofReal (chartResp charts k z)) * f z ∂volume := by
    intro k
    obtain ⟨hbij, hcd, hdet, hrev⟩ :=
      chartWhitenedLeapfrog_props (charts k) (hv.det_ne k) (g_w k) (hg k) ε n
    have hρk_meas : Measurable (fun x => ρ x * ENNReal.ofReal (chartResp charts k x)) :=
      hρ.mul (hresp_meas k)
    have hρk_fin : ∀ x, ρ x * ENNReal.ofReal (chartResp charts k x) ≠ ⊤ :=
      fun x => ENNReal.mul_ne_top (hρ_fin x) ENNReal.ofReal_ne_top
    have hinv := hmc_mh_invariant d
      (fun x => ρ x * ENNReal.ofReal (chartResp charts k x)) hρk_meas hρk_fin
      (chartWhitenedLeapfrog (charts k) (g_w k) ε n) hcd hbij hdet hrev f hf
    rw [lintegral_withDensity_eq_lintegral_mul volume hρk_meas
          (measurable_hmcKernelExpect hρk_meas hcd.continuous.measurable hf),
        lintegral_withDensity_eq_lintegral_mul volume hρk_meas hf] at hinv
    exact hinv
  simp_rw [hper_k]
  rw [← lintegral_finsetSum Finset.univ fun k _ =>
    show Measurable fun z => ρ z * ENNReal.ofReal (chartResp charts k z) * f z from
      (hρ.mul (hresp_meas k)).mul hf]
  congr 1
  funext z
  have hvalid := chartResp_valid d K charts hv z
  calc
    ∑ k : Fin K, (ρ z * ENNReal.ofReal (chartResp charts k z)) * f z
        = ρ z * (∑ k : Fin K, ENNReal.ofReal (chartResp charts k z)) * f z := by
            rw [Finset.mul_sum, Finset.sum_mul]
    _ = ρ z * ENNReal.ofReal (∑ k : Fin K, chartResp charts k z) * f z := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (hvalid.1 k).le]
    _ = ρ z * f z := by
            rw [hvalid.2, ENNReal.ofReal_one, mul_one]

end HmcInvariance

end Cascade.Leapfrog
