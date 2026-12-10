/-
  Cascade vNext — Phase 3 Wave 6 Batch O proofs (O1–O8).
  Proves every frozen `Prop` in `CascadeVNext.Phase3MCMCErgodicSpec`.
-/

import CascadeVNext.Phase3MCMCErgodicSpec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3MCMCErgodic

open scoped BigOperators
open Finset
open CascadeVNext.Phase3MCMCErgodicSpec

/-- Column sums of a reversible row-stochastic kernel recover `π`. -/
private lemma col_sum {n : ℕ} (π : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, K i j = 1) (hrev : ∀ i j, π i * K i j = π j * K j i) (j : Fin n) :
    ∑ i, π i * K i j = π j := by
  rw [Finset.sum_congr rfl fun i _ => hrev i j, ← Finset.mul_sum, hrow, mul_one]

/-! ### O1 -/

theorem coupling_tv_inequality_finite : CouplingTVInequalityFiniteProp := by
  intro n p q γ hγ hp hq
  have hnn : ∀ i j, 0 ≤ (if i ≠ j then γ i j else 0) := fun i j => by
    split_ifs
    · exact hγ i j
    · exact le_refl _
  have hnn' : ∀ i j, 0 ≤ (if j ≠ i then γ j i else 0) := fun i j => hnn j i
  have key : ∀ i, |p i - q i| ≤
      (∑ j, if i ≠ j then γ i j else 0) + ∑ j, if j ≠ i then γ j i else 0 := by
    intro i
    have h1 : ∑ j, γ i j = (∑ j, if i ≠ j then γ i j else 0) + γ i i := by
      have : ∀ j, γ i j = (if i ≠ j then γ i j else 0) + (if i = j then γ i j else 0) :=
        fun j => by by_cases h : i = j <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : ∑ j, γ j i = (∑ j, if j ≠ i then γ j i else 0) + γ i i := by
      have : ∀ j, γ j i = (if j ≠ i then γ j i else 0) + (if j = i then γ j i else 0) :=
        fun j => by by_cases h : j = i <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hA := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn i j
    have hB := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn' i j
    rw [← hp i, ← hq i, h1, h2]
    rw [abs_le]
    constructor <;> linarith
  have hc : ∑ i, ∑ j, (if j ≠ i then γ j i else 0) =
      ∑ i, ∑ j, (if i ≠ j then γ i j else 0) := Finset.sum_comm
  calc (1 / 2) * ∑ i, |p i - q i|
      ≤ (1 / 2) * ∑ i, ((∑ j, if i ≠ j then γ i j else 0) +
          ∑ j, if j ≠ i then γ j i else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => key i) (by norm_num)
    _ = ∑ i, ∑ j, if i ≠ j then γ i j else 0 := by
        rw [Finset.sum_add_distrib, hc]; ring

/-! ### O2 -/

theorem reversible_two_step_psd_and_var_contraction :
    ReversibleTwoStepPsdAndVarContractionProp := by
  intro n π K f hπ _h1 hK hrow hrev Kf μ
  have hKf : ∀ j, Kf j = ∑ i, K j i * f i := fun j => rfl
  have hin : ∀ i, ∑ k, (∑ j, K i j * K j k) * f k = ∑ j, K i j * Kf j := by
    intro i
    simp only [hKf, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have part1 : ∑ i, π i * f i * (∑ k, (∑ j, K i j * K j k) * f k) = ∑ j, π j * (Kf j) ^ 2 := by
    calc ∑ i, π i * f i * (∑ k, (∑ j, K i j * K j k) * f k)
        = ∑ i, ∑ j, (π i * K i j) * f i * Kf j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hin, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, (π j * K j i) * f i * Kf j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hrev i j]
      _ = ∑ j, π j * Kf j * (∑ i, K j i * f i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, π j * (Kf j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [← hKf]; ring
  refine ⟨part1, ?_, ?_⟩
  · rw [part1]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hπ j) (sq_nonneg _)
  · have hJ : ∀ i, (Kf i - μ) ^ 2 ≤ ∑ j, K i j * (f j - μ) ^ 2 := by
      intro i
      have e1 : Kf i - μ = ∑ j, K i j * (f j - μ) := by
        rw [hKf]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
      have h0 : 0 ≤ ∑ j, K i j * (f j - μ - (Kf i - μ)) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg _)
      have e2 : ∀ c : ℝ, ∑ j, K i j * (f j - μ - c) ^ 2 =
          ∑ j, K i j * (f j - μ) ^ 2 - 2 * c * (∑ j, K i j * (f j - μ)) +
            c ^ 2 * ∑ j, K i j := by
        intro c
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2 (Kf i - μ), hrow, ← e1] at h0
      nlinarith
    calc ∑ i, π i * (Kf i - μ) ^ 2
        ≤ ∑ i, π i * ∑ j, K i j * (f j - μ) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hJ i) (hπ i)
      _ = ∑ j, (∑ i, π i * K i j) * (f j - μ) ^ 2 := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, π i * (f i - μ) ^ 2 := by
          simp only [col_sum π K hrow hrev]

/-! ### O3 -/

theorem lazy_reversible_kernel_psd : LazyReversibleKernelPsdProp := by
  intro n π K f _hπ hK hrow hrev KLazy
  have hπ := _hπ
  have hrowL : ∀ i, ∑ j, KLazy i j * f j = (1 / 2) * f i + (1 / 2) * ∑ j, K i j * f j := by
    intro i
    rw [show (∑ j, KLazy i j * f j) =
        ∑ j, ((1 / 2) * (if i = j then f j else 0) + (1 / 2) * (K i j * f j)) from
      Finset.sum_congr rfl fun j _ => by simp only [KLazy]; split_ifs <;> ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  have hL : ∑ i, π i * f i * ∑ j, KLazy i j * f j =
      (1 / 2) * ∑ i, π i * f i ^ 2 + (1 / 2) * ∑ i, π i * f i * ∑ j, K i j * f j := by
    calc ∑ i, π i * f i * ∑ j, KLazy i j * f j
        = ∑ i, ((1 / 2) * (π i * f i ^ 2) + (1 / 2) * (π i * f i * ∑ j, K i j * f j)) :=
          Finset.sum_congr rfl fun i _ => by rw [hrowL i]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : ∑ i, ∑ j, π i * K i j * f i ^ 2 = ∑ i, π i * f i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
  have hB : ∑ i, ∑ j, π i * K i j * f j ^ 2 = ∑ i, π i * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, col_sum π K hrow hrev]
  have hQ : ∑ i, π i * f i * ∑ j, K i j * f j = ∑ i, ∑ j, π i * K i j * f i * f j :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ s : ℝ, ∑ i, ∑ j, π i * K i j * (f i + s * f j) ^ 2 =
      ∑ i, ∑ j, π i * K i j * f i ^ 2 + s ^ 2 * ∑ i, ∑ j, π i * K i j * f j ^ 2 +
        2 * s * ∑ i, ∑ j, π i * K i j * f i * f j := by
    intro s
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnn : ∀ s : ℝ, 0 ≤ ∑ i, ∑ j, π i * K i j * (f i + s * f j) ^ 2 := fun s =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπ i) (hK i j)) (sq_nonneg _)
  have p1 := hnn 1
  have p2 := hnn (-1)
  rw [e, hA, hB] at p1 p2
  rw [hL, hQ]
  constructor <;> nlinarith

/-! ### O4 -/

theorem dobrushin_n_step_tv_contraction : DobrushinNStepTVContractionProp := by
  intro n K α hα hrow step hstep m
  have hpres : ∀ p : Fin n → ℝ, ∑ i, p i = 1 → ∑ j, step p j = 1 := by
    intro p hp
    show ∑ j, ∑ i, p i * K i j = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, hp]
  have hiter : ∀ (k : ℕ) (p : Fin n → ℝ), ∑ i, p i = 1 → ∑ i, (step^[k] p) i = 1 := by
    intro k
    induction k with
    | zero => intro p hp; simpa using hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact hpres _ (ih p hp)
  induction m with
  | zero => intro p q _ _; simp
  | succ m ih =>
    intro p q hp hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc (1 / 2) * ∑ i, |step (step^[m] p) i - step (step^[m] q) i|
        ≤ α * ((1 / 2) * ∑ i, |(step^[m] p) i - (step^[m] q) i|) :=
          hstep _ _ (hiter m p hp) (hiter m q hq)
      _ ≤ α * (α ^ m * ((1 / 2) * ∑ i, |p i - q i|)) :=
          mul_le_mul_of_nonneg_left (ih p q hp hq) hα
      _ = α ^ (m + 1) * ((1 / 2) * ∑ i, |p i - q i|) := by ring

/-! ### O5 -/

theorem cheeger_indicator_dirichlet_identity : CheegerIndicatorDirichletIdentityProp := by
  intro n π K A h1 hrow ind
  have hindsum : ∀ g : Fin n → ℝ, ∑ j, g j * ind j = ∑ j ∈ A, g j := by
    intro g
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  refine ⟨?_, ?_⟩
  · calc ∑ i, π i * ind i * (ind i - ∑ j, K i j * ind j)
        = ∑ i, if i ∈ A then π i * ∑ j ∈ Aᶜ, K i j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hindsum (K i)]
          by_cases hi : i ∈ A
          · simp only [ind, hi, ite_true]
            have := Finset.sum_add_sum_compl A (K i)
            rw [hrow] at this
            rw [show (1 : ℝ) - ∑ j ∈ A, K i j = ∑ j ∈ Aᶜ, K i j by linarith]
            ring
          · simp only [ind, hi, ite_false]
            ring
      _ = ∑ i ∈ A, π i * ∑ j ∈ Aᶜ, K i j := by
          rw [← Finset.sum_filter]
          congr 1
          ext
          simp
      _ = ∑ i ∈ A, ∑ j ∈ Aᶜ, π i * K i j :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  · rw [hindsum π]
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ i ∈ A, π i := ⟨_, rfl⟩
    rw [← ha]
    have hind2 : ∀ i, ind i ^ 2 = ind i := by
      intro i
      simp only [ind]
      split_ifs <;> norm_num
    have e : ∑ i, π i * (ind i - a) ^ 2 =
        ∑ i, π i * ind i - 2 * a * ∑ i, π i * ind i + a ^ 2 * ∑ i, π i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (ind i - a) ^ 2 = ind i ^ 2 - 2 * a * ind i + a ^ 2 by ring, hind2]
      ring
    rw [e, hindsum π, ← ha, h1]
    ring

/-! ### O6 -/

theorem gibbs_two_block_invariance : GibbsTwoBlockInvarianceProp := by
  intro m n π _hπ hrow hcol K1 K2 KRand KSys
  have hK1 : ∀ a b, π a.1 a.2 * K1 a b = π b.1 b.2 * K1 b a := by
    intro a b
    simp only [K1]
    split_ifs with h1 h2 h3 <;>
      first
      | exact absurd h1.symm h2
      | exact absurd h3.symm h1
      | (rw [h1]; ring)
      | ring
  have hK2 : ∀ a b, π a.1 a.2 * K2 a b = π b.1 b.2 * K2 b a := by
    intro a b
    simp only [K2]
    split_ifs with h1 h2 h3 <;>
      first
      | exact absurd h1.symm h2
      | exact absurd h3.symm h1
      | (rw [h1]; ring)
      | ring
  have hKR : ∀ a b, π a.1 a.2 * KRand a b = π b.1 b.2 * KRand b a := by
    intro a b
    show π a.1 a.2 * ((1 / 2) * K1 a b + (1 / 2) * K2 a b) =
      π b.1 b.2 * ((1 / 2) * K1 b a + (1 / 2) * K2 b a)
    linear_combination (1 / 2 : ℝ) * hK1 a b + (1 / 2 : ℝ) * hK2 a b
  have hK1row : ∀ a, ∑ b, K1 a b = 1 := by
    intro a
    simp only [K1, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div]
    exact div_self (hcol a.2).ne'
  have hK2row : ∀ a, ∑ b, K2 a b = 1 := by
    intro a
    simp only [K2, Fintype.sum_prod_type_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div]
    exact div_self (hrow a.1).ne'
  have inv1 : ∀ b, ∑ a, π a.1 a.2 * K1 a b = π b.1 b.2 := by
    intro b
    rw [Finset.sum_congr rfl fun a _ => hK1 a b, ← Finset.mul_sum, hK1row, mul_one]
  have inv2 : ∀ c, ∑ b, π b.1 b.2 * K2 b c = π c.1 c.2 := by
    intro c
    rw [Finset.sum_congr rfl fun b _ => hK2 b c, ← Finset.mul_sum, hK2row, mul_one]
  refine ⟨hK1, hK2, hKR, ?_⟩
  intro c
  calc ∑ a, π a.1 a.2 * KSys a c
      = ∑ b, (∑ a, π a.1 a.2 * K1 a b) * K2 b c := by
        simp only [KSys, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b, π b.1 b.2 * K2 b c := Finset.sum_congr rfl fun b _ => by rw [inv1 b]
    _ = π c.1 c.2 := inv2 c

/-! ### O7 -/

theorem slice_sampling_auxiliary_reversible_psd : SliceSamplingAuxiliaryReversiblePsdProp := by
  intro n U π m hπ _hm hsum hM M K
  have hMne : ∀ u, M u ≠ 0 := fun u => (hM u).ne'
  have hMdef : ∀ u, M u = ∑ i, m i u := fun u => rfl
  have e : ∀ i j, π i * K i j = ∑ u, m i u * m j u / M u := by
    intro i j
    have hπi := (hπ i).ne'
    show π i * ∑ u, m i u / π i * (m j u / M u) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hMu := hMne u
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show ∑ j, ∑ u, m i u / π i * (m j u / M u) = 1
    rw [Finset.sum_comm]
    have h : ∀ u, ∑ j, m i u / π i * (m j u / M u) = m i u / π i := fun u => by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← hMdef, div_self (hMne u), mul_one]
    rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.sum_div, hsum, div_self (hπ i).ne']
  · intro i j
    rw [e, e]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro f
    have h1 : ∀ i, π i * f i * ∑ j, K i j * f j =
        ∑ u, (m i u * f i) * (∑ j, m j u * f j) / M u := by
      intro i
      have hπi := (hπ i).ne'
      show π i * f i * ∑ j, (∑ u, m i u / π i * (m j u / M u)) * f j = _
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
      have hMu := hMne u
      field_simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_nonneg fun u _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_nonneg (mul_self_nonneg _) (hM u).le

/-! ### O8 -/

theorem em_monotone_marginal_log_likelihood : EmMonotoneMarginalLogLikelihoodProp := by
  intro Z pOld pNew hZ hO hN LOld LNew q
  have : Nonempty (Fin Z) := ⟨⟨0, hZ⟩⟩
  have hLO : 0 < LOld := Finset.sum_pos (fun z _ => hO z) Finset.univ_nonempty
  have hLN : 0 < LNew := Finset.sum_pos (fun z _ => hN z) Finset.univ_nonempty
  have hq1 : ∑ z, q z = 1 := by
    show ∑ z, pOld z / LOld = 1
    rw [← Finset.sum_div]
    exact div_self hLO.ne'
  have hr1 : ∑ z, pNew z / LNew = 1 := by
    rw [← Finset.sum_div]
    exact div_self hLN.ne'
  have hqpos : ∀ z, 0 < q z := fun z => div_pos (hO z) hLO
  have hl : ∀ z, Real.log (q z / (pNew z / LNew)) =
      Real.log (pOld z) - Real.log LOld - (Real.log (pNew z) - Real.log LNew) := by
    intro z
    show Real.log ((pOld z / LOld) / (pNew z / LNew)) = _
    rw [Real.log_div (div_pos (hO z) hLO).ne' (div_pos (hN z) hLN).ne',
      Real.log_div (hO z).ne' hLO.ne', Real.log_div (hN z).ne' hLN.ne']
  have part1 : Real.log LNew - Real.log LOld =
      (∑ z, q z * Real.log (pNew z) - ∑ z, q z * Real.log (pOld z)) +
        ∑ z, q z * Real.log (q z / (pNew z / LNew)) := by
    have : ∑ z, q z * Real.log (q z / (pNew z / LNew)) =
        ∑ z, q z * Real.log (pOld z) - ∑ z, q z * Real.log (pNew z) +
          (Real.log LNew - Real.log LOld) * ∑ z, q z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [hl z]; ring
    rw [this, hq1]
    ring
  refine ⟨part1, ?_⟩
  intro hQ
  have hpt : ∀ z, q z - pNew z / LNew ≤ q z * Real.log (q z / (pNew z / LNew)) := by
    intro z
    have hqz := hqpos z
    have hr : 0 < pNew z / LNew := div_pos (hN z) hLN
    have h := Real.log_le_sub_one_of_pos (div_pos hr hqz)
    rw [Real.log_div hr.ne' hqz.ne'] at h
    rw [Real.log_div hqz.ne' hr.ne']
    have hm : q z * ((pNew z / LNew) / q z - 1) = pNew z / LNew - q z := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hqz.le]
  have hKL : 0 ≤ ∑ z, q z * Real.log (q z / (pNew z / LNew)) := by
    have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    rw [Finset.sum_sub_distrib, hq1, hr1, sub_self] at this
    exact this
  linarith

#print axioms coupling_tv_inequality_finite
#print axioms reversible_two_step_psd_and_var_contraction
#print axioms lazy_reversible_kernel_psd
#print axioms dobrushin_n_step_tv_contraction
#print axioms cheeger_indicator_dirichlet_identity
#print axioms gibbs_two_block_invariance
#print axioms slice_sampling_auxiliary_reversible_psd
#print axioms em_monotone_marginal_log_likelihood

end CascadeVNext.Phase3MCMCErgodic
