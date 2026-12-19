import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Quantitative SBC Finite Identities, No-Evaluator Limit, and Contest Certificates

Mechanizes the finite algebraic, combinatorial, and dual-certificate components of
Paper 20 (*Quantitative Simulation-Based Calibration with One Simulated Truth*):

1. **Empirical CDF risk, rank lower score (Proposition 4), and no-evaluator 1/8 limit
   (Proposition 5):**
   - Exact decomposition `expected_rankScore_eq` relating the single-truth rank score `S_1`
     to the CDF risk `R_N(u)` for any vector `u : Fin N → ℝ`.
   - `cdfRisk_bounds` (`0 ≤ R_N(u) ≤ 1/3`), `singleTruth_bias_bounds` (`|E S_1 - 1/8 - R| ≤ 1/8`),
     `rankLowerScore_gap` and `rankLowerScore_ge` (Proposition 4).
   - `prop5_upper`: clipping contraction + Popoviciu variance bound yielding the
     `1/8 + 1/(8 * √J)` finite-sample L1 error ceiling (Proposition 5, part 1).
   - `prop5_lower_lecam`: exact `K`-block hidden-bit transcript law, collision-free
     indistinguishability (`model2Law = model1Law` on injective block sequences),
     TV bound `≤ J*(J-1)/(2*K)`, and Le Cam two-point lower bound
     `≥ (1/8) * (1 - J*(J-1)/(2*K))` (Proposition 5, part 2).
2. **Theorem 3 positive-monomial cone certificate:**
   - Exact moments `0, 0, 168, 0, 0, 27384/25` and universal nonnegativity for all `k : ℕ`.
3. **Appendix E finite contest sufficiency and certified LP separation:**
   - Exact Fisher–Neyman sufficiency factorization `contest_string_factorization`,
     marginal count law `contest_marginal_law` (summing to `1`), `k`-independence of
     conditional transcript weights `contest_conditional_indep_of_k`, and exact
     sufficiency reduction `contest_sufficiency_reduction` for arbitrary bounded scores.
   - General LP weak duality `lp_weak_duality` plus kernel-verified rational certificates
     proving that every nonnegative score in `[0, 1]` incurs worst-case bias `> 52819 / 10^7`
     while an explicit signed score in `[-1, 1]` achieves worst-case bias `< 40217 / 10^7`
     across all `k ∈ {0, ..., 200}`.
-/

open Finset

namespace Foundations.QuantitativeSbc

/-! ## Computable kernel certificates for the finite contest (`J = 6400, H = 4, m = 65`) -/

section ComputableCertificates

def fChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private lemma fChoose_eq (n k : ℕ) : fChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def C6400 : ℕ := fChoose 6400 65

def contestNumNat (k b : ℕ) : ℕ :=
  fChoose k b * fChoose (6400 - k) (65 - b) * (65 + 4 * b) * 6400

def lossNumNat (k : ℕ) : ℕ :=
  max (400 * (6400 + 4 * k)) (k * (27600 - 4 * k))

def dual0Div6400 : ℕ := 6640 * 6800 * 6968 * 7200
def dual0Div6640 : ℕ := 6400 * 6800 * 6968 * 7200
def dual0Div6800 : ℕ := 6400 * 6640 * 6968 * 7200
def dual0Div6968 : ℕ := 6400 * 6640 * 6800 * 7200
def dual0Div7200 : ℕ := 6400 * 6640 * 6800 * 6968

def dual0Den : ℕ := 6400 * 6640 * 6800 * 6968 * 7200

def dual0AdjScaled (b : ℕ) : ℤ :=
  51588879 * (contestNumNat 0 b : ℤ) * (dual0Div6400 : ℤ) +
  (-418105634) * (contestNumNat 60 b : ℤ) * (dual0Div6640 : ℤ) +
  810132082 * (contestNumNat 100 b : ℤ) * (dual0Div6800 : ℤ) +
  (-574178653) * (contestNumNat 142 b : ℤ) * (dual0Div6968 : ℤ) +
  138279038 * (contestNumNat 200 b : ℤ) * (dual0Div7200 : ℤ)

def sumPow2 (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

def sumNegAdj0 : ℤ :=
  sumPow2 (fun b => min 0 (dual0AdjScaled b)) 6 0 +
    min 0 (dual0AdjScaled 64) + min 0 (dual0AdjScaled 65)

def wLossScaled0 : ℤ :=
  51588879 * (lossNumNat 0 : ℤ) * (dual0Div6400 : ℤ) +
  (-418105634) * (lossNumNat 60 : ℤ) * (dual0Div6640 : ℤ) +
  810132082 * (lossNumNat 100 : ℤ) * (dual0Div6800 : ℤ) +
  (-574178653) * (lossNumNat 142 : ℤ) * (dual0Div6968 : ℤ) +
  138279038 * (lossNumNat 200 : ℤ) * (dual0Div7200 : ℤ)

def wPos0 : ℤ := 51588879 + 810132082 + 138279038

private theorem dual0_kernel_cert :
    52819 * wPos0 * 6800 * 65 * (C6400 : ℤ) * (dual0Den : ℤ) <
    10000000 * (6800 * sumNegAdj0 - 65 * (C6400 : ℤ) * wLossScaled0) := by
  decide

def signedRawInt : ℕ → ℤ
  | 0 => 58823529
  | 1 => 98440581
  | 2 => -117324232
  | 3 => 194246507
  | 4 => 1000000000
  | 5 => -185931105
  | 15 => 1000000000
  | _ => -1000000000

def activeSignedSumNat (k : ℕ) : ℕ :=
  contestNumNat k 0 * 1058823529 +
  contestNumNat k 1 * 1098440581 +
  contestNumNat k 2 * 882675768 +
  contestNumNat k 3 * 1194246507 +
  contestNumNat k 4 * 2000000000 +
  contestNumNat k 5 * 814068895 +
  contestNumNat k 15 * 2000000000

def checkSignedOne (c : ℕ) (k : ℕ) : Bool :=
  let z : ℤ := 6400 + 4 * k
  let baseDen : ℤ := 65 * (c : ℤ) * z
  let etNum : ℤ := 99999999 * (activeSignedSumNat k : ℤ) - 99999998000000000 * baseDen
  let diffNum : ℤ := 6800 * etNum - (lossNumNat k : ℤ) * 100000000000000000 * 65 * (c : ℤ)
  let ubNum : ℤ := 40217 * 6800 * 10000000000 * baseDen
  (0 ≤ diffNum) && (diffNum < ubNum)

def allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

private theorem signed_primal_kernel_cert :
    (let c := C6400
     allPow2 (checkSignedOne c) 7 0 &&
     allPow2 (checkSignedOne c) 6 128 &&
     allPow2 (checkSignedOne c) 3 192 &&
     checkSignedOne c 200) = true := by
  decide

end ComputableCertificates

noncomputable section

/-! ## Section 1: Empirical CDF risk, Proposition 4, and Proposition 5 -/

def midpoint (N : ℕ) (i : Fin N) : ℝ :=
  (2 * (i : ℝ) + 1) / (2 * (N : ℝ))

def cN (N : ℕ) : ℝ := 1 / (12 * (N : ℝ) ^ 2)

def cdfRisk {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  cN N + (∑ i : Fin N, (u i - midpoint N i) ^ 2) / (N : ℝ)

def rankScore (N j : ℕ) : ℝ :=
  1 / 12 + ((j : ℝ) / (N : ℝ) - 1 / 2) ^ 2

def rankLowerScore (η : ℝ) (N j : ℕ) : ℝ :=
  η * (rankScore N j - (2 + η) / 12) + (1 - η) ^ 2 * cN N

/-- Step vector with `j` leading zeros and `N - j` trailing ones. -/
def stepVector (N j : ℕ) (i : Fin N) : ℝ :=
  if (i : ℕ) < j then 0 else 1

/-- Extended cut values `v_0 = 0, v_1 = u_0, ..., v_N = u_{N-1}, v_{N+1} = 1`. -/
def extCut {N : ℕ} (u : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h0 : k = 0 then 0
  else if h : k ≤ N then u ⟨k - 1, by omega⟩
  else 1

/-- Rank probability mass `w_j = v_{j+1} - v_j` for `j ∈ {0, ..., N}`. -/
def stepWeight {N : ℕ} (u : Fin N → ℝ) (j : ℕ) : ℝ :=
  extCut u (j + 1) - extCut u j

private lemma sum_nat_cast_range (n : ℕ) :
    (∑ i ∈ range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_nat_sq_range (n : ℕ) :
    (∑ i ∈ range n, (i : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_midpoint_identity {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin N, midpoint N i * (1 - midpoint N i)) / (N : ℝ) = 1 / 6 + cN N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold midpoint
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) * (1 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))))]
  have hterm (i : ℕ) :
      ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) * (1 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) =
      ((2 * (N : ℝ) - 1) / (4 * (N : ℝ) ^ 2)) +
      ((N : ℝ) - 1) / (N : ℝ) ^ 2 * (i : ℝ) -
      (1 / (N : ℝ) ^ 2) * (i : ℝ) ^ 2 := by
    field_simp
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, sum_nat_cast_range, sum_nat_sq_range]
  unfold cN
  field_simp
  ring

private lemma sum_half_sub_midpoint_sq {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin N, (1 / 2 - midpoint N i) ^ 2) / (N : ℝ) = 1 / 12 - cN N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : ∀ i : Fin N,
      (1 / 2 - midpoint N i) ^ 2 = 1 / 4 - midpoint N i * (1 - midpoint N i) := by
    intro i; ring
  simp_rw [hsplit, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hN', sum_midpoint_identity hN]
  ring

/-- For a step vector with `j` leading zeros, the midpoint CDF risk equals `rankScore N j`. -/
theorem stepVector_risk {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    cdfRisk (stepVector N j) = rankScore N j := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold cdfRisk rankScore
  have hsplit :
      (∑ i : Fin N, (stepVector N j i - midpoint N i) ^ 2) =
      (∑ i ∈ range j, (0 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) ^ 2) +
      (∑ i ∈ Ico j N, (1 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) ^ 2) := by
    unfold stepVector midpoint
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      ((if i < j then (0 : ℝ) else 1) - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) ^ 2)]
    rw [← sum_range_add_sum_Ico _ hj]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (mem_range.mp hi)]
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)]
  rw [hsplit]
  have h1 : ∀ i : ℕ,
      (0 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 =
      (1 / (4 * (N : ℝ) ^ 2)) + (1 / (N : ℝ) ^ 2) * (i : ℝ) +
      (1 / (N : ℝ) ^ 2) * (i : ℝ) ^ 2 := by
    intro i; field_simp; ring
  have h2 : ∀ i : ℕ,
      (1 - (2 * (i : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 =
      ((2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2)) -
      ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) * (i : ℝ) +
      (1 / (N : ℝ) ^ 2) * (i : ℝ) ^ 2 := by
    intro i; field_simp; ring
  have hIco : ∀ f : ℕ → ℝ, ∑ i ∈ Ico j N, f i = (∑ i ∈ range N, f i) - ∑ i ∈ range j, f i := by
    intro f
    linarith [sum_range_add_sum_Ico f hj]
  simp_rw [h1, h2, hIco, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, sum_nat_cast_range, sum_nat_sq_range]
  unfold cN
  field_simp
  ring

theorem rankScore_bounds {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    1 / 12 ≤ rankScore N j ∧ rankScore N j ≤ 1 / 3 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj' : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hdiv : 0 ≤ (j : ℝ) / N ∧ (j : ℝ) / N ≤ 1 :=
    ⟨by positivity, (div_le_one hN').mpr hj'⟩
  have hsq : ((j : ℝ) / N - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [hdiv.1, hdiv.2]
  unfold rankScore
  exact ⟨by linarith [sq_nonneg ((j : ℝ) / N - 1 / 2)], by linarith⟩

theorem stepWeight_nonneg {N : ℕ} {u : Fin N → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hmono : Monotone u) (j : ℕ) :
    0 ≤ stepWeight u j := by
  unfold stepWeight extCut
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte, sub_zero]
    split_ifs with h
    · exact hu0 _
    · norm_num
  · by_cases hj1 : j + 1 ≤ N
    · have hjN : j ≤ N := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hj1, hj0, hjN]
      exact sub_nonneg.mpr (hmono (show (⟨j - 1, by omega⟩ : Fin N) ≤ ⟨j, by omega⟩ by
        simp only [Fin.mk_le_mk]; omega))
    · by_cases hjN : j ≤ N
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hj1, hj0, hjN]
        exact sub_nonneg.mpr (hu1 _)
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hj1, hj0, hjN,
          sub_self, le_rfl]

theorem sum_stepWeight {N : ℕ} (u : Fin N → ℝ) :
    ∑ j ∈ range (N + 1), stepWeight u j = 1 := by
  unfold stepWeight
  rw [sum_range_sub (extCut u) (N + 1)]
  unfold extCut
  simp

private lemma sum_stepWeight_stepVector {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    ∑ j ∈ range (N + 1), stepWeight u j * stepVector N j i = u i := by
  have hi : (i : ℕ) + 1 ≤ N + 1 := by omega
  rw [← sum_range_add_sum_Ico _ hi]
  have hleft :
      ∑ j ∈ range ((i : ℕ) + 1), stepWeight u j * stepVector N j i =
      ∑ j ∈ range ((i : ℕ) + 1), stepWeight u j := by
    refine sum_congr rfl fun j hj => ?_
    have hlt : ¬ (i : ℕ) < j := by
      have := mem_range.mp hj
      omega
    simp [stepVector, hlt]
  have hright : ∑ j ∈ Ico ((i : ℕ) + 1) (N + 1), stepWeight u j * stepVector N j i = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hlt : (i : ℕ) < j := by
      have := (mem_Ico.mp hj).1
      omega
    simp [stepVector, hlt]
  rw [hleft, hright, add_zero]
  unfold stepWeight
  rw [sum_range_sub (extCut u) ((i : ℕ) + 1)]
  unfold extCut
  have h2 : (i : ℕ) + 1 ≤ N := i.isLt
  simp [h2]

/-- Exact variance decomposition of the single-truth rank score around the CDF risk. -/
theorem expected_rankScore_eq {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    ∑ j ∈ range (N + 1), stepWeight u j * rankScore N j =
      cdfRisk u + (∑ i : Fin N, u i * (1 - u i)) / (N : ℝ) := by
  have hstep :
      ∑ j ∈ range (N + 1), stepWeight u j * rankScore N j =
      ∑ j ∈ range (N + 1), stepWeight u j * cdfRisk (stepVector N j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [stepVector_risk hN (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [hstep]
  unfold cdfRisk
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_stepWeight, one_mul, mul_div_assoc',
    ← sum_div, mul_sum]
  rw [sum_comm]
  have hcoord (i : Fin N) :
      ∑ j ∈ range (N + 1), stepWeight u j * (stepVector N j i - midpoint N i) ^ 2 =
      (u i - midpoint N i) ^ 2 + u i * (1 - u i) := by
    have hbit (j : ℕ) :
        (stepVector N j i - midpoint N i) ^ 2 =
        (1 - 2 * midpoint N i) * stepVector N j i + midpoint N i ^ 2 := by
      unfold stepVector
      split_ifs <;> ring
    simp_rw [hbit, mul_add, sum_add_distrib, mul_left_comm (stepWeight u _), ← mul_sum,
      ← sum_mul, sum_stepWeight_stepVector u i, sum_stepWeight]
    ring
  simp_rw [hcoord, sum_add_distrib, add_div]
  ring

theorem cdfRisk_bounds {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hmono : Monotone u) :
    0 ≤ cdfRisk u ∧ cdfRisk u ≤ 1 / 3 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · unfold cdfRisk cN
    have h1 : 0 ≤ ∑ i : Fin N, (u i - midpoint N i) ^ 2 :=
      sum_nonneg fun i _ => sq_nonneg _
    positivity
  · have hE := expected_rankScore_eq hN u
    have hvar : 0 ≤ (∑ i : Fin N, u i * (1 - u i)) / (N : ℝ) :=
      div_nonneg (sum_nonneg fun i _ => mul_nonneg (hu0 i) (sub_nonneg.mpr (hu1 i))) hN'.le
    have hupper : ∑ j ∈ range (N + 1), stepWeight u j * rankScore N j ≤ 1 / 3 := by
      calc
        _ ≤ ∑ j ∈ range (N + 1), stepWeight u j * (1 / 3) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (rankScore_bounds hN (Nat.lt_succ_iff.mp (mem_range.mp hj))).2
            (stepWeight_nonneg hu0 hu1 hmono j)
        _ = 1 / 3 := by rw [← sum_mul, sum_stepWeight, one_mul]
    linarith

theorem singleTruth_bias_bounds {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    let E1 := ∑ j ∈ range (N + 1), stepWeight u j * rankScore N j
    0 ≤ E1 - cdfRisk u ∧ E1 - cdfRisk u ≤ 1 / 4 ∧ |E1 - 1 / 8 - cdfRisk u| ≤ 1 / 8 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE := expected_rankScore_eq hN u
  have hlow : 0 ≤ (∑ i : Fin N, u i * (1 - u i)) / (N : ℝ) :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (hu0 i) (sub_nonneg.mpr (hu1 i))) hN'.le
  have hhigh : (∑ i : Fin N, u i * (1 - u i)) / (N : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hN']
    calc
      ∑ i : Fin N, u i * (1 - u i) ≤ ∑ _ : Fin N, (1 / 4 : ℝ) :=
        sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - 1 / 2)]
      _ = 1 / 4 * N := by simp [mul_comm]
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Proposition 4: exact gap between CDF risk and the rank lower score `L_η`. -/
theorem rankLowerScore_gap {N : ℕ} (hN : 0 < N) (η : ℝ) (u : Fin N → ℝ) :
    cdfRisk u - ∑ j ∈ range (N + 1), stepWeight u j * rankLowerScore η N j =
      (∑ i : Fin N, (u i - midpoint N i - η * (1 / 2 - midpoint N i)) ^ 2) / (N : ℝ) := by
  have hsumL :
      ∑ j ∈ range (N + 1), stepWeight u j * rankLowerScore η N j =
      η * ((∑ j ∈ range (N + 1), stepWeight u j * rankScore N j) - (2 + η) / 12) +
      (1 - η) ^ 2 * cN N := by
    unfold rankLowerScore
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm (stepWeight u _) η,
      ← mul_sum, ← sum_mul, sum_stepWeight, one_mul]
  rw [hsumL, expected_rankScore_eq hN u]
  have hpt (i : Fin N) :
      (u i - midpoint N i - η * (1 / 2 - midpoint N i)) ^ 2 =
      (u i - midpoint N i) ^ 2 -
      η * (u i - midpoint N i) ^ 2 -
      η * (u i * (1 - u i)) +
      η * (midpoint N i * (1 - midpoint N i)) +
      η ^ 2 * (1 / 2 - midpoint N i) ^ 2 := by ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc,
    sum_midpoint_identity hN, sum_half_sub_midpoint_sq hN]
  unfold cdfRisk
  ring

theorem rankLowerScore_ge {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) {η : ℝ} (hη : 0 ≤ η) :
    -(η * (1 + η) / 12) ≤ rankLowerScore η N j := by
  have h1 := (rankScore_bounds hN hj).1
  have hc : 0 ≤ (1 - η) ^ 2 * cN N := by
    unfold cN
    positivity
  unfold rankLowerScore
  nlinarith

/-- Clipping to `[0, 1/3]` is a contraction toward any point in `[0, 1/3]`. -/
def clipRisk (x : ℝ) : ℝ := min (1 / 3) (max 0 x)

theorem clipRisk_contraction {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) :
    |clipRisk x - r| ≤ |x - r| := by
  unfold clipRisk
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_left hx0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right hx0]
    rcases le_total x (1 / 3) with hx1 | hx1
    · rw [min_eq_right hx1]
    · rw [min_eq_left hx1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Popoviciu's inequality on `[1/12, 1/3]`: any finite-law random variable in `[1/12, 1/3]`
has variance at most `1/64`. -/
theorem popoviciu_bound {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hX : ∀ ω, 1 / 12 ≤ X ω ∧ X ω ≤ 1 / 3) :
    let μ := ∑ ω, p ω * X ω
    ∑ ω, p ω * (X ω - μ) ^ 2 ≤ 1 / 64 := by
  intro μ
  have hvar :
      ∑ ω, p ω * (X ω - μ) ^ 2 =
      (∑ ω, p ω * (X ω - 5 / 24) ^ 2) - (μ - 5 / 24) ^ 2 := by
    have hpt (ω : Ω) :
        p ω * (X ω - μ) ^ 2 =
        p ω * (X ω - 5 / 24) ^ 2 - 2 * (μ - 5 / 24) * (p ω * X ω) +
        (μ ^ 2 - (5 / 24) ^ 2) * p ω := by ring
    have hmu : ∑ ω, p ω * X ω = μ := rfl
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmu, hsum]
    ring
  rw [hvar]
  have hbd : ∑ ω, p ω * (X ω - 5 / 24) ^ 2 ≤ 1 / 64 := by
    calc
      _ ≤ ∑ ω, p ω * (1 / 64 : ℝ) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        nlinarith [(hX ω).1, (hX ω).2]
      _ = 1 / 64 := by rw [← sum_mul, hsum, one_mul]
  linarith [sq_nonneg (μ - 5 / 24)]

/-- Finite Cauchy–Schwarz: `E|X - μ| ≤ √(Var X)`. -/
theorem mean_abs_dev_le_sqrt_var {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) (μ : ℝ) :
    ∑ ω, p ω * |X ω - μ| ≤ Real.sqrt (∑ ω, p ω * (X ω - μ) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun ω => Real.sqrt (p ω)) (fun ω => Real.sqrt (p ω) * |X ω - μ|)
  have hlhs :
      ∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * |X ω - μ|) =
      ∑ ω : Ω, p ω * |X ω - μ| := by
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp ω)]
  have hrhs1 : ∑ ω : Ω, Real.sqrt (p ω) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hp _), hsum]
  have hrhs2 :
      ∑ ω : Ω, (Real.sqrt (p ω) * |X ω - μ|) ^ 2 =
      ∑ ω : Ω, p ω * (X ω - μ) ^ 2 := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp _), sq_abs]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

/-- Proposition 5, part 1 (finite-law statement): if `Sbar` has mean `μ` within `1/8` of
`r + 1/8` (`r ∈ [0, 1/3]`) and variance at most `1/(64 * J)`, then clipping `Sbar - 1/8` to
`[0, 1/3]` achieves L1 error at most `1/8 + 1/(8 * √J)`. -/
theorem prop5_upper {Ω : Type*} [Fintype Ω] {p Sbar : Ω → ℝ} {r : ℝ} {J : ℕ}
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3)
    (hbias : |(∑ ω, p ω * Sbar ω) - 1 / 8 - r| ≤ 1 / 8)
    (hvar : ∑ ω, p ω * (Sbar ω - ∑ ω', p ω' * Sbar ω') ^ 2 ≤ 1 / (64 * (J : ℝ))) :
    ∑ ω, p ω * |clipRisk (Sbar ω - 1 / 8) - r| ≤ 1 / 8 + 1 / (8 * Real.sqrt J) := by
  let μ := ∑ ω, p ω * Sbar ω
  have h1 :
      ∑ ω, p ω * |clipRisk (Sbar ω - 1 / 8) - r| ≤
      ∑ ω, p ω * |Sbar ω - μ| + |μ - 1 / 8 - r| := by
    calc
      _ ≤ ∑ ω, p ω * |Sbar ω - 1 / 8 - r| :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (clipRisk_contraction hr0 hr1) (hp ω)
      _ ≤ ∑ ω, p ω * (|Sbar ω - μ| + |μ - 1 / 8 - r|) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        have : Sbar ω - 1 / 8 - r = (Sbar ω - μ) + (μ - 1 / 8 - r) := by ring
        rw [this]
        exact abs_add_le _ _
      _ = (∑ ω, p ω * |Sbar ω - μ|) + |μ - 1 / 8 - r| := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
  have h2 : ∑ ω, p ω * |Sbar ω - μ| ≤ 1 / (8 * Real.sqrt J) := by
    have hcs := mean_abs_dev_le_sqrt_var (X := Sbar) hp hsum μ
    have hsq : Real.sqrt (1 / (64 * (J : ℝ))) = 1 / (8 * Real.sqrt J) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
        show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact hcs.trans ((Real.sqrt_le_sqrt hvar).trans_eq hsq)
  linarith

/-! ### Proposition 5, part 2: Exact `K`-block hidden-bit transcript law and Le Cam floor -/

/-- Exact CDF risk at `N = 1`: model 1 (`u = 1/2`) has risk `1/12`; model 2 (`u ∈ {0, 1}`)
has risk `1/3`. -/
theorem noEvaluator_endpoint_risks :
    cdfRisk (fun _ : Fin 1 => (1 / 2 : ℝ)) = 1 / 12 ∧
    cdfRisk (fun _ : Fin 1 => (0 : ℝ)) = 1 / 3 ∧
    cdfRisk (fun _ : Fin 1 => (1 : ℝ)) = 1 / 3 := by
  unfold cdfRisk cN midpoint
  norm_num

/-- Transcript space for `J` independent draws of `(z_j, k_j, b_j)` with `K` blocks. -/
abbrev Transcript (K J : ℕ) := Fin J → Bool × Fin K × Bool

/-- Model 1 law: `z_j, k_j, b_j` are i.i.d. uniform. -/
def model1Law (K J : ℕ) (_ : Transcript K J) : ℝ :=
  (1 / (4 * (K : ℝ))) ^ J

/-- Model 2 law averaged over a uniformly random hidden bit table `s : Fin K → Bool`,
where `b_j = xor z_j (s k_j)`. -/
def model2Law (K J : ℕ) (τ : Transcript K J) : ℝ :=
  (1 / (2 * (K : ℝ))) ^ J *
    ((∑ s : Fin K → Bool, if ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1) then (1 : ℝ) else 0) /
      (2 : ℝ) ^ K)

private lemma card_matching_tables_of_injective {K J : ℕ} (τ : Transcript K J)
    (hinj : Function.Injective (fun j : Fin J => (τ j).2.1)) :
    (univ.filter (fun s : Fin K → Bool =>
      ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card * 2 ^ J = 2 ^ K := by
  let S : Finset (Fin K) := univ.image (fun j : Fin J => (τ j).2.1)
  have hScard : S.card = J := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hScompl : (univ \ S).card + J = K := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hScard]
    have hJK : J ≤ K := by
      have := card_le_univ S
      rw [hScard, Fintype.card_fin] at this
      exact this
    omega
  let target (k : Fin K) : Bool :=
    if hk : k ∈ S then
      let j := (mem_image.mp hk).choose
      xor (τ j).1 (τ j).2.2
    else false
  have htarget_spec (j : Fin J) : target (τ j).2.1 = xor (τ j).1 (τ j).2.2 := by
    have hk : (τ j).2.1 ∈ S := mem_image_of_mem _ (mem_univ j)
    unfold target
    rw [dite_eq_left hk]
    have hj : (mem_image.mp hk).choose = j := hinj (mem_image.mp hk).choose_spec.2
    rw [hj]
  have hmatch_iff (s : Fin K → Bool) :
      (∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1)) ↔
      (∀ k ∈ S, s k = target k) := by
    constructor
    · intro h k hk
      obtain ⟨j, _, rfl⟩ := mem_image.mp hk
      rw [htarget_spec j]
      have hj := h j
      revert hj
      cases (τ j).1 <;> cases (τ j).2.2 <;> cases s (τ j).2.1 <;> simp
    · intro h j
      have hs := h (τ j).2.1 (mem_image_of_mem _ (mem_univ j))
      rw [hs, htarget_spec j]
      cases (τ j).1 <;> cases (τ j).2.2 <;> simp
  let e : {s : Fin K → Bool // ∀ k ∈ S, s k = target k} ≃ ({k : Fin K // k ∉ S} → Bool) :=
    { toFun := fun s x => s.1 x.1
      invFun := fun f =>
        ⟨fun k => if hk : k ∈ S then target k else f ⟨k, hk⟩,
         fun k hk => by simp [hk]⟩
      left_inv := fun s => by
        ext k
        by_cases hk : k ∈ S
        · simp [hk, s.2 k hk]
        · simp [hk]
      right_inv := fun f => by
        ext x
        simp [x.2] }
  have hcard1 :
      (univ.filter (fun s : Fin K → Bool =>
        ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card =
      Fintype.card {s : Fin K → Bool // ∀ k ∈ S, s k = target k} := by
    rw [Fintype.card_subtype]
    congr 1
    ext s
    simp [hmatch_iff]
  rw [hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  have hcompl_card : Fintype.card {k : Fin K // k ∉ S} = (univ \ S).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext k
    simp
  rw [hcompl_card, ← pow_add, hScompl]

/-- On every collision-free transcript, model 2 has the exact same probability as model 1. -/
theorem model2Law_eq_model1Law_of_injective {K J : ℕ} (hK : 0 < K) (τ : Transcript K J)
    (hinj : Function.Injective (fun j : Fin J => (τ j).2.1)) :
    model2Law K J τ = model1Law K J τ := by
  unfold model2Law model1Law
  have hsum :
      (∑ s : Fin K → Bool,
        if ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1) then (1 : ℝ) else 0) =
      ((univ.filter (fun s : Fin K → Bool =>
        ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card : ℝ) := by
    rw [sum_boole]
  rw [hsum]
  have hcard :
      ((univ.filter (fun s : Fin K → Bool =>
        ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card : ℝ) * (2 : ℝ) ^ J =
      (2 : ℝ) ^ K := by
    exact_mod_cast card_matching_tables_of_injective τ hinj
  have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
  have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hfrac :
      ((univ.filter (fun s : Fin K → Bool =>
        ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card : ℝ) / (2 : ℝ) ^ K =
      (1 / (2 : ℝ)) ^ J := by
    rw [div_eq_iff h2K, one_div, inv_pow, ← hcard, mul_comm _ ((2 : ℝ) ^ J), ← mul_assoc,
      inv_mul_cancel₀ h2J, one_mul]
  rw [hfrac, ← mul_pow]
  congr 1
  field_simp
  ring

theorem model1Law_nonneg (K J : ℕ) (τ : Transcript K J) : 0 ≤ model1Law K J τ := by
  unfold model1Law
  positivity

theorem model2Law_nonneg (K J : ℕ) (τ : Transcript K J) : 0 ≤ model2Law K J τ := by
  unfold model2Law
  refine mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun s _ => ?_) (by positivity))
  split_ifs <;> norm_num

theorem model1Law_sum_one {K : ℕ} (hK : 0 < K) (J : ℕ) :
    ∑ τ : Transcript K J, model1Law K J τ = 1 := by
  unfold model1Law
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  rw [← mul_pow]
  have h1 : (2 * ((K : ℝ) * 2)) * (1 / (4 * (K : ℝ))) = 1 := by field_simp; ring
  rw [h1, one_pow]

theorem model2Law_sum_one {K : ℕ} (hK : 0 < K) (J : ℕ) :
    ∑ τ : Transcript K J, model2Law K J τ = 1 := by
  unfold model2Law
  rw [← mul_sum, ← sum_div, sum_comm]
  have hinner (s : Fin K → Bool) :
      (∑ τ : Transcript K J,
        if ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1) then (1 : ℝ) else 0) =
      (2 * (K : ℝ)) ^ J := by
    rw [sum_boole]
    let e : {τ : Transcript K J // ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1)} ≃
        (Fin J → Bool × Fin K) :=
      { toFun := fun τ j => ((τ.1 j).1, (τ.1 j).2.1)
        invFun := fun f =>
          ⟨fun j => ((f j).1, (f j).2, xor (f j).1 (s (f j).2)), fun j => rfl⟩
        left_inv := fun τ => by
          ext j
          · rfl
          · rfl
          · exact (τ.2 j).symm
        right_inv := fun f => rfl }
    have hcard :
        (univ.filter (fun τ : Transcript K J =>
          ∀ j : Fin J, (τ j).2.2 = xor (τ j).1 (s (τ j).2.1))).card =
        (2 * K) ^ J := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    rw [hcard]
    push_cast
    rfl
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  rw [mul_div_cancel_left₀ _ h2K, ← mul_pow]
  have h1 : (1 / (2 * (K : ℝ))) * (2 * (K : ℝ)) = 1 := by field_simp
  rw [h1, one_pow]

/-- Union bound on the probability of a block repeat among `J` uniform draws from `Fin K`. -/
theorem collision_prob_le {K : ℕ} (hK : 0 < K) (J : ℕ) :
    (∑ τ : Transcript K J,
      if ¬ Function.Injective (fun j : Fin J => (τ j).2.1) then model1Law K J τ else 0) ≤
    (J : ℝ) * ((J : ℝ) - 1) / (2 * (K : ℝ)) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let pairs : Finset (Fin J × Fin J) := univ.filter (fun p => p.1 < p.2)
  have hcover (τ : Transcript K J) :
      (if ¬ Function.Injective (fun j : Fin J => (τ j).2.1) then model1Law K J τ else 0) ≤
      ∑ p ∈ pairs, if (τ p.1).2.1 = (τ p.2).2.1 then model1Law K J τ else 0 := by
    by_cases h : Function.Injective (fun j : Fin J => (τ j).2.1)
    · rw [ite_eq_right (not_not.mpr h)]
      exact sum_nonneg fun p _ => by
        split_ifs
        · exact model1Law_nonneg K J τ
        · exact le_rfl
    · rw [ite_eq_left h]
      unfold Function.Injective at h
      push Not at h
      obtain ⟨j1, j2, heq, hne⟩ := h
      have hpair : ∃ p ∈ pairs, (τ p.1).2.1 = (τ p.2).2.1 := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨(j1, j2), mem_filter.mpr ⟨mem_univ _, hlt⟩, heq⟩
        · exact ⟨(j2, j1), mem_filter.mpr ⟨mem_univ _, hlt⟩, heq.symm⟩
      obtain ⟨p0, hp0, heq0⟩ := hpair
      calc
        model1Law K J τ =
            (if (τ p0.1).2.1 = (τ p0.2).2.1 then model1Law K J τ else 0) := by
          rw [ite_eq_left heq0]
        _ ≤ ∑ p ∈ pairs, if (τ p.1).2.1 = (τ p.2).2.1 then model1Law K J τ else 0 :=
          single_le_sum
            (f := fun p : Fin J × Fin J =>
              if (τ p.1).2.1 = (τ p.2).2.1 then model1Law K J τ else 0)
            (fun p _ => by
              split_ifs
              · exact model1Law_nonneg K J τ
              · exact le_rfl) hp0
  calc
    _ ≤ ∑ τ : Transcript K J,
          ∑ p ∈ pairs, if (τ p.1).2.1 = (τ p.2).2.1 then model1Law K J τ else 0 :=
      sum_le_sum fun τ _ => hcover τ
    _ = ∑ p ∈ pairs, ∑ τ : Transcript K J,
          if (τ p.1).2.1 = (τ p.2).2.1 then model1Law K J τ else 0 := sum_comm
    _ = ∑ _ ∈ pairs, (1 / (K : ℝ)) := by
      refine sum_congr rfl fun p hp => ?_
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := hlt.ne
      unfold model1Law
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      let e : {τ : Transcript K J // (τ p.1).2.1 = (τ p.2).2.1} ≃
          (Bool × Bool) × ({j : Fin J // j ≠ p.2} → Bool × Fin K × Bool) :=
        { toFun := fun τ => (((τ.1 p.2).1, (τ.1 p.2).2.2), fun j => τ.1 j.1)
          invFun := fun x =>
            ⟨fun j =>
              if hj : j = p.2 then (x.1.1, (x.2 ⟨p.1, hne⟩).2.1, x.1.2)
              else x.2 ⟨j, hj⟩,
             by simp [hne]⟩
          left_inv := fun τ => by
            ext j
            · by_cases hj : j = p.2
              · subst hj; simp
              · simp [hj]
            · by_cases hj : j = p.2
              · subst hj; simp [τ.2]
              · simp [hj]
            · by_cases hj : j = p.2
              · subst hj; simp
              · simp [hj]
          right_inv := fun ⟨ab, f⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> simp
            · funext ⟨j, hj⟩
              simp [hj] }
      have hcard :
          (univ.filter (fun τ : Transcript K J => (τ p.1).2.1 = (τ p.2).2.1)).card =
          4 * (4 * K) ^ (J - 1) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin]
        have hsub : Fintype.card {j : Fin J // j ≠ p.2} = J - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hsub]
        ring
      have hJpos : 1 ≤ J := by
        have := p.2.isLt
        omega
      rw [hcard]
      push_cast
      have hpow : (1 / (4 * (K : ℝ))) ^ J =
          (1 / (4 * (K : ℝ))) * (1 / (4 * (K : ℝ))) ^ (J - 1) := by
        conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']
      rw [hpow]
      have hcancel : (4 * (K : ℝ)) ^ (J - 1) * (1 / (4 * (K : ℝ))) ^ (J - 1) = 1 := by
        rw [← mul_pow]
        have h1 : (4 * (K : ℝ)) * (1 / (4 * (K : ℝ))) = 1 := by field_simp
        rw [h1, one_pow]
      calc
        4 * (4 * (K : ℝ)) ^ (J - 1) * ((1 / (4 * (K : ℝ))) * (1 / (4 * (K : ℝ))) ^ (J - 1))
            = 4 * (1 / (4 * (K : ℝ))) *
                ((4 * (K : ℝ)) ^ (J - 1) * (1 / (4 * (K : ℝ))) ^ (J - 1)) := by ring
        _ = 1 / (K : ℝ) := by rw [hcancel]; field_simp
    _ = (pairs.card : ℝ) * (1 / (K : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ = (J : ℝ) * ((J : ℝ) - 1) / (2 * (K : ℝ)) := by
      have hpairs : (pairs.card : ℝ) = (J : ℝ) * ((J : ℝ) - 1) / 2 := by
        cases J with
        | zero =>
          have hemp : pairs = ∅ := by
            ext p
            exact Fin.elim0 p.1
          simp [hemp]
        | succ n =>
          have hcount : 2 * pairs.card = (n + 1) * n := by
            have hdisj :
                Disjoint (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2))
                  (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.2 < p.1)) := by
              rw [disjoint_filter]
              intro p _ h1 h2
              exact lt_asymm h1 h2
            have hsym :
                (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.2 < p.1)).card =
                  pairs.card := by
              refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
              · intro p hp
                exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
              · intro p1 _ p2 _ h
                exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro p hp
                exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
            have hunion :
                pairs ∪ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.2 < p.1) =
                univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2) := by
              ext p
              simp only [pairs, mem_union, mem_filter, mem_univ, true_and]
              exact lt_or_lt_iff_ne
            have hdiag :
                (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2)).card = n + 1 := by
              refine (card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_).trans (by simp)
              · intro p1 hp1 p2 hp2 h
                have h1 := (mem_filter.mp hp1).2
                have h2 := (mem_filter.mp hp2).2
                exact Prod.ext h (by rw [← h1, ← h2, h])
              · intro j _
                exact ⟨(j, j), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
            have hsplit :
                (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2)).card +
                (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2)).card =
                (n + 1) * (n + 1) := by
              rw [← card_union_of_disjoint (by
                rw [disjoint_filter]; intro p _ h1 h2; exact h1 h2)]
              have : (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2)) ∪
                  (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2)) = univ := by
                ext p
                simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
                exact ne_or_eq p.1 p.2
              rw [this, card_univ, Fintype.card_prod, Fintype.card_fin]
            have hne_card :
                (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2)).card =
                  2 * pairs.card := by
              rw [← hunion, card_union_of_disjoint hdisj, hsym, two_mul]
            rw [hne_card, hdiag] at hsplit
            nlinarith
          have hc : (2 : ℝ) * (pairs.card : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
            exact_mod_cast hcount
          push_cast at hc ⊢
          linarith
      rw [hpairs]
      field_simp

/-- Total variation distance between the `J`-sample transcript laws of model 1 and model 2
is at most `J * (J - 1) / (2 * K)`. -/
theorem tv_model1_model2_le {K : ℕ} (hK : 0 < K) (J : ℕ) :
    (∑ τ : Transcript K J, |model1Law K J τ - model2Law K J τ|) / 2 ≤
      (J : ℝ) * ((J : ℝ) - 1) / (2 * (K : ℝ)) := by
  have hpos :
      (∑ τ : Transcript K J, |model1Law K J τ - model2Law K J τ|) / 2 =
      ∑ τ : Transcript K J, max 0 (model1Law K J τ - model2Law K J τ) := by
    have hpt (τ : Transcript K J) :
        |model1Law K J τ - model2Law K J τ| =
        2 * max 0 (model1Law K J τ - model2Law K J τ) -
        (model1Law K J τ - model2Law K J τ) := by
      rcases le_total (model1Law K J τ) (model2Law K J τ) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, model1Law_sum_one hK J, model2Law_sum_one hK J]
    ring
  rw [hpos]
  refine le_trans ?_ (collision_prob_le hK J)
  refine sum_le_sum fun τ _ => ?_
  by_cases hinj : Function.Injective (fun j : Fin J => (τ j).2.1)
  · rw [ite_eq_right (not_not.mpr hinj), model2Law_eq_model1Law_of_injective hK τ hinj, sub_self,
      max_self]
  · rw [ite_eq_left hinj]
    exact max_le (model1Law_nonneg K J τ) (sub_le_self _ (model2Law_nonneg K J τ))

/-- Finite Le Cam two-point lower bound. -/
theorem leCam_two_point {Ω : Type*} [Fintype Ω] {p1 p2 : Ω → ℝ}
    (hp1 : ∀ ω, 0 ≤ p1 ω) (hp2 : ∀ ω, 0 ≤ p2 ω)
    (hs1 : ∑ ω, p1 ω = 1) (hs2 : ∑ ω, p2 ω = 1)
    (r1 r2 : ℝ) (est : Ω → ℝ) :
    (|r2 - r1| / 2) * (1 - (∑ ω, |p1 ω - p2 ω|) / 2) ≤
      max (∑ ω, p1 ω * |est ω - r1|) (∑ ω, p2 ω * |est ω - r2|) := by
  have hmin :
      ∑ ω, min (p1 ω) (p2 ω) = 1 - (∑ ω, |p1 ω - p2 ω|) / 2 := by
    have hpt (ω : Ω) : min (p1 ω) (p2 ω) = (p1 ω + p2 ω - |p1 ω - p2 ω|) / 2 := by
      rcases le_total (p1 ω) (p2 ω) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, sub_div, add_div, sum_sub_distrib, sum_add_distrib, ← sum_div, hs1, hs2]
    ring
  have hsum :
      |r2 - r1| * (∑ ω, min (p1 ω) (p2 ω)) ≤
      (∑ ω, p1 ω * |est ω - r1|) + (∑ ω, p2 ω * |est ω - r2|) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have htri : |r2 - r1| ≤ |est ω - r1| + |est ω - r2| := by
      have : r2 - r1 = (est ω - r1) - (est ω - r2) := by ring
      rw [this]
      exact abs_sub _ _
    have hmn : 0 ≤ min (p1 ω) (p2 ω) := le_min (hp1 ω) (hp2 ω)
    calc
      |r2 - r1| * min (p1 ω) (p2 ω)
          ≤ (|est ω - r1| + |est ω - r2|) * min (p1 ω) (p2 ω) :=
        mul_le_mul_of_nonneg_right htri hmn
      _ = min (p1 ω) (p2 ω) * |est ω - r1| + min (p1 ω) (p2 ω) * |est ω - r2| := by ring
      _ ≤ p1 ω * |est ω - r1| + p2 ω * |est ω - r2| :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  rw [hmin] at hsum
  have hm1 := le_max_left (∑ ω, p1 ω * |est ω - r1|) (∑ ω, p2 ω * |est ω - r2|)
  have hm2 := le_max_right (∑ ω, p1 ω * |est ω - r1|) (∑ ω, p2 ω * |est ω - r2|)
  linarith

/-- Proposition 5, part 2: every estimator based on `J` transcripts from the `K`-block
hidden-bit models has worst-case L1 risk at least `(1/8) * (1 - J*(J-1)/(2*K))`. -/
theorem prop5_lower_lecam {K : ℕ} (hK : 0 < K) (J : ℕ) (est : Transcript K J → ℝ) :
    (1 / 8 : ℝ) * (1 - (J : ℝ) * ((J : ℝ) - 1) / (2 * (K : ℝ))) ≤
      max (∑ τ : Transcript K J, model1Law K J τ * |est τ - 1 / 12|)
          (∑ τ : Transcript K J, model2Law K J τ * |est τ - 1 / 3|) := by
  have hlc := leCam_two_point (model1Law_nonneg K J) (model2Law_nonneg K J)
    (model1Law_sum_one hK J) (model2Law_sum_one hK J) (1 / 12) (1 / 3) est
  have hgap : |(1 / 3 : ℝ) - 1 / 12| / 2 = 1 / 8 := by norm_num
  rw [hgap] at hlc
  have htv := tv_model1_model2_le hK J
  linarith

/-! ## Section 2: Theorem 3 Positive-Monomial Cone Certificate -/

def coneNode : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3 / 5
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 7 / 5
  | ⟨4, _⟩ => 2

def coneWeight : Fin 5 → ℝ
  | ⟨0, _⟩ => 884
  | ⟨1, _⟩ => -3875
  | ⟨2, _⟩ => 5082
  | ⟨3, _⟩ => -2375
  | ⟨4, _⟩ => 284

def coneMoment (k : ℕ) : ℝ :=
  ∑ i : Fin 5, coneWeight i * coneNode i ^ k

theorem cone_moments_small :
    coneMoment 0 = 0 ∧
    coneMoment 1 = 0 ∧
    coneMoment 2 = 168 ∧
    coneMoment 3 = 0 ∧
    coneMoment 4 = 0 ∧
    coneMoment 5 = 27384 / 25 := by
  unfold coneMoment
  simp only [Fin.sum_univ_five, coneNode, coneWeight]
  norm_num

/-- Universal nonnegativity of all power moments of the Theorem 3 cone certificate. -/
theorem cone_moments_nonneg (k : ℕ) : 0 ≤ coneMoment k := by
  match k with
  | 0 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | 1 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | 2 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | 3 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | 4 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | 5 => unfold coneMoment; simp only [Fin.sum_univ_five, coneNode, coneWeight]; norm_num
  | r + 6 =>
    let m := r + 6
    have hm : 6 ≤ m := by omega
    unfold coneMoment
    simp only [Fin.sum_univ_five, coneNode, coneWeight]
    change 0 ≤ 884 * (0 : ℝ) ^ m + -3875 * (3 / 5 : ℝ) ^ m + 5082 * (1 : ℝ) ^ m +
      -2375 * (7 / 5 : ℝ) ^ m + 284 * (2 : ℝ) ^ m
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    have h1 : (1 : ℝ) ^ m = 1 := one_pow m
    rw [h0, h1]
    have hpow_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : q ^ m ≤ q ^ 6 :=
      pow_le_pow_of_le_one hq0 hq1 hm
    have h3 : (3 / 10 : ℝ) ^ m ≤ (3 / 10 : ℝ) ^ 6 := hpow_le _ (by norm_num) (by norm_num)
    have h7 : (7 / 10 : ℝ) ^ m ≤ (7 / 10 : ℝ) ^ 6 := hpow_le _ (by norm_num) (by norm_num)
    have hdom : 3875 * (3 / 10 : ℝ) ^ m + 2375 * (7 / 10 : ℝ) ^ m ≤ 284 := by
      have hbase : 3875 * (3 / 10 : ℝ) ^ 6 + 2375 * (7 / 10 : ℝ) ^ 6 ≤ 284 := by norm_num
      linarith
    have h2pos : (0 : ℝ) ≤ 2 ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdom h2pos
    have hr3 : (3 / 10 : ℝ) ^ m * 2 ^ m = (3 / 5 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have hr7 : (7 / 10 : ℝ) ^ m * 2 ^ m = (7 / 5 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [add_mul, mul_assoc, mul_assoc, hr3, hr7] at hmul
    linarith

/-! ## Section 3: Appendix E — Exact Fisher–Neyman Sufficiency & Certified LP Separation -/

/-- Number of `true` entries in a finite bit string. -/
def bitWeight {m : ℕ} (x : Fin m → Bool) : ℕ :=
  (univ.filter (fun i : Fin m => x i = true)).card

/-- Prior probability of the truth label `b0` being high (`true`) or ordinary (`false`). -/
def truthProb (J H k : ℕ) (b0 : Bool) : ℝ :=
  if b0 then ((H + 1 : ℕ) * (k : ℝ)) / ((J : ℝ) + (H : ℝ) * (k : ℝ))
  else ((J - k : ℕ) : ℝ) / ((J : ℝ) + (H : ℝ) * (k : ℝ))

/-- Probability of an ordered bit string `x : Fin (n + 1) → Bool` with `b = bitWeight x`
under the sequential draw-without-replacement model of Appendix E. -/
def seqStringProb (J H n k : ℕ) (x : Fin (n + 1) → Bool) : ℝ :=
  let b := bitWeight x
  let b0 : ℕ := if x 0 then 1 else 0
  truthProb J H k (x 0) *
    (((k - b0).choose (b - b0) : ℝ) * (((J - 1) - (k - b0)).choose (n - (b - b0)) : ℝ)) /
    (((J - 1).choose n : ℝ) * (n.choose (b - b0) : ℝ))

/-- Count-only factor `g(J, H, m, k, b)` in the Fisher–Neyman factorization. -/
def countFactor (J H m k b : ℕ) : ℝ :=
  if b ≤ k ∧ m - b ≤ J - k ∧ b ≤ m then
    ((J : ℝ) / ((J : ℝ) + (H : ℝ) * (k : ℝ))) *
      (((k.factorial : ℝ) * ((J - k).factorial : ℝ) * ((J - m).factorial : ℝ)) /
        (((k - b).factorial : ℝ) * ((J - k - (m - b)).factorial : ℝ) * (J.factorial : ℝ)))
  else 0

/-- Marginal count law `P(B = b | k)` from Appendix E. -/
def marginalLaw (J H m k b : ℕ) : ℝ :=
  (((k.choose b : ℝ) * ((J - k).choose (m - b) : ℝ)) / (J.choose m : ℝ)) *
    (((J : ℝ) * ((m : ℝ) + (H : ℝ) * (b : ℝ))) / ((m : ℝ) * ((J : ℝ) + (H : ℝ) * (k : ℝ))))

/-- Conditional probability `P(X = x | B = b)` — manifestly independent of `k` and `J`. -/
def condStringWeight (H n : ℕ) (x : Fin (n + 1) → Bool) : ℝ :=
  (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0)) /
    (((n + 1).choose (bitWeight x) : ℝ) *
      (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (bitWeight x : ℝ)) / ((n + 1 : ℕ) : ℝ))

private lemma choose_eq_factorial_div_real {a r : ℕ} (hr : r ≤ a) :
    (a.choose r : ℝ) = (a.factorial : ℝ) / ((r.factorial : ℝ) * ((a - r).factorial : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hr
  rw [Nat.mul_assoc] at h
  have hd : ((r.factorial : ℝ) * ((a - r).factorial : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hd]
  exact_mod_cast h

/-- Exact Fisher–Neyman sufficiency factorization (Appendix E, display 1):
the ordered-string probability factors as `(1 + H * b0) * countFactor J H (n + 1) k b`. -/
theorem contest_string_factorization {J H n k : ℕ}
    (hnJ : n + 1 ≤ J) (hkJ : k ≤ J) (x : Fin (n + 1) → Bool) :
    seqStringProb J H n k x =
      (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0)) * countFactor J H (n + 1) k (bitWeight x) := by
  set b := bitWeight x with hb_def
  have hb_le : b ≤ n + 1 := by
    calc
      b = (univ.filter (fun i : Fin (n + 1) => x i = true)).card := rfl
      _ ≤ (univ : Finset (Fin (n + 1))).card := card_le_univ _
      _ = n + 1 := by simp
  have hJpos : 0 < J := by omega
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJpos.ne'
  have hden : (J : ℝ) + (H : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have hb0_le_b : (if x 0 then 1 else 0) ≤ b := by
    split_ifs with h0
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, h0⟩⟩
    · exact Nat.zero_le _
  have hb_sub_le_n : b - (if x 0 then 1 else 0) ≤ n := by
    have hsub :
        (univ.filter (fun i : Fin (n + 1) => x i = true) \ {0}).card ≤ n := by
      have h1 : (univ.filter (fun i : Fin (n + 1) => x i = true) \ {0}) ⊆ univ \ {0} :=
        sdiff_subset_sdiff (subset_univ _) subset_rfl
      have h2 := card_le_card h1
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton] at h2
      omega
    split_ifs with h0
    · rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ 0, h0⟩)),
        card_singleton] at hsub
      exact hsub
    · have h0' : (0 : Fin (n + 1)) ∉ univ.filter (fun i : Fin (n + 1) => x i = true) := by
        simp [h0]
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem h0'] at hsub
      simpa [b, bitWeight] using hsub
  unfold seqStringProb countFactor truthProb
  dsimp only
  rw [← hb_def]
  by_cases hsupp : b ≤ k ∧ n + 1 - b ≤ J - k
  · have hcond : b ≤ k ∧ n + 1 - b ≤ J - k ∧ b ≤ n + 1 := ⟨hsupp.1, hsupp.2, hb_le⟩
    rw [ite_eq_left hcond]
    have hJn : n ≤ J - 1 := by omega
    by_cases hx0 : x 0 = true
    · simp only [hx0, ↓reduceIte] at hb0_le_b hb_sub_le_n ⊢
      have hk1 : 1 ≤ k := by omega
      have hkb : b - 1 ≤ k - 1 := by omega
      have hrem : n - (b - 1) ≤ (J - 1) - (k - 1) := by omega
      rw [choose_eq_factorial_div_real hJn, choose_eq_factorial_div_real hb_sub_le_n,
        choose_eq_factorial_div_real hkb, choose_eq_factorial_div_real hrem]
      have hJfac : (J.factorial : ℝ) = (J : ℝ) * ((J - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred hJpos.ne').symm
      have hkfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have heq1 : (k - 1) - (b - 1) = k - b := by omega
      have heq2 : (J - 1) - (k - 1) = J - k := by omega
      have heq3 : (J - 1) - n = J - (n + 1) := by omega
      have heq4 : n - (b - 1) = n + 1 - b := by omega
      rw [heq1, heq2, heq3, heq4, hJfac, hkfac]
      push_cast
      have hf1 : ((J - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf3 : ((J - k).factorial : ℝ) ≠ 0 := by positivity
      have hf4 : ((J - (n + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hf5 : ((k - b).factorial : ℝ) ≠ 0 := by positivity
      have hf6 : ((J - k - (n + 1 - b)).factorial : ℝ) ≠ 0 := by positivity
      have hf7 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hf8 : ((b - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf9 : ((n + 1 - b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · have hx0' : x 0 = false := Bool.eq_false_iff.mpr hx0
      simp only [hx0', Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb0_le_b hb_sub_le_n ⊢
      have hJk1 : 1 ≤ J - k := by omega
      have hrem : n - b ≤ (J - 1) - k := by omega
      rw [choose_eq_factorial_div_real hJn, choose_eq_factorial_div_real hb_sub_le_n,
        choose_eq_factorial_div_real hsupp.1, choose_eq_factorial_div_real hrem]
      have hJfac : (J.factorial : ℝ) = (J : ℝ) * ((J - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred hJpos.ne').symm
      have hJkfac : ((J - k).factorial : ℝ) = ((J - k : ℕ) : ℝ) * (((J - k) - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : J - k ≠ 0)).symm
      have heq1 : (J - 1) - k = (J - k) - 1 := by omega
      have heq2 : (J - 1) - k - (n - b) = J - k - (n + 1 - b) := by omega
      have heq3 : (J - 1) - n = J - (n + 1) := by omega
      rw [heq2, heq1, heq3, hJfac, hJkfac]
      have hf1 : ((J - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : (k.factorial : ℝ) ≠ 0 := by positivity
      have hf3 : (((J - k) - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf4 : ((J - (n + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hf5 : ((k - b).factorial : ℝ) ≠ 0 := by positivity
      have hf6 : ((J - k - (n + 1 - b)).factorial : ℝ) ≠ 0 := by positivity
      have hf7 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hf8 : (b.factorial : ℝ) ≠ 0 := by positivity
      have hf9 : ((n - b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · have hcond : ¬ (b ≤ k ∧ n + 1 - b ≤ J - k ∧ b ≤ n + 1) := by tauto
    rw [ite_eq_right hcond, mul_zero]
    by_cases hx0 : x 0 = true
    · simp only [hx0, ↓reduceIte] at hb0_le_b hb_sub_le_n ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rcases not_and_or.mp hsupp with h1 | h2
        · have hgt : k - 1 < b - 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
        · have hgt : (J - 1) - (k - 1) < n - (b - 1) := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
    · have hx0' : x 0 = false := Bool.eq_false_iff.mpr hx0
      simp only [hx0', Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb0_le_b hb_sub_le_n ⊢
      by_cases hkJ' : k = J
      · subst hkJ'; simp
      · rcases not_and_or.mp hsupp with h1 | h2
        · have hgt : k < b := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
        · have hgt : (J - 1) - k < n - b := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp

private lemma card_strings_with_weight {m : ℕ} (b : ℕ) :
    (univ.filter (fun x : Fin m → Bool => bitWeight x = b)).card = m.choose b := by
  let e : {x : Fin m → Bool // bitWeight x = b} ≃
      {s : Finset (Fin m) // s.card = b} :=
    { toFun := fun x => ⟨univ.filter (fun i => x.1 i = true), x.2⟩
      invFun := fun s =>
        ⟨fun i => decide (i ∈ s.1), by
          unfold bitWeight
          have : univ.filter (fun i : Fin m => decide (i ∈ s.1) = true) = s.1 := by
            ext i; simp
          rw [this, s.2]⟩
      left_inv := fun x => by ext i; simp
      right_inv := fun s => by ext i; simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  have hpow : Fintype.card {s : Finset (Fin m) // s.card = b} =
      (powersetCard b (univ : Finset (Fin m))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext s
    simp [mem_powersetCard]
  rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]

private lemma card_strings_with_weight_and_head {n : ℕ} (b : ℕ) (hd : Bool) :
    (univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b ∧ x 0 = hd)).card =
      if hd then (if b = 0 then 0 else n.choose (b - 1)) else n.choose b := by
  let tail (x : Fin (n + 1) → Bool) : Fin n → Bool := fun j => x j.succ
  have hwt (x : Fin (n + 1) → Bool) :
      bitWeight x = (if x 0 then 1 else 0) + bitWeight (tail x) := by
    unfold bitWeight
    have hsplit :
        univ.filter (fun i : Fin (n + 1) => x i = true) =
        ({0} : Finset (Fin (n + 1))).filter (fun i => x i = true) ∪
        (univ \ {0}).filter (fun i => x i = true) := by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    have hdisj :
        Disjoint (({0} : Finset (Fin (n + 1))).filter (fun i => x i = true))
          ((univ \ {0}).filter (fun i => x i = true)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [mem_filter, mem_singleton, mem_sdiff, mem_univ, true_and] at hi1 hi2
      exact hi2.1 hi1.1
    rw [hsplit, card_union_of_disjoint hdisj]
    congr 1
    · cases hx : x 0
      · simp [hx]
      · have h0eq : ({0} : Finset (Fin (n + 1))).filter (fun i => x i = true) = {0} := by
          ext i
          simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact hx
        rw [h0eq, card_singleton, ite_eq_left rfl]
    · refine card_bij (fun i hi => i.pred (by
        intro h0
        have := (mem_filter.mp hi).1
        simp [h0] at this)) ?_ ?_ ?_
      · intro i hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [tail, Fin.succ_pred] using (mem_filter.mp hi).2
      · intro i1 hi1 i2 hi2 h
        have := congrArg Fin.succ h
        simpa [Fin.succ_pred] using this
      · intro j hj
        refine ⟨j.succ, mem_filter.mpr ⟨by simp [Fin.succ_ne_zero], (mem_filter.mp hj).2⟩, by simp⟩
  cases hd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← card_strings_with_weight (m := n) b]
    refine card_bij (fun x _ => tail x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hwb, hx0⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := hwt x
      simp [hx0] at this
      omega
    · intro x1 hx1 x2 hx2 h
      funext i
      refine Fin.cases ?_ (fun j => congrFun h j) i
      rw [(mem_filter.mp hx1).2.2, (mem_filter.mp hx2).2.2]
    · intro y hy
      refine ⟨Fin.cons false y, mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩, by funext j; rfl⟩
      have := hwt (Fin.cons false y)
      simpa [tail, (mem_filter.mp hy).2] using this
  · simp only [↓reduceIte]
    by_cases hb0 : b = 0
    · subst hb0
      rw [ite_eq_left rfl, card_eq_zero, filter_eq_empty_iff]
      intro x _ ⟨hw, hx0⟩
      have := hwt x
      simp [hx0] at this
      omega
    · rw [ite_eq_right hb0, ← card_strings_with_weight (m := n) (b - 1)]
      refine card_bij (fun x _ => tail x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hwb, hx0⟩ := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have := hwt x
        simp [hx0] at this
        omega
      · intro x1 hx1 x2 hx2 h
        funext i
        refine Fin.cases ?_ (fun j => congrFun h j) i
        rw [(mem_filter.mp hx1).2.2, (mem_filter.mp hx2).2.2]
      · intro y hy
        refine ⟨Fin.cons true y, mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩, by funext j; rfl⟩
        have := hwt (Fin.cons true y)
        simp only [Fin.cons_zero, ↓reduceIte] at this
        have ht : bitWeight (tail (Fin.cons true y)) = b - 1 := by
          simpa [tail] using (mem_filter.mp hy).2
        omega

private lemma sum_head_factor_with_weight (H n b : ℕ) :
    (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
      (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0))) =
    ((n + 1).choose b : ℝ) * (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  let S := univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b)
  have hsplit :
      (∑ x ∈ S, (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0))) =
      (S.card : ℝ) + (H : ℝ) *
        ((univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b ∧ x 0 = true)).card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    have hboole :
        (∑ x ∈ S, if x 0 = true then (1 : ℝ) else 0) =
        ((univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b ∧ x 0 = true)).card : ℝ) := by
      rw [sum_boole]
      congr 2
      ext x
      simp [S]
    rw [hboole]
  rw [hsplit, card_strings_with_weight b, card_strings_with_weight_and_head b true]
  simp only [↓reduceIte]
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases hb0 : b = 0
  · subst hb0; simp; field_simp
  · rw [ite_eq_right hb0]
    have hmul : (n + 1) * n.choose (b - 1) = (n + 1).choose b * b := by
      cases b with
      | zero => omega
      | succ r => exact Nat.add_one_mul_choose_eq n r
    have hmul' : ((n + 1 : ℕ) : ℝ) * (n.choose (b - 1) : ℝ) =
        ((n + 1).choose b : ℝ) * (b : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff hm]
    linear_combination (H : ℝ) * hmul'

/-- Exact marginal count law `P(B = b | k)` obtained by summing the ordered-string law over all
strings of weight `b` (Appendix E, display 2). -/
theorem contest_marginal_law {J H n k b : ℕ}
    (hnJ : n + 1 ≤ J) (hkJ : k ≤ J) (hb : b ≤ n + 1) :
    (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
      seqStringProb J H n k x) =
    marginalLaw J H (n + 1) k b := by
  have hfact :
      (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
        seqStringProb J H n k x) =
      (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
        (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0))) * countFactor J H (n + 1) k b := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have hwb : bitWeight x = b := (mem_filter.mp hx).2
    rw [contest_string_factorization (H := H) hnJ hkJ x, hwb]
  rw [hfact, sum_head_factor_with_weight H n b]
  unfold countFactor marginalLaw
  by_cases hsupp : b ≤ k ∧ n + 1 - b ≤ J - k ∧ b ≤ n + 1
  · rw [ite_eq_left hsupp, choose_eq_factorial_div_real hsupp.1, choose_eq_factorial_div_real hsupp.2.1,
      choose_eq_factorial_div_real hnJ, choose_eq_factorial_div_real hsupp.2.2]
    have hJpos : 0 < J := by omega
    have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden : (J : ℝ) + (H : ℝ) * (k : ℝ) ≠ 0 := by positivity
    have hf1 : (J.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf3 : ((J - (n + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hf4 : (b.factorial : ℝ) ≠ 0 := by positivity
    have hf5 : ((n + 1 - b).factorial : ℝ) ≠ 0 := by positivity
    have hf6 : ((k - b).factorial : ℝ) ≠ 0 := by positivity
    have hf7 : ((J - k - (n + 1 - b)).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right hsupp, mul_zero]
    by_cases hb1 : k < b
    · rw [Nat.choose_eq_zero_of_lt hb1]; simp
    · have hb2 : J - k < n + 1 - b := by omega
      rw [Nat.choose_eq_zero_of_lt hb2]; simp

/-- Marginal count law sums to `1` over `b ∈ {0, ..., n + 1}`. -/
theorem contest_marginal_sum_one {J H n k : ℕ}
    (hnJ : n + 1 ≤ J) (hkJ : k ≤ J) :
    ∑ b ∈ range (n + 2), marginalLaw J H (n + 1) k b = 1 := by
  have hJpos : 0 < J := by omega
  have hden : (J : ℝ) + (H : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have hmne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hCne : (J.choose (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hnJ).ne'
  have hvand :
      (∑ b ∈ range (n + 2), (k.choose b : ℝ) * ((J - k).choose (n + 1 - b) : ℝ)) =
      (J.choose (n + 1) : ℝ) := by
    have hnat :
        ∑ b ∈ range (n + 2), k.choose b * (J - k).choose (n + 1 - b) = J.choose (n + 1) := by
      have hv := Nat.add_choose_eq k (J - k) (n + 1)
      rw [Nat.add_sub_of_le hkJ, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => k.choose i * (J - k).choose j)] at hv
      exact hv.symm
    exact_mod_cast hnat
  have hvand_w :
      (∑ b ∈ range (n + 2), (b : ℝ) * (k.choose b : ℝ) * ((J - k).choose (n + 1 - b) : ℝ)) =
      (k : ℝ) * ((J - 1).choose n : ℝ) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, zero_mul]
      refine sum_eq_zero fun b _ => ?_
      cases b with
      | zero => simp
      | succ r => simp [Nat.choose_zero_succ]
    · have hnat :
          ∑ b ∈ range (n + 2), b * k.choose b * (J - k).choose (n + 1 - b) =
          k * (J - 1).choose n := by
        rw [sum_range_succ']
        simp only [zero_mul, add_zero]
        have hterm (r : ℕ) :
            (r + 1) * k.choose (r + 1) * (J - k).choose (n + 1 - (r + 1)) =
            k * ((k - 1).choose r * (J - k).choose (n - r)) := by
          have hk1 : (k - 1) + 1 = k := by omega
          have h1 : (r + 1) * k.choose (r + 1) = k * (k - 1).choose r := by
            conv_lhs => rw [← hk1]
            rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (k - 1) r, hk1]
          have h2 : n + 1 - (r + 1) = n - r := by omega
          rw [h1, h2, Nat.mul_assoc]
        simp_rw [hterm, ← mul_sum]
        congr 1
        have hv := Nat.add_choose_eq (k - 1) (J - k) n
        rw [show (k - 1) + (J - k) = J - 1 by omega,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (k - 1).choose i * (J - k).choose j)] at hv
        exact hv.symm
      exact_mod_cast hnat
  have hJchoose : ((n + 1 : ℕ) : ℝ) * (J.choose (n + 1) : ℝ) =
      (J : ℝ) * ((J - 1).choose n : ℝ) := by
    have hnat : (n + 1) * J.choose (n + 1) = J * (J - 1).choose n := by
      have hJ1 : (J - 1) + 1 = J := by omega
      conv_lhs => rw [← hJ1]
      rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (J - 1) n, hJ1]
    exact_mod_cast hnat
  unfold marginalLaw
  have hrewrite (b : ℕ) :
      ((k.choose b : ℝ) * ((J - k).choose (n + 1 - b) : ℝ) / (J.choose (n + 1) : ℝ)) *
        ((J : ℝ) * (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((J : ℝ) + (H : ℝ) * (k : ℝ)))) =
      ((J : ℝ) / ((J.choose (n + 1) : ℝ) * ((J : ℝ) + (H : ℝ) * (k : ℝ)))) *
        ((k.choose b : ℝ) * ((J - k).choose (n + 1 - b) : ℝ)) +
      ((J : ℝ) * (H : ℝ) /
        ((J.choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((J : ℝ) + (H : ℝ) * (k : ℝ)))) *
        ((b : ℝ) * (k.choose b : ℝ) * ((J - k).choose (n + 1 - b) : ℝ)) := by
    field_simp
  simp_rw [hrewrite, sum_add_distrib, ← mul_sum, hvand, hvand_w]
  field_simp
  linear_combination -(H : ℝ) * (k : ℝ) * hJchoose

/-- Dividing the ordered-string probability by the marginal count law yields `condStringWeight`,
which is completely independent of `k` and `J` (exact Fisher–Neyman sufficiency). -/
theorem contest_conditional_indep_of_k {J H n k : ℕ}
    (hnJ : n + 1 ≤ J) (hkJ : k ≤ J) (x : Fin (n + 1) → Bool) :
    seqStringProb J H n k x =
      marginalLaw J H (n + 1) k (bitWeight x) * condStringWeight H n x := by
  set b := bitWeight x with hb_def
  have hb_le : b ≤ n + 1 := by
    calc
      b = (univ.filter (fun i : Fin (n + 1) => x i = true)).card := rfl
      _ ≤ (univ : Finset (Fin (n + 1))).card := card_le_univ _
      _ = n + 1 := by simp
  have hfact := contest_string_factorization (H := H) hnJ hkJ x
  have hmarg := contest_marginal_law (H := H) (b := b) hnJ hkJ hb_le
  have hsum_eq :
      marginalLaw J H (n + 1) k b =
      (((n + 1).choose b : ℝ) * (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
        countFactor J H (n + 1) k b := by
    rw [← hmarg, ← sum_head_factor_with_weight H n b, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hwy : bitWeight y = b := (mem_filter.mp hy).2
    rw [contest_string_factorization (H := H) hnJ hkJ y, hwy]
  rw [hfact, ← hb_def, hsum_eq]
  unfold condStringWeight
  rw [← hb_def]
  have hC : ((n + 1).choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb_le).ne'
  have hnum : ((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ) ≠ 0 := by positivity
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Conditional weights over all strings of weight `b` are nonnegative and sum to `1`. -/
theorem condStringWeight_sum_one (H n b : ℕ) (hb : b ≤ n + 1) :
    (∀ x : Fin (n + 1) → Bool, 0 ≤ condStringWeight H n x) ∧
    (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
      condStringWeight H n x) = 1 := by
  constructor
  · intro x
    unfold condStringWeight
    have hnum : 0 ≤ 1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    positivity
  · unfold condStringWeight
    have hC : ((n + 1).choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
    have hnum : ((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ) ≠ 0 := by positivity
    have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hconst :
        (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
          (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0)) /
            (((n + 1).choose (bitWeight x) : ℝ) *
              (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (bitWeight x : ℝ)) / ((n + 1 : ℕ) : ℝ))) =
        (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
          (1 + (H : ℝ) * (if x 0 then (1 : ℝ) else 0))) /
          (((n + 1).choose b : ℝ) * (((n + 1 : ℕ) : ℝ) + (H : ℝ) * (b : ℝ)) /
            ((n + 1 : ℕ) : ℝ)) := by
      rw [sum_div]
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    rw [hconst, sum_head_factor_with_weight H n b]
    exact div_self (by positivity)

/-- Exact sufficiency reduction: any score `T` in `[tmin, 1]` on ordered strings induces a
`k`-independent count score `t b ∈ [tmin, 1]` with identical expectation under every `k`. -/
theorem contest_sufficiency_reduction {J H n : ℕ} (hnJ : n + 1 ≤ J)
    {tmin : ℝ} (T : (Fin (n + 1) → Bool) → ℝ)
    (hT : ∀ x, tmin ≤ T x ∧ T x ≤ 1) :
    ∃ t : ℕ → ℝ,
      (∀ b ≤ n + 1, tmin ≤ t b ∧ t b ≤ 1) ∧
      ∀ k ≤ J,
        (∑ x : Fin (n + 1) → Bool, seqStringProb J H n k x * T x) =
        ∑ b ∈ range (n + 2), marginalLaw J H (n + 1) k b * t b := by
  let t (b : ℕ) : ℝ :=
    ∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
      condStringWeight H n x * T x
  refine ⟨t, ?_, ?_⟩
  · intro b hb
    obtain ⟨hw0, hw1⟩ := condStringWeight_sum_one H n b hb
    constructor
    · calc
        tmin = (∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
            condStringWeight H n x) * tmin := by rw [hw1, one_mul]
        _ = ∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
            condStringWeight H n x * tmin := by rw [sum_mul]
        _ ≤ t b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hT x).1 (hw0 x)
    · calc
        t b ≤ ∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
            condStringWeight H n x * 1 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hT x).2 (hw0 x)
        _ = 1 := by simp only [mul_one]; exact hw1
  · intro k hkJ
    have hpart :
        (∑ x : Fin (n + 1) → Bool, seqStringProb J H n k x * T x) =
        ∑ b ∈ range (n + 2),
          ∑ x ∈ univ.filter (fun x : Fin (n + 1) → Bool => bitWeight x = b),
            seqStringProb J H n k x * T x := by
      rw [← sum_fiberwise_of_maps_to (g := bitWeight) (t := range (n + 2)) (s := univ)]
      intro x _
      refine mem_range.mpr ?_
      have : bitWeight x ≤ n + 1 := (card_le_univ _).trans_eq (by simp)
      omega
    rw [hpart]
    refine sum_congr rfl fun b _ => ?_
    unfold t
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hwb : bitWeight x = b := (mem_filter.mp hx).2
    rw [contest_conditional_indep_of_k (H := H) hnJ hkJ x, hwb, mul_assoc]

/-- General finite LP weak duality for Appendix E (over arbitrary finite index sets `I`, `B`). -/
theorem lp_weak_duality {ι β : Type*}
    (I : Finset ι) (B : Finset β)
    {p : ι → β → ℝ} {tmin e : ℝ} {δv : ι → ℝ} {t : β → ℝ} {w : ι → ℝ}
    (ht : ∀ b ∈ B, tmin ≤ t b ∧ t b ≤ 1)
    (hfeas : ∀ k ∈ I, 0 ≤ (∑ b ∈ B, p k b * t b) - δv k ∧ (∑ b ∈ B, p k b * t b) - δv k ≤ e)
    (hwpos : 0 < ∑ k ∈ I, max 0 (w k)) :
    let adj (b : β) : ℝ := ∑ k ∈ I, w k * p k b
    ((∑ b ∈ B, min (tmin * adj b) (adj b)) - ∑ k ∈ I, w k * δv k) / (∑ k ∈ I, max 0 (w k)) ≤ e := by
  intro adj
  rw [div_le_iff₀ hwpos]
  have h1 : ∑ k ∈ I, w k * ((∑ b ∈ B, p k b * t b) - δv k) ≤ (∑ k ∈ I, max 0 (w k)) * e := by
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rcases le_total 0 (w k) with hw | hw
    · rw [max_eq_right hw]
      exact mul_le_mul_of_nonneg_left (hfeas k hk).2 hw
    · rw [max_eq_left hw, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hw (hfeas k hk).1
  have h2 :
      ∑ k ∈ I, w k * ((∑ b ∈ B, p k b * t b) - δv k) =
      (∑ b ∈ B, adj b * t b) - ∑ k ∈ I, w k * δv k := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    unfold adj
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have h3 : ∑ b ∈ B, min (tmin * adj b) (adj b) ≤ ∑ b ∈ B, adj b * t b := by
    refine sum_le_sum fun b hb => ?_
    rcases le_total 0 (adj b) with ha | ha
    · exact (min_le_left _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (ht b hb).1 ha)
    · exact (min_le_right _ _).trans (by
        have h := mul_le_mul_of_nonpos_left (ht b hb).2 ha
        linarith)
  linarith

/-! ### Concrete certified LP separation (`J = 6400, H = 4, N = 64, m = 65, k ∈ {0..200}`) -/

/-- Exact TV loss `δ_k = max(1/17, 5k/(6400+4k) - k/6800)` for the finite contest. -/
def contestLoss (k : ℕ) : ℝ :=
  max (1 / 17 : ℝ) (5 * (k : ℝ) / (6400 + 4 * (k : ℝ)) - (k : ℝ) / 6800)

/-- Second moment `E_Q[W^2]` lies strictly below `2` for every `k ∈ {0, ..., 200}`. -/
theorem contest_second_moment_lt_two {k : ℕ} (hk : k ≤ 200) :
    (6800 : ℝ) * (6400 + 24 * (k : ℝ)) / (6400 + 4 * (k : ℝ)) ^ 2 < 2 := by
  have hk' : (k : ℝ) ≤ 200 := Nat.cast_le.mpr hk
  have hden : 0 < (6400 + 4 * (k : ℝ)) ^ 2 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

private lemma C6400_pos : (0 : ℝ) < (C6400 : ℝ) := by
  have h : 0 < C6400 := by
    unfold C6400
    rw [fChoose_eq]
    exact Nat.choose_pos (by omega)
  exact_mod_cast h

private lemma marginalLaw_contest_eq (k b : ℕ) :
    marginalLaw 6400 4 65 k b =
      (contestNumNat k b : ℝ) / (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ))) := by
  have hC : (C6400 : ℝ) ≠ 0 := C6400_pos.ne'
  have hz : (6400 : ℝ) + 4 * (k : ℝ) ≠ 0 := by positivity
  unfold marginalLaw contestNumNat
  have hCeq : (Nat.choose 6400 65 : ℝ) = (C6400 : ℝ) := by
    unfold C6400; rw [fChoose_eq]
  rw [hCeq]
  simp only [fChoose_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  field_simp

private lemma contestLoss_eq {k : ℕ} (hk : k ≤ 200) :
    contestLoss k = (lossNumNat k : ℝ) / (6800 * (6400 + 4 * (k : ℝ))) := by
  unfold contestLoss lossNumNat
  have hden : 0 < (6800 : ℝ) * (6400 + 4 * (k : ℝ)) := by positivity
  have hsub : ((27600 - 4 * k : ℕ) : ℝ) = 27600 - 4 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h1 : (1 / 17 : ℝ) = ((400 * (6400 + 4 * k) : ℕ) : ℝ) / (6800 * (6400 + 4 * (k : ℝ))) := by
    push_cast; field_simp; ring
  have h2 :
      5 * (k : ℝ) / (6400 + 4 * (k : ℝ)) - (k : ℝ) / 6800 =
      ((k * (27600 - 4 * k) : ℕ) : ℝ) / (6800 * (6400 + 4 * (k : ℝ))) := by
    rw [Nat.cast_mul, hsub]; field_simp; ring
  rw [h1, h2, Nat.cast_max]
  rcases le_total ((400 * (6400 + 4 * k) : ℕ) : ℝ) ((k * (27600 - 4 * k) : ℕ) : ℝ) with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hden.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hden.le)]

private lemma sumPow2_eq_sum_Ico (f : ℕ → ℤ) :
    ∀ d lo, sumPow2 f d lo = ∑ i ∈ Ico lo (lo + 2 ^ d), f i
  | 0, lo => by simp [sumPow2]
  | d + 1, lo => by
    simp only [sumPow2, sumPow2_eq_sum_Ico f d]
    have hle1 : lo ≤ lo + 2 ^ d := Nat.le_add_right _ _
    have hle2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    rw [show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by ring]
    exact sum_Ico_consecutive f hle1 hle2

private lemma sumNegAdj0_eq :
    sumNegAdj0 = ∑ b ∈ range 66, min 0 (dual0AdjScaled b) := by
  unfold sumNegAdj0
  rw [sumPow2_eq_sum_Ico, zero_add]
  change (∑ b ∈ Ico 0 64, min 0 (dual0AdjScaled b)) +
    min 0 (dual0AdjScaled 64) + min 0 (dual0AdjScaled 65) = _
  rw [Nat.Ico_zero_eq_range, ← sum_range_succ, ← sum_range_succ]

def dual0Support : Finset ℕ := {0, 60, 100, 142, 200}

def dual0Weight : ℕ → ℝ
  | 0 => 51588879
  | 60 => -418105634
  | 100 => 810132082
  | 142 => -574178653
  | 200 => 138279038
  | _ => 0

private lemma dual0_support_sum (f : ℕ → ℝ) :
    ∑ k ∈ dual0Support, dual0Weight k * f k =
      51588879 * f 0 + (-418105634) * f 60 + 810132082 * f 100 +
      (-574178653) * f 142 + 138279038 * f 200 := by
  unfold dual0Support
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [dual0Weight]
  ring

private lemma dual0_wpos_sum : ∑ k ∈ dual0Support, max 0 (dual0Weight k) = (wPos0 : ℝ) := by
  unfold dual0Support
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [dual0Weight, wPos0]
  norm_num

/-- Certified finite-contest lower bound: every nonnegative count score `t : ℕ → ℝ` in
`[0, 1]` on `{0, ..., 65}` that is honest across all `k ≤ 200` has worst-case bias strictly
greater than `52819 / 10^7` (`0.0052819`). -/
theorem contest_nonneg_lower_bound {t : ℕ → ℝ} {e : ℝ}
    (ht : ∀ b ≤ 65, 0 ≤ t b ∧ t b ≤ 1)
    (hfeas : ∀ k ≤ 200,
      0 ≤ (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * t b) - contestLoss k ∧
      (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * t b) - contestLoss k ≤ e) :
    (52819 : ℝ) / 10 ^ 7 < e := by
  have hwpos : 0 < ∑ k ∈ dual0Support, max 0 (dual0Weight k) := by
    rw [dual0_wpos_sum]; norm_num [wPos0]
  have ht' : ∀ b ∈ range 66, (0 : ℝ) ≤ t b ∧ t b ≤ 1 := fun b hb =>
    ht b (Nat.lt_succ_iff.mp (mem_range.mp hb))
  have hfeas' : ∀ k ∈ dual0Support,
      0 ≤ (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * t b) - contestLoss k ∧
      (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * t b) - contestLoss k ≤ e := by
    intro k hk
    have hle : k ≤ 200 := by
      unfold dual0Support at hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
    exact hfeas k hle
  have hdual := lp_weak_duality dual0Support (range 66)
    (p := marginalLaw 6400 4 65) (δv := contestLoss) (tmin := 0) (w := dual0Weight)
    ht' hfeas' hwpos
  refine lt_of_lt_of_le ?_ hdual
  rw [dual0_wpos_sum]
  have hCpos : (0 : ℝ) < (C6400 : ℝ) := C6400_pos
  have hDpos : (0 : ℝ) < (dual0Den : ℝ) := by norm_num [dual0Den]
  have hwPos_pos : (0 : ℝ) < (wPos0 : ℝ) := by norm_num [wPos0]
  have hadj (b : ℕ) :
      (∑ k ∈ dual0Support, dual0Weight k * marginalLaw 6400 4 65 k b) =
      (dual0AdjScaled b : ℝ) / (65 * (C6400 : ℝ) * (dual0Den : ℝ)) := by
    rw [dual0_support_sum]
    simp only [marginalLaw_contest_eq]
    unfold dual0AdjScaled dual0Den dual0Div6400 dual0Div6640 dual0Div6800 dual0Div6968 dual0Div7200
    push_cast
    have hCne : (C6400 : ℝ) ≠ 0 := hCpos.ne'
    field_simp
    ring
  have hsum_adj :
      (∑ b ∈ range 66, min (0 * (∑ k ∈ dual0Support, dual0Weight k * marginalLaw 6400 4 65 k b))
        (∑ k ∈ dual0Support, dual0Weight k * marginalLaw 6400 4 65 k b)) =
      (sumNegAdj0 : ℝ) / (65 * (C6400 : ℝ) * (dual0Den : ℝ)) := by
    simp_rw [zero_mul, hadj]
    have hscale : 0 < 65 * (C6400 : ℝ) * (dual0Den : ℝ) := by positivity
    have hpt (b : ℕ) :
        min (0 : ℝ) ((dual0AdjScaled b : ℝ) / (65 * (C6400 : ℝ) * (dual0Den : ℝ))) =
        ((min (0 : ℤ) (dual0AdjScaled b) : ℤ) : ℝ) / (65 * (C6400 : ℝ) * (dual0Den : ℝ)) := by
      rw [Int.cast_min, Int.cast_zero]
      rcases le_total (0 : ℝ) (dual0AdjScaled b : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (div_nonneg h hscale.le), zero_div]
      · rw [min_eq_right h, min_eq_right (div_nonpos_of_nonpos_of_nonneg h hscale.le)]
    simp_rw [hpt, ← sum_div]
    congr 1
    rw [sumNegAdj0_eq, Int.cast_sum]
  have hsum_loss :
      (∑ k ∈ dual0Support, dual0Weight k * contestLoss k) =
      (wLossScaled0 : ℝ) / (6800 * (dual0Den : ℝ)) := by
    rw [dual0_support_sum]
    simp only [contestLoss_eq (by omega : 0 ≤ 200), contestLoss_eq (by omega : 60 ≤ 200),
      contestLoss_eq (by omega : 100 ≤ 200), contestLoss_eq (by omega : 142 ≤ 200),
      contestLoss_eq (by omega : 200 ≤ 200)]
    unfold wLossScaled0 dual0Den dual0Div6400 dual0Div6640 dual0Div6800 dual0Div6968 dual0Div7200
    push_cast
    field_simp
    ring
  rw [hsum_adj, hsum_loss]
  have hcert :
      (52819 : ℝ) * (wPos0 : ℝ) * 6800 * 65 * (C6400 : ℝ) * (dual0Den : ℝ) <
      10000000 * (6800 * (sumNegAdj0 : ℝ) - 65 * (C6400 : ℝ) * (wLossScaled0 : ℝ)) := by
    exact_mod_cast dual0_kernel_cert
  rw [div_lt_div_iff₀ (by positivity) hwPos_pos]
  have hcomb :
      (sumNegAdj0 : ℝ) / (65 * (C6400 : ℝ) * (dual0Den : ℝ)) -
        (wLossScaled0 : ℝ) / (6800 * (dual0Den : ℝ)) =
      (6800 * (sumNegAdj0 : ℝ) - 65 * (C6400 : ℝ) * (wLossScaled0 : ℝ)) /
        (6800 * 65 * (C6400 : ℝ) * (dual0Den : ℝ)) := by
    field_simp
  rw [hcomb, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  linarith

/-- Explicit signed count score in `[-1, 1]` from `certificate.json["-1"]`, mixed with the
constant score `1` at weight `10⁻⁸`. -/
def signedScore (b : ℕ) : ℝ :=
  (99999999 / 10 ^ 8 : ℝ) * ((signedRawInt b : ℝ) / 10 ^ 9) + 1 / 10 ^ 8

theorem signedScore_range (b : ℕ) : -1 ≤ signedScore b ∧ signedScore b ≤ 1 := by
  have hraw : -(10 ^ 9 : ℝ) ≤ (signedRawInt b : ℝ) ∧ (signedRawInt b : ℝ) ≤ 10 ^ 9 := by
    unfold signedRawInt
    split <;> norm_num
  unfold signedScore
  constructor <;> linarith [hraw.1, hraw.2]

private lemma allPow2_spec (P : ℕ → Bool) :
    ∀ d lo, allPow2 P d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true
  | 0, lo, h, k, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk
    exact h
  | d + 1, lo, h, k, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hmid : k < lo + 2 ^ d
    · exact allPow2_spec P d lo h.1 k hlo hmid
    · have : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
      exact allPow2_spec P d (lo + 2 ^ d) h.2 k (by omega) (by omega)

private lemma checkSignedOne_of_le {k : ℕ} (hk : k ≤ 200) :
    checkSignedOne C6400 k = true := by
  have h := signed_primal_kernel_cert
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  by_cases h1 : k < 128
  · exact allPow2_spec (checkSignedOne C6400) 7 0 h.1.1.1 k (Nat.zero_le _) h1
  · by_cases h2 : k < 192
    · exact allPow2_spec (checkSignedOne C6400) 6 128 h.1.1.2 k (by omega) h2
    · by_cases h3 : k < 200
      · exact allPow2_spec (checkSignedOne C6400) 3 192 h.1.2 k (by omega) h3
      · have : k = 200 := by omega
        subst this
        exact h.2

/-- Certified finite-contest upper bound: `signedScore` is honest and achieves worst-case
bias strictly below `40217 / 10^7` (`0.0040217`) across all `k ≤ 200`. -/
theorem contest_signed_upper_bound {k : ℕ} (hk : k ≤ 200) :
    0 ≤ (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) - contestLoss k ∧
    (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) - contestLoss k <
      (40217 : ℝ) / 10 ^ 7 := by
  have hsum1 : ∑ b ∈ range 66, marginalLaw 6400 4 65 k b = 1 :=
    contest_marginal_sum_one (by decide : 65 ≤ 6400) (by omega : k ≤ 6400)
  have hshift (b : ℕ) :
      signedScore b =
        -(99999998 / 10 ^ 8 : ℝ) +
          (99999999 / 10 ^ 17 : ℝ) * ((signedRawInt b : ℝ) + 10 ^ 9) := by
    unfold signedScore
    ring
  have hactive :
      ∑ b ∈ range 66, marginalLaw 6400 4 65 k b * ((signedRawInt b : ℝ) + 10 ^ 9) =
      (activeSignedSumNat k : ℝ) / (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ))) := by
    let S : Finset ℕ := {0, 1, 2, 3, 4, 5, 15}
    have hSsub : S ⊆ range 66 := by decide
    have hsub :
        ∑ b ∈ range 66, marginalLaw 6400 4 65 k b * ((signedRawInt b : ℝ) + 10 ^ 9) =
        ∑ b ∈ S, marginalLaw 6400 4 65 k b * ((signedRawInt b : ℝ) + 10 ^ 9) := by
      symm
      refine sum_subset hSsub fun b _ hb => ?_
      have h0 : b ≠ 0 := fun h => hb (by simp [S, h])
      have h1 : b ≠ 1 := fun h => hb (by simp [S, h])
      have h2 : b ≠ 2 := fun h => hb (by simp [S, h])
      have h3 : b ≠ 3 := fun h => hb (by simp [S, h])
      have h4 : b ≠ 4 := fun h => hb (by simp [S, h])
      have h5 : b ≠ 5 := fun h => hb (by simp [S, h])
      have h15 : b ≠ 15 := fun h => hb (by simp [S, h])
      have hraw : signedRawInt b = -1000000000 := by
        unfold signedRawInt
        split <;> simp_all
      rw [hraw]
      norm_num
    rw [hsub]
    dsimp only [S]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [signedRawInt, marginalLaw_contest_eq]
    unfold activeSignedSumNat
    push_cast
    ring
  have hCpos : (0 : ℝ) < (C6400 : ℝ) := C6400_pos
  have hzpos : (0 : ℝ) < 6400 + 4 * (k : ℝ) := by positivity
  have hET :
      (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) =
      (99999999 * (activeSignedSumNat k : ℝ) -
        99999998000000000 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) /
      (10 ^ 17 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) := by
    have hsplit :
        (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) =
        -(99999998 / 10 ^ 8 : ℝ) * (∑ b ∈ range 66, marginalLaw 6400 4 65 k b) +
        (99999999 / 10 ^ 17 : ℝ) *
          (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * ((signedRawInt b : ℝ) + 10 ^ 9)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [hshift b]
      ring
    rw [hsplit, hsum1, mul_one, hactive]
    field_simp
    ring
  have hcheck := checkSignedOne_of_le hk
  unfold checkSignedOne at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hden : 0 < 6800 * (10 ^ 17 : ℝ) * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ))) := by
    positivity
  have hdiff_eq :
      (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) - contestLoss k =
      (6800 * (99999999 * (activeSignedSumNat k : ℝ) -
        99999998000000000 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) -
        (lossNumNat k : ℝ) * 100000000000000000 * 65 * (C6400 : ℝ)) /
      (6800 * (10 ^ 17 : ℝ) * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) := by
    rw [hET, contestLoss_eq hk]
    field_simp
    ring
  rw [hdiff_eq]
  have hlo :
      (0 : ℝ) ≤
      6800 * (99999999 * (activeSignedSumNat k : ℝ) -
        99999998000000000 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) -
      (lossNumNat k : ℝ) * 100000000000000000 * 65 * (C6400 : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((6800 * (99999999 * (activeSignedSumNat k : ℤ) -
        99999998000000000 * (65 * (C6400 : ℤ) * (6400 + 4 * (k : ℤ)))) -
      (lossNumNat k : ℤ) * 100000000000000000 * 65 * (C6400 : ℤ) : ℤ) : ℝ) :=
      Int.cast_nonneg hcheck.1
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using h1
  have hhi :
      6800 * (99999999 * (activeSignedSumNat k : ℝ) -
        99999998000000000 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ)))) -
      (lossNumNat k : ℝ) * 100000000000000000 * 65 * (C6400 : ℝ) <
      40217 * 6800 * 10000000000 * (65 * (C6400 : ℝ) * (6400 + 4 * (k : ℝ))) := by
    have h2 : ((6800 * (99999999 * (activeSignedSumNat k : ℤ) -
        99999998000000000 * (65 * (C6400 : ℤ) * (6400 + 4 * (k : ℤ)))) -
      (lossNumNat k : ℤ) * 100000000000000000 * 65 * (C6400 : ℤ) : ℤ) : ℝ) <
      ((40217 * 6800 * 10000000000 * (65 * (C6400 : ℤ) * (6400 + 4 * (k : ℤ))) : ℤ) : ℝ) :=
      (Int.cast_lt (R := ℝ)).mpr hcheck.2
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using h2
  constructor
  · exact div_nonneg hlo hden.le
  · rw [div_lt_div_iff₀ hden (by positivity)]
    linarith

/-- Headline finite-contest separation: combining exact sufficiency (`contest_sufficiency_reduction`),
the dual certificate (`contest_nonneg_lower_bound`), and the signed primal certificate
(`contest_signed_upper_bound`), there is an explicit honest signed score in `[-1, 1]` whose
worst-case bias is `< 40217 / 10^7`, whereas EVERY honest nonnegative score in `[0, 1]` on
ordered transcripts `(Fin 65 → Bool)` has worst-case bias `> 52819 / 10^7`. -/
theorem contest_signed_beats_nonneg
    {T : (Fin 65 → Bool) → ℝ} {e : ℝ}
    (hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1)
    (hfeas : ∀ k ≤ 200,
      0 ≤ (∑ x : Fin 65 → Bool, seqStringProb 6400 4 64 k x * T x) - contestLoss k ∧
      (∑ x : Fin 65 → Bool, seqStringProb 6400 4 64 k x * T x) - contestLoss k ≤ e) :
    (∀ k ≤ 200,
      0 ≤ (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) - contestLoss k ∧
      (∑ b ∈ range 66, marginalLaw 6400 4 65 k b * signedScore b) - contestLoss k <
        (40217 : ℝ) / 10 ^ 7) ∧
    (40217 : ℝ) / 10 ^ 7 < (52819 : ℝ) / 10 ^ 7 ∧
    (52819 : ℝ) / 10 ^ 7 < e := by
  refine ⟨fun k hk => contest_signed_upper_bound hk, by norm_num, ?_⟩
  obtain ⟨t, ht, hred⟩ := contest_sufficiency_reduction (J := 6400) (H := 4) (n := 64)
    (by decide : 65 ≤ 6400) T hT
  refine contest_nonneg_lower_bound ht fun k hk => ?_
  have h := hfeas k hk
  rw [hred k (by omega)] at h
  exact h

end

end Foundations.QuantitativeSbc
