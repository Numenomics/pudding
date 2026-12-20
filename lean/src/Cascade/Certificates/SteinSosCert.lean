import Cascade.Specs.Milestone4Spec
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Numenomics Cascade v5.4 — Milestone 4, Slice 3: Stein-SOS Certified Expectation Verifier

Proves all 7 Milestone 4 Section 3 targets (`Cascade/Milestone4Spec.lean:453–532`):
1. `sosGramNonneg`: exact Gram-factor SOS identity and global nonnegativity.
2. `steinPotentialNormalizable`: normalizability, finite polynomial moments, and
   vanishing boundary limits for every `ValidSteinOp p1 p0`.
3. `steinIdentityZero`: exact polynomial Stein identity `∫ (A g)(x) p(x) dx = 0`.
4. `steinSosLowerSound`: certified lower bound on `∫ h dμ`.
5. `steinSosUpperSound`: certified upper bound on `∫ h dμ`.
6. `steinSosVerifierEndToEnd`: end-to-end `SteinSosVerifier` enclosure for the
   normalized polynomial-potential density `p(x) / Z`.
7. `dyadicExactRepr`: exact `DyadicRat` homomorphism into `ℝ`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set Polynomial Filter
open scoped BigOperators ENNReal Topology

namespace Cascade.SteinSosCert

/-! ## Target 23: Exact Dyadic Arithmetic Homomorphism -/

private lemma dyadic_shift_mul (e m : ℤ) (h : m ≤ e) :
    ((2 : ℝ) ^ (e - m).toNat) * (2 : ℝ) ^ m = (2 : ℝ) ^ e := by
  rw [← zpow_natCast (2 : ℝ), Int.toNat_of_nonneg (sub_nonneg.mpr h),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]

private lemma dyadicRat_add_toReal (a b : DyadicRat) :
    (a.add b).toReal = a.toReal + b.toReal := by
  simp only [DyadicRat.add, DyadicRat.toReal]
  push_cast
  have ha := dyadic_shift_mul a.exp (min a.exp b.exp) (min_le_left _ _)
  have hb := dyadic_shift_mul b.exp (min a.exp b.exp) (min_le_right _ _)
  calc
    ((a.mantissa : ℝ) * (2 : ℝ) ^ (a.exp - min a.exp b.exp).toNat +
      (b.mantissa : ℝ) * (2 : ℝ) ^ (b.exp - min a.exp b.exp).toNat) *
      (2 : ℝ) ^ min a.exp b.exp
      = (a.mantissa : ℝ) * ((2 : ℝ) ^ (a.exp - min a.exp b.exp).toNat * (2 : ℝ) ^ min a.exp b.exp) +
        (b.mantissa : ℝ) * ((2 : ℝ) ^ (b.exp - min a.exp b.exp).toNat * (2 : ℝ) ^ min a.exp b.exp) := by
          ring
    _ = (a.mantissa : ℝ) * (2 : ℝ) ^ a.exp + (b.mantissa : ℝ) * (2 : ℝ) ^ b.exp := by
          rw [ha, hb]

theorem dyadicExactRepr : Cascade.dyadicExactRepr := by
  intro a b
  refine ⟨dyadicRat_add_toReal a b, ?_, ?_⟩
  · simp only [DyadicRat.sub]
    rw [dyadicRat_add_toReal]
    simp only [DyadicRat.toReal, Int.cast_neg]
    ring
  · simp only [DyadicRat.mul, DyadicRat.toReal]
    rw [Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

/-! ## Target 17: Gram-Factor SOS Nonnegativity -/

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

theorem sosGramNonneg : Cascade.sosGramNonneg := by
  intro m L x
  have hEval : (gramSosPoly L).eval x = ∑ k : Fin m, (∑ i : Fin m, L i k * x ^ i.1) ^ 2 := by
    unfold gramSosPoly
    rw [poly_eval_finset_sum]
    simp_rw [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hInner : ∀ i j : Fin m,
        (∑ k : Fin m, L i k * L j k) * x ^ (i.1 + j.1) =
        ∑ k : Fin m, (L i k * x ^ i.1) * (L j k * x ^ j.1) := by
      intro i j
      rw [pow_add, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    simp_rw [hInner]
    calc
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (L i k * x ^ i.1) * (L j k * x ^ j.1)
        = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, (L i k * x ^ i.1) * (L j k * x ^ j.1) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, (L i k * x ^ i.1) * (L j k * x ^ j.1) :=
            Finset.sum_comm
      _ = ∑ k : Fin m, (∑ i : Fin m, L i k * x ^ i.1) ^ 2 := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [sq, Finset.sum_mul_sum]
  exact ⟨hEval, by rw [hEval]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)⟩

/-! ## Target 18: Stein Potential Normalizability, Moments, and Decay -/

private lemma hasDerivAt_polyAntideriv (p0 : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (polyAntideriv p0).eval t) (p0.eval x) x := by
  have hFun : (fun t : ℝ => (polyAntideriv p0).eval t) =
      fun t : ℝ => ∑ k ∈ p0.support, (p0.coeff k / ((k : ℝ) + 1)) * t ^ (k + 1) := by
    ext t
    unfold polyAntideriv
    rw [poly_eval_finset_sum]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hFun, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hTerm : ∀ k ∈ p0.support,
      HasDerivAt (fun t : ℝ => (p0.coeff k / ((k : ℝ) + 1)) * t ^ (k + 1))
        (p0.coeff k * x ^ k) x := by
    intro k _
    have hPow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hMul := hPow.const_mul (p0.coeff k / ((k : ℝ) + 1))
    have hEq : (p0.coeff k / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * x ^ k) = p0.coeff k * x ^ k := by
      push_cast
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rwa [hEq] at hMul
  simpa using HasDerivAt.fun_sum hTerm

private lemma polyAntideriv_coeff_succ (p0 : ℝ[X]) (k : ℕ) :
    (polyAntideriv p0).coeff (k + 1) = p0.coeff k / ((k : ℝ) + 1) := by
  have hSum : (polyAntideriv p0).coeff (k + 1) =
      ∑ j ∈ p0.support, (Polynomial.C (p0.coeff j / ((j : ℝ) + 1)) * Polynomial.X ^ (j + 1)).coeff (k + 1) := by
    simp [polyAntideriv]
  rw [hSum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ∈ p0.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro h; exact absurd hk h
  · have hzero : p0.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hzero, zero_div]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [hjk.symm]

private lemma polyAntideriv_natDegree_and_leadingCoeff (p0 : ℝ[X]) (hLead : p0.leadingCoeff < 0) :
    (polyAntideriv p0).natDegree = p0.natDegree + 1 ∧
    (polyAntideriv p0).leadingCoeff = p0.leadingCoeff / ((p0.natDegree : ℝ) + 1) := by
  have hCoeffTop : (polyAntideriv p0).coeff (p0.natDegree + 1) =
      p0.leadingCoeff / ((p0.natDegree : ℝ) + 1) := by
    rw [polyAntideriv_coeff_succ, Polynomial.leadingCoeff]
  have hCoeffTopNe : (polyAntideriv p0).coeff (p0.natDegree + 1) ≠ 0 := by
    rw [hCoeffTop]
    exact div_ne_zero (ne_of_lt hLead) (by positivity)
  have hDegLe : (polyAntideriv p0).natDegree ≤ p0.natDegree + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    cases m with
    | zero => omega
    | succ k =>
      rw [polyAntideriv_coeff_succ]
      have hk : p0.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_div]
  have hDegGe : p0.natDegree + 1 ≤ (polyAntideriv p0).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hCoeffTopNe
  have hDeg : (polyAntideriv p0).natDegree = p0.natDegree + 1 := le_antisymm hDegLe hDegGe
  refine ⟨hDeg, ?_⟩
  rw [Polynomial.leadingCoeff, hDeg, hCoeffTop]

private lemma exists_gaussian_upper_bound_of_even_neg_leading (Q : ℝ[X])
    (n : ℕ) (hDeg : Q.natDegree = 2 * (n + 1)) (hLead : Q.leadingCoeff < 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, Q.eval x ≤ -c * x ^ 2 + C := by
  set d : ℕ := Q.natDegree
  set a : ℝ := Q.leadingCoeff
  have ha : a < 0 := hLead
  have hma : 0 < -a := neg_pos.mpr ha
  set c : ℝ := -a / 2
  have hc : 0 < c := by positivity
  set B : ℝ := ∑ k ∈ Finset.range d, |Q.coeff k|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set R : ℝ := max 1 (2 * B / (-a))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * B / (-a) ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := by linarith
  set C : ℝ := (∑ k ∈ Finset.range (d + 1), |Q.coeff k| * R ^ k) + c * R ^ 2
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * R ^ k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0 k))
    have h2 : 0 ≤ c * R ^ 2 := mul_nonneg (le_of_lt hc) (sq_nonneg R)
    linarith
  refine ⟨c, C, hc, fun x => ?_⟩
  have hEval : Q.eval x = ∑ k ∈ Finset.range (d + 1), Q.coeff k * x ^ k :=
    Polynomial.eval_eq_sum_range (p := Q) x
  by_cases hx : R ≤ |x|
  · have hx1 : 1 ≤ |x| := le_trans hR1 hx
    have hxd_eq : x ^ d = |x| ^ d := by
      have hd : d = 2 * (n + 1) := hDeg
      rw [hd, pow_mul, pow_mul, sq_abs]
    have hSplit : Q.eval x = a * |x| ^ d + ∑ k ∈ Finset.range d, Q.coeff k * x ^ k := by
      rw [hEval, Finset.sum_range_succ, add_comm, ← Polynomial.leadingCoeff, hxd_eq]
    have hTail : ∑ k ∈ Finset.range d, Q.coeff k * x ^ k ≤ B * |x| ^ (d - 1) := by
      calc
        ∑ k ∈ Finset.range d, Q.coeff k * x ^ k
          ≤ ∑ k ∈ Finset.range d, |Q.coeff k * x ^ k| :=
              Finset.sum_le_sum (fun k _ => le_abs_self _)
        _ = ∑ k ∈ Finset.range d, |Q.coeff k| * |x| ^ k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range d, |Q.coeff k| * |x| ^ (d - 1) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have hk' : k ≤ d - 1 := by
                have := Finset.mem_range.mp hk
                omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hk') (abs_nonneg _)
        _ = B * |x| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hB_le : B ≤ c * |x| := by
      have h1 : 2 * B / (-a) ≤ |x| := le_trans hR2 hx
      have h2 : 2 * B ≤ |x| * (-a) := (div_le_iff₀ hma).mp h1
      have h3 : c * |x| = |x| * (-a) / 2 := by dsimp only [c]; ring
      linarith
    have hPowStep : |x| ^ d = |x| * |x| ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    have hTail2 : B * |x| ^ (d - 1) ≤ c * |x| ^ d := by
      rw [hPowStep, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB_le (pow_nonneg (abs_nonneg x) _)
    have hPow2 : x ^ 2 ≤ |x| ^ d := by
      rw [← sq_abs]
      exact pow_le_pow_right₀ hx1 (by omega : 2 ≤ d)
    have hNeg : -c * |x| ^ d ≤ -c * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hPow2 (le_of_lt hc)
      linarith
    have hMain : Q.eval x ≤ -c * |x| ^ d := by
      calc
        Q.eval x = a * |x| ^ d + ∑ k ∈ Finset.range d, Q.coeff k * x ^ k := hSplit
        _ ≤ a * |x| ^ d + B * |x| ^ (d - 1) := by linarith
        _ ≤ a * |x| ^ d + c * |x| ^ d := by linarith
        _ = -c * |x| ^ d := by dsimp only [c]; ring
    linarith
  · push Not at hx
    have hxR : |x| ≤ R := le_of_lt hx
    have hEvalLe : Q.eval x ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * R ^ k := by
      calc
        Q.eval x ≤ |Q.eval x| := le_abs_self _
        _ = |∑ k ∈ Finset.range (d + 1), Q.coeff k * x ^ k| := by rw [hEval]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * |x| ^ k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * R ^ k := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg x) hxR k) (abs_nonneg _)
    have hSqLe : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
    have hQuad : -c * R ^ 2 ≤ -c * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hSqLe (le_of_lt hc)
      linarith
    have hCdef : C = (∑ k ∈ Finset.range (d + 1), |Q.coeff k| * R ^ k) + c * R ^ 2 := rfl
    linarith

private lemma steinDensity_gaussian_bound (p1 : ℝ) (p0 : ℝ[X]) (hValid : ValidSteinOp p1 p0) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ x : ℝ, steinDensity p1 p0 x ≤ A * Real.exp (-c * x ^ 2) := by
  rcases hValid with ⟨hp1, ⟨n, hOdd⟩, hLead⟩
  have ⟨hDeg, hAntLead⟩ := polyAntideriv_natDegree_and_leadingCoeff p0 hLead
  set Q : ℝ[X] := Polynomial.C p1⁻¹ * polyAntideriv p0
  have hp1InvPos : 0 < p1⁻¹ := inv_pos.mpr hp1
  have hQdeg : Q.natDegree = 2 * (n + 1) := by
    rw [Polynomial.natDegree_C_mul (ne_of_gt hp1InvPos), hDeg, hOdd]
    omega
  have hQlead : Q.leadingCoeff < 0 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hAntLead]
    have hAntNeg : p0.leadingCoeff / ((p0.natDegree : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos hLead (by positivity)
    exact mul_neg_of_pos_of_neg hp1InvPos hAntNeg
  obtain ⟨c, C, hc, hBound⟩ := exists_gaussian_upper_bound_of_even_neg_leading Q n hQdeg hQlead
  refine ⟨c, Real.exp C, hc, le_of_lt (Real.exp_pos C), fun x => ?_⟩
  have hQeval : Q.eval x = p1⁻¹ * (polyAntideriv p0).eval x := by
    simp [Q]
  calc
    steinDensity p1 p0 x = Real.exp (Q.eval x) := by rw [steinDensity, hQeval]
    _ ≤ Real.exp (-c * x ^ 2 + C) := Real.exp_le_exp.mpr (hBound x)
    _ = Real.exp C * Real.exp (-c * x ^ 2) := by rw [Real.exp_add, mul_comm]

private lemma abs_pow_mul_exp_neg_sq_le (c : ℝ) (hc : 0 < c) (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (-c * x ^ 2) ≤
      (1 + (k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * x ^ 2) := by
  have hc2 : 0 < c / 2 := by positivity
  have hy : 0 ≤ (c / 2) * x ^ 2 := mul_nonneg (le_of_lt hc2) (sq_nonneg x)
  have hAbsPow : |x| ^ k ≤ 1 + (x ^ 2) ^ k := by
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : 0 ≤ (x ^ 2) ^ k := pow_nonneg (sq_nonneg x) k
      linarith
    · push Not at hx
      have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ (le_of_lt hx) (by omega)
      have h2 : |x| ^ (2 * k) = (x ^ 2) ^ k := by rw [pow_mul, sq_abs]
      linarith
  have hExp1 : 1 ≤ Real.exp ((c / 2) * x ^ 2) := Real.one_le_exp hy
  have hExpPow : ((c / 2) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp _ hy k
  have hPowBound : (x ^ 2) ^ k ≤ ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * x ^ 2) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hc2pow : (0 : ℝ) < (c / 2) ^ k := pow_pos hc2 k
    have h1 : (c / 2) ^ k * (x ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp ((c / 2) * x ^ 2) := by
      have := (div_le_iff₀ hfac).mp hExpPow
      rw [mul_pow] at this
      linarith
    calc
      (x ^ 2) ^ k = ((c / 2) ^ k * (x ^ 2) ^ k) / (c / 2) ^ k := by
          field_simp [ne_of_gt hc2pow]
      _ ≤ ((k.factorial : ℝ) * Real.exp ((c / 2) * x ^ 2)) / (c / 2) ^ k :=
          div_le_div_of_nonneg_right h1 (le_of_lt hc2pow)
      _ = ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * x ^ 2) := by ring
  have hComb : |x| ^ k ≤ (1 + (k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * x ^ 2) := by
    linarith
  have hMul := mul_le_mul_of_nonneg_right hComb (le_of_lt (Real.exp_pos (-c * x ^ 2)))
  calc
    |x| ^ k * Real.exp (-c * x ^ 2)
      ≤ (1 + (k.factorial : ℝ) / (c / 2) ^ k) *
          (Real.exp ((c / 2) * x ^ 2) * Real.exp (-c * x ^ 2)) := by
            simpa [mul_assoc] using hMul
    _ = (1 + (k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * x ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring

private lemma poly_mul_steinDensity_gaussian_bound (p1 : ℝ) (p0 g : ℝ[X])
    (hValid : ValidSteinOp p1 p0) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      ∀ x : ℝ, |g.eval x * steinDensity p1 p0 x| ≤ M * Real.exp (-c * x ^ 2) := by
  obtain ⟨c, A, hc, hA, hDens⟩ := steinDensity_gaussian_bound p1 p0 hValid
  set M : ℝ := A * ∑ k ∈ Finset.range (g.natDegree + 1),
      |g.coeff k| * (1 + (k.factorial : ℝ) / (c / 2) ^ k)
  have hM : 0 ≤ M := by
    refine mul_nonneg hA (Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) ?_))
    have hc2 : 0 < c / 2 := by positivity
    positivity
  refine ⟨c / 2, M, by positivity, hM, fun x => ?_⟩
  have hDensPos : 0 < steinDensity p1 p0 x := Real.exp_pos _
  rw [abs_mul, abs_of_pos hDensPos]
  calc
    |g.eval x| * steinDensity p1 p0 x
      ≤ |g.eval x| * (A * Real.exp (-c * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (hDens x) (abs_nonneg _)
    _ = A * (|g.eval x| * Real.exp (-c * x ^ 2)) := by ring
    _ ≤ A * ((∑ k ∈ Finset.range (g.natDegree + 1), |g.coeff k| * |x| ^ k) *
          Real.exp (-c * x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))) hA
          rw [Polynomial.eval_eq_sum_range]
          calc
            |∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * x ^ k|
              ≤ ∑ k ∈ Finset.range (g.natDegree + 1), |g.coeff k * x ^ k| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.range (g.natDegree + 1), |g.coeff k| * |x| ^ k := by
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  rw [abs_mul, abs_pow]
    _ = A * ∑ k ∈ Finset.range (g.natDegree + 1),
          |g.coeff k| * (|x| ^ k * Real.exp (-c * x ^ 2)) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring
    _ ≤ A * ∑ k ∈ Finset.range (g.natDegree + 1),
          |g.coeff k| * ((1 + (k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => ?_)) hA
          exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_le c hc k x) (abs_nonneg _)
    _ = M * Real.exp (-(c / 2) * x ^ 2) := by
          dsimp only [M]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring

private lemma tendsto_exp_neg_mul_sq_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * x ^ 2)) atTop (nhds 0) := by
  have hSq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hMul : Tendsto (fun x : ℝ => (-c) * x ^ 2) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hSq
  exact Real.tendsto_exp_atBot.comp hMul

private lemma tendsto_exp_neg_mul_sq_atBot (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * x ^ 2)) atBot (nhds 0) := by
  have hNeg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have hComp := (tendsto_exp_neg_mul_sq_atTop c hc).comp hNeg
  simpa [Function.comp_def, neg_sq] using hComp

private lemma continuous_steinDensity (p1 : ℝ) (p0 : ℝ[X]) :
    Continuous (steinDensity p1 p0) := by
  unfold steinDensity
  exact Real.continuous_exp.comp (continuous_const.mul (polyAntideriv p0).continuous)

theorem steinPotentialNormalizable : Cascade.steinPotentialNormalizable := by
  intro p1 p0 hValid
  have hIntPoly : ∀ g : ℝ[X], Integrable (fun x : ℝ => g.eval x * steinDensity p1 p0 x) volume := by
    intro g
    obtain ⟨c, M, hc, _, hBound⟩ := poly_mul_steinDensity_gaussian_bound p1 p0 g hValid
    have hDom : Integrable (fun x : ℝ => M * Real.exp (-c * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hc).const_mul M
    have hCont : Continuous (fun x : ℝ => g.eval x * steinDensity p1 p0 x) :=
      g.continuous.mul (continuous_steinDensity p1 p0)
    refine hDom.mono' hCont.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    simpa [Real.norm_eq_abs] using hBound x
  have hPos : 0 < ∫ x : ℝ, steinDensity p1 p0 x := by
    have hInt : Integrable (steinDensity p1 p0) volume := by
      simpa using hIntPoly 1
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (f := steinDensity p1 p0)
      (fun x => le_of_lt (Real.exp_pos _)) hInt]
    have hSupp : Function.support (steinDensity p1 p0) = Set.univ := by
      ext x
      simp [Function.mem_support, steinDensity, ne_of_gt (Real.exp_pos _)]
    rw [hSupp]
    simp
  have hTop : ∀ g : ℝ[X],
      Tendsto (fun x : ℝ => g.eval x * steinDensity p1 p0 x) atTop (nhds 0) := by
    intro g
    obtain ⟨c, M, hc, _, hBound⟩ := poly_mul_steinDensity_gaussian_bound p1 p0 g hValid
    have hDomTop : Tendsto (fun x : ℝ => M * Real.exp (-c * x ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_exp_neg_mul_sq_atTop c hc).const_mul M
    exact squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hBound x) hDomTop
  have hBot : ∀ g : ℝ[X],
      Tendsto (fun x : ℝ => g.eval x * steinDensity p1 p0 x) atBot (nhds 0) := by
    intro g
    obtain ⟨c, M, hc, _, hBound⟩ := poly_mul_steinDensity_gaussian_bound p1 p0 g hValid
    have hDomBot : Tendsto (fun x : ℝ => M * Real.exp (-c * x ^ 2)) atBot (nhds 0) := by
      simpa using (tendsto_exp_neg_mul_sq_atBot c hc).const_mul M
    exact squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hBound x) hDomBot
  exact ⟨hPos, hIntPoly, hTop, hBot⟩

/-! ## Target 19: Exact Polynomial Stein Identity -/

theorem steinIdentityZero : Cascade.steinIdentityZero := by
  intro p1 p0 hValid g
  have hp1Ne : p1 ≠ 0 := ne_of_gt hValid.1
  obtain ⟨_, hIntPoly, hTop, hBot⟩ := steinPotentialNormalizable p1 p0 hValid
  let F : ℝ → ℝ := fun x => (Polynomial.C p1 * g).eval x * steinDensity p1 p0 x
  have hDeriv : ∀ x : ℝ,
      HasDerivAt F ((steinOp p1 p0 g).eval x * steinDensity p1 p0 x) x := by
    intro x
    have hF_eq : F = fun t => (p1 * g.eval t) * steinDensity p1 p0 t := by
      ext t
      simp [F]
    rw [hF_eq]
    have h1 : HasDerivAt (fun t => p1 * g.eval t) (p1 * (Polynomial.derivative g).eval x) x :=
      (g.hasDerivAt x).const_mul p1
    have h2 : HasDerivAt (steinDensity p1 p0)
        (steinDensity p1 p0 x * (p1⁻¹ * p0.eval x)) x := by
      have hExpArg : HasDerivAt (fun t => p1⁻¹ * (polyAntideriv p0).eval t)
          (p1⁻¹ * p0.eval x) x :=
        (hasDerivAt_polyAntideriv p0 x).const_mul p1⁻¹
      change HasDerivAt (fun t => Real.exp (p1⁻¹ * (polyAntideriv p0).eval t)) _ x
      exact hExpArg.exp
    have hProd := h1.mul h2
    have hEq :
        p1 * (Polynomial.derivative g).eval x * steinDensity p1 p0 x +
          p1 * g.eval x * (steinDensity p1 p0 x * (p1⁻¹ * p0.eval x)) =
        (steinOp p1 p0 g).eval x * steinDensity p1 p0 x := by
      simp only [steinOp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have hCancel : p1 * p1⁻¹ = 1 := mul_inv_cancel₀ hp1Ne
      calc
        p1 * (Polynomial.derivative g).eval x * steinDensity p1 p0 x +
          p1 * g.eval x * (steinDensity p1 p0 x * (p1⁻¹ * p0.eval x))
          = p1 * (Polynomial.derivative g).eval x * steinDensity p1 p0 x +
            (p1 * p1⁻¹) * (p0.eval x * g.eval x * steinDensity p1 p0 x) := by ring
        _ = (p1 * (Polynomial.derivative g).eval x + p0.eval x * g.eval x) *
            steinDensity p1 p0 x := by rw [hCancel]; ring
    rwa [hEq] at hProd
  have hInt : Integrable (fun x : ℝ => (steinOp p1 p0 g).eval x * steinDensity p1 p0 x) volume :=
    hIntPoly (steinOp p1 p0 g)
  have hRes := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hDeriv hInt (hBot (Polynomial.C p1 * g)) (hTop (Polynomial.C p1 * g))
  simpa using hRes

/-! ## Targets 20 & 21: Lower and Upper Stein-SOS Expectation Bounds -/

private lemma poly_eval_split_const (q : ℝ[X]) (x : ℝ) :
    q.eval x = q.coeff 0 + ∑ k ∈ q.support.erase 0, q.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases h0 : 0 ∈ q.support
  · rw [← Finset.add_sum_erase q.support (fun k => q.coeff k * x ^ k) h0]
    simp
  · have hc0 : q.coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0
    rw [hc0, zero_add, Finset.erase_eq_of_notMem h0]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s μ f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma poly_integral_split_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ[X])
    (hIntPoly : ∀ r : ℝ[X], Integrable (fun x => r.eval x) μ) :
    ∫ x, q.eval x ∂μ = q.coeff 0 + ∑ k ∈ q.support.erase 0, q.coeff k * ∫ x, x ^ k ∂μ := by
  have hEq : (fun x : ℝ => q.eval x) =
      fun x : ℝ => q.coeff 0 + ∑ k ∈ q.support.erase 0, q.coeff k * x ^ k :=
    funext (poly_eval_split_const q)
  rw [hEq]
  have hTermInt : ∀ k ∈ q.support.erase 0, Integrable (fun x : ℝ => q.coeff k * x ^ k) μ := by
    intro k _
    have hMon : (fun x : ℝ => q.coeff k * x ^ k) =
        fun x : ℝ => (Polynomial.C (q.coeff k) * Polynomial.X ^ k).eval x := by
      ext x
      simp
    rw [hMon]
    exact hIntPoly _
  rw [integral_add (integrable_const _) (integrable_sum_finset _ μ _ hTermInt)]
  rw [integral_const, probReal_univ, one_smul]
  rw [integral_sum_finset _ μ _ hTermInt]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact integral_const_mul _ _

private lemma abs_coeff_mul_moment_le (μ : Measure ℝ) (c R M : ℝ) (k : ℕ)
    (hcR : |c| ≤ R) (hMom : (∫ x, |x| ^ k ∂μ) ≤ M) :
    |c * ∫ x, x ^ k ∂μ| ≤ R * M := by
  rw [abs_mul]
  have hIntNorm : |∫ x, x ^ k ∂μ| ≤ ∫ x, |x| ^ k ∂μ := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (fun x : ℝ => x ^ k) (μ := μ)
    simpa [Real.norm_eq_abs, abs_pow] using h1
  have hMomLe : |∫ x, x ^ k ∂μ| ≤ M := le_trans hIntNorm hMom
  have hR0 : 0 ≤ R := le_trans (abs_nonneg c) hcR
  exact mul_le_mul hcR hMomLe (abs_nonneg _) hR0

theorem steinSosLowerSound : Cascade.steinSosLowerSound := by
  intro μ _ p1 p0 h gLo m Llo R M diff hIntPoly _ hSteinZero hBounds
  have hPointwise : ∀ x : ℝ, diff.eval x + (steinOp p1 p0 gLo).eval x ≤ h.eval x := by
    intro x
    have hSos : 0 ≤ (gramSosPoly Llo).eval x := (sosGramNonneg Llo x).2
    have hId : h.eval x = diff.eval x + (steinOp p1 p0 gLo).eval x + (gramSosPoly Llo).eval x := by
      simp only [diff, Polynomial.eval_sub]
      ring
    linarith
  have hIntMono : ∫ x, (diff.eval x + (steinOp p1 p0 gLo).eval x) ∂μ ≤ ∫ x, h.eval x ∂μ :=
    integral_mono ((hIntPoly diff).add (hIntPoly (steinOp p1 p0 gLo))) (hIntPoly h) hPointwise
  rw [integral_add (hIntPoly diff) (hIntPoly (steinOp p1 p0 gLo)), hSteinZero, add_zero] at hIntMono
  rw [poly_integral_split_const μ diff hIntPoly] at hIntMono
  have hSumLower :
      -(∑ k ∈ diff.support.erase 0, R k * M k) ≤
      ∑ k ∈ diff.support.erase 0, diff.coeff k * ∫ x, x ^ k ∂μ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun k hk => ?_)
    obtain ⟨hcR, _, hMom⟩ := hBounds k hk
    have hAbs := abs_coeff_mul_moment_le μ (diff.coeff k) (R k) (M k) k hcR hMom
    linarith [neg_abs_le (diff.coeff k * ∫ x, x ^ k ∂μ)]
  linarith

theorem steinSosUpperSound : Cascade.steinSosUpperSound := by
  intro μ _ p1 p0 h gHi m Lhi R M diff hIntPoly _ hSteinZero hBounds
  have hPointwise : ∀ x : ℝ, h.eval x ≤ diff.eval x - (steinOp p1 p0 gHi).eval x := by
    intro x
    have hSos : 0 ≤ (gramSosPoly Lhi).eval x := (sosGramNonneg Lhi x).2
    have hId : h.eval x = diff.eval x - (steinOp p1 p0 gHi).eval x - (gramSosPoly Lhi).eval x := by
      simp only [diff, Polynomial.eval_add]
      ring
    linarith
  have hIntMono : ∫ x, h.eval x ∂μ ≤ ∫ x, (diff.eval x - (steinOp p1 p0 gHi).eval x) ∂μ :=
    integral_mono (hIntPoly h) ((hIntPoly diff).sub (hIntPoly (steinOp p1 p0 gHi))) hPointwise
  rw [integral_sub (hIntPoly diff) (hIntPoly (steinOp p1 p0 gHi)), hSteinZero, sub_zero] at hIntMono
  rw [poly_integral_split_const μ diff hIntPoly] at hIntMono
  have hSumUpper :
      ∑ k ∈ diff.support.erase 0, diff.coeff k * ∫ x, x ^ k ∂μ ≤
      ∑ k ∈ diff.support.erase 0, R k * M k := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    obtain ⟨hcR, _, hMom⟩ := hBounds k hk
    have hAbs := abs_coeff_mul_moment_le μ (diff.coeff k) (R k) (M k) k hcR hMom
    linarith [le_abs_self (diff.coeff k * ∫ x, x ^ k ∂μ)]
  linarith

/-! ## Target 22: End-to-End Stein-SOS Verifier Soundness -/

theorem steinSosVerifierEndToEnd : Cascade.steinSosVerifierEndToEnd := by
  intro p1 p0 h gLo gHi mLo mHi Llo Lhi RLo RHi M claimedLo claimedHi hValid Z diffLo diffHi
    hBoundsLo hBoundsHi hClaimLo hClaimHi
  obtain ⟨hZpos, hIntPolyVol, _, _⟩ := steinPotentialNormalizable p1 p0 hValid
  have hDensInt : Integrable (steinDensity p1 p0) volume := by
    simpa using hIntPolyVol 1
  have hDensNonneg : ∀ x : ℝ, 0 ≤ steinDensity p1 p0 x / Z := fun x =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZpos)
  let wNN : ℝ → NNReal := fun x => Real.toNNReal (steinDensity p1 p0 x / Z)
  let μ : Measure ℝ := volume.withDensity (fun x => (wNN x : ℝ≥0∞))
  have hwNNMeas : Measurable wNN :=
    measurable_real_toNNReal.comp ((continuous_steinDensity p1 p0).measurable.div_const Z)
  have hwMeas : Measurable (fun x => (wNN x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp hwNNMeas
  have hwLtTop : ∀ᵐ x ∂volume, (wNN x : ℝ≥0∞) < ⊤ := ae_of_all _ (fun _ => ENNReal.coe_lt_top)
  have hProb : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hIntDiv : Integrable (fun x : ℝ => steinDensity p1 p0 x / Z) volume :=
      hDensInt.div_const Z
    have hEqOfReal : (fun x : ℝ => (wNN x : ℝ≥0∞)) =
        fun x : ℝ => ENNReal.ofReal (steinDensity p1 p0 x / Z) := rfl
    rw [hEqOfReal, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntDiv (ae_of_all _ hDensNonneg)]
    rw [integral_div, div_self (ne_of_gt hZpos), ENNReal.ofReal_one]
  have hIntegralEq : ∀ f : ℝ → ℝ,
      ∫ x, f x ∂μ = (∫ x, f x * steinDensity p1 p0 x) / Z := by
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul hwMeas hwLtTop]
    have hEq : (fun x : ℝ => ((wNN x : ℝ≥0∞)).toReal • f x) =
        fun x : ℝ => (f x * steinDensity p1 p0 x) / Z := by
      ext x
      simp only [wNN, ENNReal.coe_toReal, Real.coe_toNNReal _ (hDensNonneg x), smul_eq_mul]
      ring
    rw [hEq, integral_div]
  have hIntegrableIff : ∀ f : ℝ → ℝ,
      Integrable (fun x : ℝ => f x * steinDensity p1 p0 x) volume →
      Integrable f μ := by
    intro f hf
    rw [integrable_withDensity_iff_integrable_smul hwNNMeas]
    have hEq : (fun x : ℝ => wNN x • f x) =
        fun x : ℝ => (f x * steinDensity p1 p0 x) / Z := by
      ext x
      simp only [wNN, NNReal.smul_def, Real.coe_toNNReal _ (hDensNonneg x), smul_eq_mul]
      ring
    rw [hEq]
    exact hf.div_const Z
  have hIntPolyMu : ∀ q : ℝ[X], Integrable (fun x => q.eval x) μ :=
    fun q => hIntegrableIff (fun x => q.eval x) (hIntPolyVol q)
  have hIntAbsPowMu : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) μ := by
    intro k
    refine hIntegrableIff (fun x => |x| ^ k) ?_
    have hDom : Integrable
        (fun x : ℝ => (1 + Polynomial.X ^ (2 * k)).eval x * steinDensity p1 p0 x) volume :=
      hIntPolyVol (1 + Polynomial.X ^ (2 * k))
    have hCont : Continuous (fun x : ℝ => |x| ^ k * steinDensity p1 p0 x) :=
      (continuous_abs.pow k).mul (continuous_steinDensity p1 p0)
    refine hDom.mono' hCont.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    have hDensPos : 0 < steinDensity p1 p0 x := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (le_of_lt hDensPos))]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hDensPos)
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
      linarith
    · push Not at hx
      have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ (le_of_lt hx) (by omega)
      have h2 : |x| ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
      linarith
  have hSteinLo : ∫ x, (steinOp p1 p0 gLo).eval x ∂μ = 0 := by
    rw [hIntegralEq, steinIdentityZero p1 p0 hValid gLo, zero_div]
  have hSteinHi : ∫ x, (steinOp p1 p0 gHi).eval x ∂μ = 0 := by
    rw [hIntegralEq, steinIdentityZero p1 p0 hValid gHi, zero_div]
  have hLoMu := steinSosLowerSound μ p1 p0 h gLo Llo RLo M hIntPolyMu hIntAbsPowMu hSteinLo
    (fun k hk => by
      obtain ⟨h1, h2, h3⟩ := hBoundsLo k hk
      exact ⟨h1, h2, by rwa [hIntegralEq]⟩)
  have hHiMu := steinSosUpperSound μ p1 p0 h gHi Lhi RHi M hIntPolyMu hIntAbsPowMu hSteinHi
    (fun k hk => by
      obtain ⟨h1, h2, h3⟩ := hBoundsHi k hk
      exact ⟨h1, h2, by rwa [hIntegralEq]⟩)
  rw [hIntegralEq] at hLoMu hHiMu
  exact ⟨le_trans hClaimLo hLoMu, le_trans hHiMu hClaimHi⟩

end Cascade.SteinSosCert
