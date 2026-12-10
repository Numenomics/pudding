import CascadeVNext.Phase3CascadeDeepSpec
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cascade vNext Phase 3 Wave 2 — Batch D: proofs of the eight frozen MCMC / sampling targets

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3CascadeDeepSpec`.
Each theorem has exactly the type of its frozen statement.

* **D1 `dobrushin_tv_contraction`**: recentering every column by the `k`-th row (allowed because
  `∑ (μ - ν) = 0`) and swapping the two sums gives the Dobrushin bound.
* **D2 `reversible_self_adjoint_l2`**: self-adjointness by index swap plus detailed balance;
  contraction by Cauchy–Schwarz row by row, then detailed balance again.
* **D3 `spectral_gap_variance_decay`**: induction, using that stationarity of `target` preserves
  the zero-mean condition along the kernel iterates.
* **D4 `peskun_tierney_dirichlet_order`**: the Dirichlet form identity by expanding the square;
  the ordering termwise on off-diagonal entries.
* **D5 `barker_vs_mh_peskun`**: case split on `r ≤ 1`.
* **D6 `smc_ess_tempering_curvature`**: `log ESS = 2 log S₁ - log S₂` with both `S` sums of
  exponentials; differentiate twice with the chain rule and the quotient rule.
* **D7 `is_variance_chi2_identity`**: a.e. rewrite on `q > 0`, then linearity of the integral.
* **D8 `parallel_tempering_swap_detailed_balance`**: `min 1 r = r * min 1 (1 / r)` for `r > 0`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

open Phase3CascadeDeepSpec

/-! ## D1. Dobrushin TV contraction for finite-state Markov kernels -/

/-- The sharp (factor-`1`, not `2`) finite-state step behind Dobrushin's contraction.

For `d` with `∑ d = 0` and a test function `m` whose range on the support of the positive part of
`d` is at most `2 * α`, `∑ dᵢ mᵢ ≤ α * ∑ |dᵢ|`.  Writing `d = a - b` with `a, b ≥ 0` and using the
maximiser `k` of `m` on `a`'s support gives `∑ dᵢ mᵢ ≤ m_k ∑ aᵢ - ∑ bᵢ mᵢ = ∑ bᵢ (m_k - mᵢ)`. -/
private theorem dob_finite {n : ℕ} (d m : Fin n → ℝ) (α : ℝ)
    (hd0 : ∑ i, d i = 0)
    (hk : ∃ k : Fin n, 0 ≤ d k ∧ (∀ i, |m k - m i| ≤ 2 * α) ∧ (∀ i, 0 ≤ d i → m i ≤ m k)) :
    ∑ i, d i * m i ≤ α * ∑ i, |d i| := by
  classical
  obtain ⟨k, -, hrange, hkmax⟩ := hk
  set a : Fin n → ℝ := fun i => if 0 ≤ d i then d i else 0 with ha
  set b : Fin n → ℝ := fun i => if 0 ≤ d i then 0 else -d i with hb
  have hd : ∀ i, d i = a i - b i := by
    intro i
    simp only [ha, hb]
    by_cases h : 0 ≤ d i
    · simp [h]
    · simp [h]
  have habs : ∀ i, |d i| = a i + b i := by
    intro i
    simp only [ha, hb]
    by_cases h : 0 ≤ d i
    · simp [h, abs_of_nonneg h]
    · simp only [h, ↓reduceIte, zero_add]
      rw [← abs_neg (d i), abs_of_nonneg (by linarith : 0 ≤ -d i)]
  have hann : ∀ i, 0 ≤ a i := by
    intro i
    simp only [ha]
    split_ifs <;> linarith
  have hbnn : ∀ i, 0 ≤ b i := by
    intro i
    simp only [hb]
    split_ifs <;> linarith
  have hak : ∀ i, a i * m i ≤ a i * m k := by
    intro i
    by_cases h : 0 ≤ d i
    · have hai : a i = d i := by
        simp only [ha, h, ↓reduceIte]
      rw [hai]
      exact mul_le_mul_of_nonneg_left (hkmax i h) h
    · have hai : a i = 0 := by
        simp only [ha, h, ↓reduceIte]
      simp [hai]
  have hAB : ∑ i, a i = ∑ i, b i := by
    have h : ∑ i, a i - ∑ i, b i = ∑ i, d i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (hd i).symm
    linarith
  have hsum : ∑ i, |d i| = ∑ i, a i + ∑ i, b i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => habs i
  calc ∑ i, d i * m i = (∑ i, a i * m i) - ∑ i, b i * m i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hd i]; ring
    _ ≤ (∑ i, a i * m k) - ∑ i, b i * m i :=
        sub_le_sub_right (Finset.sum_le_sum fun i _ => hak i) _
    _ = (∑ i, a i) * m k - ∑ i, b i * m i := by
        rw [show (∑ i, a i) * m k = ∑ i, a i * m k from Finset.sum_mul _ _ _]
    _ = (∑ i, b i) * m k - ∑ i, b i * m i := by rw [hAB]
    _ = ∑ i, b i * (m k - m i) := by
        rw [Finset.sum_congr rfl fun i _ => mul_sub (b i) (m k) (m i), Finset.sum_sub_distrib,
          Finset.sum_mul]
    _ ≤ ∑ i, b i * (2 * α) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by have := le_abs_self (m k - m i); linarith [hrange i])
            (hbnn i)
    _ = (∑ i, b i) * (2 * α) := by rw [Finset.sum_mul]
    _ = α * ∑ i, |d i| := by
        rw [hsum, hAB]
        ring

theorem dobrushin_tv_contraction : CascadeVNext.Phase3CascadeDeepSpec.dobrushin_tv_contraction := by
  intro n P μ ν α _hP0 _hP1 hα hdob hsum
  have hd0 : ∑ i, (μ i - ν i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : ∀ j, matVecMul μ P j - matVecMul ν P j = ∑ i, (μ i - ν i) * P i j := by
    intro j
    rw [matVecMul, matVecMul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  by_cases hA : ∃ k, 0 ≤ μ k - ν k
  · obtain ⟨k₀, hk₀⟩ := hA
    obtain ⟨η, g, m, hη, hg, hm⟩ : ∃ η g m : Fin n → ℝ,
        η = (fun j => ∑ i, (μ i - ν i) * P i j) ∧
        g = (fun j => if 0 ≤ η j then (1 : ℝ) else -1) ∧
        m = (fun i => ∑ j, P i j * g j) := ⟨_, _, _, rfl, rfl, rfl⟩
    -- `|η|` is `g • η` for the sign function `g`.
    have hsign : ∀ j, |η j| = g j * η j := by
      intro j
      rw [hg]
      by_cases h : 0 ≤ η j
      · simp only [h, ↓reduceIte, abs_of_nonneg h, one_mul]
      · simp only [h, ↓reduceIte]
        rw [← abs_neg (η j), abs_of_nonneg (by linarith : 0 ≤ -η j)]
        ring
    have hsplitη : ∀ j, matVecMul μ P j - matVecMul ν P j = η j :=
      fun j => (hsplit j).trans (congrFun hη j).symm
    -- Duality: `∑ gⱼ ηⱼ = ∑ dᵢ (Pg)ᵢ`.
    have hcross : ∑ j, g j * η j = ∑ i, (μ i - ν i) * m i := by
      simp only [hη, hm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    -- The maximiser of `m` over the positive part of `d`.
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun i => 0 ≤ μ i - ν i)) m
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    have hrange : ∀ i, |m k - m i| ≤ 2 * α := by
      intro i
      have h1 : m k - m i = ∑ j, (P k j - P i j) * g j := by
        simp only [hm, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hg1 : ∀ j, |g j| = 1 := by
        intro j
        rw [hg]
        by_cases h : 0 ≤ η j <;> simp [h]
      have hrowk : ∀ i, ∑ j, |P k j - P i j| ≤ 2 * α := by
        intro i
        have h := mul_le_mul_of_nonneg_left (hdob k i) (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [h]
      rw [h1]
      calc |∑ j, (P k j - P i j) * g j| ≤ ∑ j, |(P k j - P i j) * g j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |P k j - P i j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, hg1 j, mul_one]
        _ ≤ 2 * α := hrowk i
    simp only [hsplitη]
    calc (1 / 2 : ℝ) * ∑ j, |η j| = (1 / 2 : ℝ) * ∑ j, g j * η j := by
          rw [Finset.sum_congr rfl fun j _ => hsign j]
      _ = (1 / 2 : ℝ) * ∑ i, (μ i - ν i) * m i := by rw [hcross]
      _ ≤ (1 / 2 : ℝ) * (α * ∑ i, |μ i - ν i|) :=
          mul_le_mul_of_nonneg_left
            (dob_finite (fun i => μ i - ν i) m α hd0
              ⟨k, (Finset.mem_filter.mp hk).2, hrange,
                fun i hi => hkmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩) (by norm_num)
      _ = α * ((1 / 2 : ℝ) * ∑ i, |μ i - ν i|) := by ring
  · have hA' : ∀ i, μ i - ν i < 0 := by
      intro i
      have hnp : ¬ 0 ≤ μ i - ν i := fun h => hA ⟨i, h⟩
      linarith
    have hdz : ∀ i, μ i - ν i = 0 := by
      have hs : ∑ i, -(μ i - ν i) = 0 := by rw [Finset.sum_neg_distrib, hd0, neg_zero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => show 0 ≤ -(μ i - ν i) by linarith [hA' i])).mp hs
      intro i
      exact neg_eq_zero.mp (hz i (Finset.mem_univ i))
    have hz : ∀ j, matVecMul μ P j - matVecMul ν P j = 0 := by
      intro j
      rw [hsplit j]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hdz i]
      ring
    rw [Finset.mul_sum]
    simp only [hz, abs_zero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hα (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _))

/-! ## D2. L²(π) self-adjointness and contraction of reversible kernels -/

theorem reversible_self_adjoint_l2 : CascadeVNext.Phase3CascadeDeepSpec.reversible_self_adjoint_l2 := by
  intro n target P f g hπ0 hP0 hP1 hrev
  have hL2 : ∀ u : Fin n → ℝ, l2Inner target u u = ∑ i, target i * (u i) ^ 2 := by
    intro u
    simp [l2Inner, sq, mul_assoc]
  constructor
  · have hexpand : ∀ a b : Fin n → ℝ,
        l2Inner target a (kernelApply P b) = ∑ i, ∑ j, target i * P i j * a i * b j := by
      intro a b
      simp only [l2Inner, kernelApply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsymm : ∀ a b : Fin n → ℝ, l2Inner target a b = l2Inner target b a := by
      intro a b
      simp only [l2Inner]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexpand, hsymm, hexpand g f, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [← hrev j i]; ring
  · calc l2Inner target (kernelApply P f) (kernelApply P f)
        = ∑ i, target i * (kernelApply P f i) ^ 2 := hL2 _
      _ ≤ ∑ i, target i * ∑ j, P i j * (f j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hπ0 i)
          have hcs : (∑ j, P i j * f j) ^ 2 ≤ (∑ j, P i j) * ∑ j, P i j * (f j) ^ 2 :=
            Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hP0 i j)
              (fun j _ => mul_nonneg (hP0 i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
          rw [hP1 i] at hcs
          simpa [kernelApply] using hcs
      _ = ∑ i, ∑ j, (target j * P j i) * (f j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [← hrev i j]; ring
      _ = ∑ j, ∑ i, (target j * P j i) * (f j) ^ 2 := Finset.sum_comm
      _ = ∑ j, target j * (f j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hterm : ∀ i, (target j * P j i) * (f j) ^ 2 = target j * (f j) ^ 2 * P j i :=
            fun i => by ring
          simp only [hterm, ← Finset.mul_sum, hP1 j, mul_one]
      _ = l2Inner target f f := (hL2 f).symm

/-! ## D3. Geometric variance decay under spectral contraction -/

theorem spectral_gap_variance_decay : CascadeVNext.Phase3CascadeDeepSpec.spectral_gap_variance_decay := by
  intro n target P ρ _hπ0 _hP0 hP1 hstat _hρ hgap f hf t
  have hpres : ∀ g : Fin n → ℝ, (∑ i, target i * g i = 0) →
      ∑ i, target i * kernelApply P g i = 0 := by
    intro g hg
    have hexp : ∑ i, target i * kernelApply P g i = ∑ j, (∑ i, target i * P i j) * g j := by
      simp only [kernelApply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    simp only [hstat]
    exact hg
  have hmain : ∀ t : ℕ, (∑ i, target i * kernelIter P t f i = 0) ∧
      l2Inner target (kernelIter P t f) (kernelIter P t f) ≤
        ρ ^ (2 * t) * l2Inner target f f := by
    intro t
    induction t with
    | zero =>
      simp only [kernelIter]
      exact ⟨hf, by simp⟩
    | succ t ih =>
      rw [kernelIter]
      refine ⟨hpres _ ih.1, ?_⟩
      calc l2Inner target (kernelApply P (kernelIter P t f)) (kernelApply P (kernelIter P t f))
          ≤ ρ ^ 2 * l2Inner target (kernelIter P t f) (kernelIter P t f) := hgap _ ih.1
        _ ≤ ρ ^ 2 * (ρ ^ (2 * t) * l2Inner target f f) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg ρ)
        _ = ρ ^ (2 * (t + 1)) * l2Inner target f f := by
            rw [Nat.mul_succ, pow_add]
            ring
  exact (hmain t).2

/-! ## D4. Peskun–Tierney Dirichlet form ordering -/

theorem peskun_tierney_dirichlet_order : CascadeVNext.Phase3CascadeDeepSpec.peskun_tierney_dirichlet_order := by
  intro n target P₁ P₂ f hπ0 hP₁ hP₂ hrev₁ _hrev₂ hoff
  have hL2 : l2Inner target f f = ∑ i, target i * (f i) ^ 2 := by simp [l2Inner, sq, mul_assoc]
  have hA : ∑ i, ∑ j, target i * P₁ i j * (f i) ^ 2 = ∑ i, target i * (f i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ j, target i * P₁ i j * (f i) ^ 2 = target i * (f i) ^ 2 * P₁ i j :=
      fun j => by ring
    simp only [hterm, ← Finset.mul_sum, hP₁ i, mul_one]
  have hC : ∑ i, ∑ j, target i * P₁ i j * (f j) ^ 2 = ∑ i, target i * (f i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ i, target i * P₁ i j * (f j) ^ 2 = target j * (f j) ^ 2 * P₁ j i := by
      intro i
      rw [← hrev₁ j i]
      ring
    simp only [hterm, ← Finset.mul_sum, hP₁ j, mul_one]
  have hB : ∑ i, ∑ j, target i * P₁ i j * (f i * f j) = l2Inner target f (kernelApply P₁ f) := by
    simp only [l2Inner, kernelApply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · have hterm : ∀ i j, target i * P₁ i j * (f i - f j) ^ 2 =
        target i * P₁ i j * (f i) ^ 2 - (target i * P₁ i j * (f i * f j)) -
          (target i * P₁ i j * (f i * f j)) + target i * P₁ i j * (f j) ^ 2 := by
      intro i j
      ring
    have hD : ∑ i, ∑ j, target i * P₁ i j * (f i - f j) ^ 2 =
        2 * (l2Inner target f f - l2Inner target f (kernelApply P₁ f)) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hA, hC, hB, hL2]
      ring
    simp only [dirichletForm]
    rw [hD]
    ring
  · have hle : ∀ i, ∑ j, target i * P₂ i j * (f i - f j) ^ 2 ≤
        ∑ j, target i * P₁ i j * (f i - f j) ^ 2 := by
      intro i
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp
      · calc target i * P₂ i j * (f i - f j) ^ 2
            = P₂ i j * (target i * (f i - f j) ^ 2) := by ring
          _ ≤ P₁ i j * (target i * (f i - f j) ^ 2) :=
              mul_le_mul_of_nonneg_right (hoff i j hij) (mul_nonneg (hπ0 i) (sq_nonneg _))
          _ = target i * P₁ i j * (f i - f j) ^ 2 := by ring
    simp only [dirichletForm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle i) (by norm_num)

/-! ## D5. Pointwise dominance of Metropolis–Hastings over Barker acceptance -/

theorem barker_vs_mh_peskun : CascadeVNext.Phase3CascadeDeepSpec.barker_vs_mh_peskun := by
  intro r hr
  by_cases h : r ≤ 1
  · rw [min_eq_right h, div_lt_iff₀ (show (0 : ℝ) < 1 + r by linarith)]
    nlinarith
  · rw [min_eq_left (show 1 ≤ r by linarith), div_lt_iff₀ (show (0 : ℝ) < 1 + r by linarith)]
    linarith

/-! ## D6. Exact curvature of log-ESS along a tempering step at β = 0 -/

/-- One step of the chain rule for `exp (b * u) * u ^ k`. -/
private theorem hasDerivAt_exp_mul_pow (u : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun b : ℝ => Real.exp (b * u) * u ^ k) (Real.exp (x * u) * u ^ (k + 1)) x := by
  have h1 : HasDerivAt (fun b : ℝ => Real.exp (b * u)) (Real.exp (x * u) * u) x :=
    by simpa [Function.comp_def] using
      (hasDerivAt_exp (x * u)).comp x ((hasDerivAt_id x).mul_const u)
  convert h1.mul_const (u ^ k) using 1
  ring

/-- Derivative of the moment sums `∑ exp (b * w i) * w i ^ k`. -/
private theorem hasDerivAt_sum_exp_mul_pow (n : ℕ) (w : Fin n → ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * w i) * w i ^ k)
      (∑ i, Real.exp (x * w i) * w i ^ (k + 1)) x := by
  have h := HasDerivAt.sum (u := Finset.univ) fun i _ => hasDerivAt_exp_mul_pow (w i) k x
  have hfun : (fun b : ℝ => ∑ i, Real.exp (b * w i) * w i ^ k) =
      ∑ i, (fun b : ℝ => Real.exp (b * w i) * w i ^ k) := by
    funext b
    simp [Finset.sum_apply]
  rw [hfun]
  exact h

private theorem sum_exp_pos {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (hn : 0 < n) :
    0 < ∑ i, Real.exp (b * w i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The derivative of `β ↦ log (temperedEss ℓ β)`. -/
private def logEssDeriv (n : ℕ) (ℓ : Fin n → ℝ) : ℝ → ℝ :=
  fun β => ((∑ i, Real.exp (β * ℓ i) * ℓ i) / ∑ i, Real.exp (β * ℓ i) +
      (∑ i, Real.exp (β * ℓ i) * ℓ i) / ∑ i, Real.exp (β * ℓ i)) -
    (∑ i, Real.exp (β * (2 * ℓ i)) * (2 * ℓ i)) / ∑ i, Real.exp (β * (2 * ℓ i))

/-- The raw sums at `β = 0`. -/
private theorem exp_zero_sums (n : ℕ) (ℓ : Fin n → ℝ) :
    (∑ i, Real.exp (0 * ℓ i)) = (n : ℝ) ∧
    (∑ i, Real.exp (0 * ℓ i) * ℓ i) = ∑ i, ℓ i ∧
    (∑ i, Real.exp (0 * ℓ i) * ℓ i ^ 2) = ∑ i, ℓ i ^ 2 ∧
    (∑ i, Real.exp (0 * (2 * ℓ i))) = (n : ℝ) ∧
    (∑ i, Real.exp (0 * (2 * ℓ i)) * (2 * ℓ i)) = 2 * ∑ i, ℓ i ∧
    (∑ i, Real.exp (0 * (2 * ℓ i)) * (2 * ℓ i) ^ 2) = 4 * ∑ i, ℓ i ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← Finset.mul_sum]
  · simp only [zero_mul, Real.exp_zero, one_mul, mul_pow]
    norm_num
    rw [← Finset.mul_sum]

private theorem hasDerivAt_logTemperedEss (n : ℕ) (ℓ : Fin n → ℝ) (hn : 0 < n) (β : ℝ) :
    HasDerivAt (fun b => Real.log (temperedEss ℓ b)) (logEssDeriv n ℓ β) β := by
  have hS : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * ℓ i))
      (∑ i, Real.exp (β * ℓ i) * ℓ i) β := by
    simpa using hasDerivAt_sum_exp_mul_pow n ℓ 0 β
  have hT : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * (2 * ℓ i)))
      (∑ i, Real.exp (β * (2 * ℓ i)) * (2 * ℓ i)) β := by
    simpa using hasDerivAt_sum_exp_mul_pow n (fun i => 2 * ℓ i) 0 β
  have hfun : (fun b : ℝ => Real.log (temperedEss ℓ b)) =
      fun b => (Real.log (∑ i, Real.exp (b * ℓ i)) + Real.log (∑ i, Real.exp (b * ℓ i))) -
        Real.log (∑ i, Real.exp (b * (2 * ℓ i))) := by
    funext b
    have h2 : ∑ i, Real.exp (2 * b * ℓ i) = ∑ i, Real.exp (b * (2 * ℓ i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 2 * b * ℓ i = b * (2 * ℓ i) by ring]
    show Real.log ((∑ i, Real.exp (b * ℓ i)) ^ 2 / ∑ i, Real.exp (2 * b * ℓ i)) = _
    calc Real.log ((∑ i, Real.exp (b * ℓ i)) ^ 2 / ∑ i, Real.exp (2 * b * ℓ i))
        = Real.log ((∑ i, Real.exp (b * ℓ i)) ^ 2 / ∑ i, Real.exp (b * (2 * ℓ i))) := by rw [h2]
      _ = Real.log ((∑ i, Real.exp (b * ℓ i)) ^ 2) - Real.log (∑ i, Real.exp (b * (2 * ℓ i))) :=
          Real.log_div (pow_ne_zero _ (ne_of_gt (sum_exp_pos ℓ b hn)))
            (ne_of_gt (sum_exp_pos _ b hn))
      _ = _ := by
          have hpos := ne_of_gt (sum_exp_pos ℓ b hn)
          rw [sq, Real.log_mul hpos hpos]
  rw [hfun]
  exact ((hS.log (ne_of_gt (sum_exp_pos ℓ β hn))).add
    (hS.log (ne_of_gt (sum_exp_pos ℓ β hn)))).sub (hT.log (ne_of_gt (sum_exp_pos _ β hn)))

private theorem logEssDeriv_zero (n : ℕ) (ℓ : Fin n → ℝ) (hn : 0 < n) : logEssDeriv n ℓ 0 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exp_zero_sums n ℓ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  rw [logEssDeriv, h1, h2, h4, h5]
  field_simp [hn']
  ring

private theorem hasDerivAt_logEssDeriv_zero (n : ℕ) (ℓ : Fin n → ℝ) (hn : 0 < n) :
    HasDerivAt (logEssDeriv n ℓ)
      (-2 * ((∑ i, (ℓ i - (∑ i, ℓ i) / (n : ℝ)) ^ 2) / (n : ℝ))) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exp_zero_sums n ℓ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hS : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * ℓ i))
      (∑ i, Real.exp (0 * ℓ i) * ℓ i) 0 := by
    simpa using hasDerivAt_sum_exp_mul_pow n ℓ 0 0
  have hP : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * ℓ i) * ℓ i)
      (∑ i, Real.exp (0 * ℓ i) * ℓ i ^ 2) 0 := by
    simpa using hasDerivAt_sum_exp_mul_pow n ℓ 1 0
  have hT : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * (2 * ℓ i)))
      (∑ i, Real.exp (0 * (2 * ℓ i)) * (2 * ℓ i)) 0 := by
    simpa using hasDerivAt_sum_exp_mul_pow n (fun i => 2 * ℓ i) 0 0
  have hQ : HasDerivAt (fun b : ℝ => ∑ i, Real.exp (b * (2 * ℓ i)) * (2 * ℓ i))
      (∑ i, Real.exp (0 * (2 * ℓ i)) * (2 * ℓ i) ^ 2) 0 := by
    simpa using hasDerivAt_sum_exp_mul_pow n (fun i => 2 * ℓ i) 1 0
  have hd := ((hP.div hS (by rw [h1]; exact hn')).add
    (hP.div hS (by rw [h1]; exact hn'))).sub (hQ.div hT (by rw [h4]; exact hn'))
  unfold logEssDeriv
  convert hd using 1
  rw [h1, h2, h3, h4, h5, h6]
  have hkey : ∑ i, (ℓ i - (∑ i, ℓ i) / (n : ℝ)) ^ 2 =
      (∑ i, ℓ i ^ 2) - (∑ i, ℓ i) ^ 2 / (n : ℝ) := by
    set m := (∑ i, ℓ i) / (n : ℝ) with hm
    have hterm : ∀ i, (ℓ i - m) ^ 2 = ℓ i ^ 2 - 2 * m * ℓ i + m ^ 2 := fun i => by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2' : ∑ i, 2 * m * ℓ i = 2 * m * ∑ i, ℓ i := by
      rw [Finset.mul_sum]
    have h3' : ∑ _i : Fin n, m ^ 2 = (n : ℝ) * m ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h2', h3', hm]
    field_simp [hn']
    ring
  rw [hkey]
  field_simp [hn']
  ring

theorem smc_ess_tempering_curvature : CascadeVNext.Phase3CascadeDeepSpec.smc_ess_tempering_curvature := by
  intro n ℓ hn
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_logTemperedEss n ℓ hn 0
    rw [logEssDeriv_zero n ℓ hn] at h
    exact h
  · rw [funext fun β => (hasDerivAt_logTemperedEss n ℓ hn β).deriv]
    exact hasDerivAt_logEssDeriv_zero n ℓ hn

/-! ## D7. Importance sampling variance = Z² · χ²(p ‖ q) -/

theorem is_variance_chi2_identity : CascadeVNext.Phase3CascadeDeepSpec.is_variance_chi2_identity := by
  intro Ω _ μ p q Z _hZ _hp hq hpI hqI hp1 hq1 hpqI
  have hae : (fun x => q x * (Z * p x / q x - Z) ^ 2) =ᶠ[MeasureTheory.ae μ]
      fun x => Z ^ 2 * (p x ^ 2 / q x) - 2 * Z ^ 2 * p x + Z ^ 2 * q x := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hxq : q x ≠ 0 := ne_of_gt (hq x)
    field_simp [hxq]
    ring
  have hI1 : Integrable (fun x => Z ^ 2 * (p x ^ 2 / q x)) μ := hpqI.const_mul _
  have hI2 : Integrable (fun x => 2 * Z ^ 2 * p x) μ := hpI.const_mul _
  have hI3 : Integrable (fun x => Z ^ 2 * q x) μ := hqI.const_mul _
  calc ∫ x, q x * (Z * p x / q x - Z) ^ 2 ∂μ
      = ∫ x, (Z ^ 2 * (p x ^ 2 / q x) - 2 * Z ^ 2 * p x) + Z ^ 2 * q x ∂μ :=
          MeasureTheory.integral_congr_ae hae
    _ = (∫ x, Z ^ 2 * (p x ^ 2 / q x) - 2 * Z ^ 2 * p x ∂μ) + ∫ x, Z ^ 2 * q x ∂μ :=
          MeasureTheory.integral_add
            ((hI1.sub hI2) : Integrable (fun x => Z ^ 2 * (p x ^ 2 / q x) - 2 * Z ^ 2 * p x) μ) hI3
    _ = ((∫ x, Z ^ 2 * (p x ^ 2 / q x) ∂μ) - ∫ x, 2 * Z ^ 2 * p x ∂μ) + ∫ x, Z ^ 2 * q x ∂μ :=
          congrArg (fun t : ℝ => t + ∫ x, Z ^ 2 * q x ∂μ) (MeasureTheory.integral_sub hI1 hI2)
    _ = Z ^ 2 * ((∫ x, p x ^ 2 / q x ∂μ) - 1) := by
          simp only [MeasureTheory.integral_const_mul _ _, hp1, hq1]
          ring

/-! ## D8. Parallel-tempering (replica-exchange) swap detailed balance -/

theorem parallel_tempering_swap_detailed_balance : CascadeVNext.Phase3CascadeDeepSpec.parallel_tempering_swap_detailed_balance := by
  intro β₁ β₂ ℓx ℓy p₀x p₀y _hx _hy
  set r := Real.exp ((β₂ - β₁) * (ℓx - ℓy)) with hr
  have hrpos : 0 < r := Real.exp_pos _
  have hryx : Real.exp ((β₂ - β₁) * (ℓy - ℓx)) = 1 / r := by
    have hneg : (β₂ - β₁) * (ℓy - ℓx) = -((β₂ - β₁) * (ℓx - ℓy)) := by ring
    rw [hneg, Real.exp_neg, hr, one_div]
  -- `min 1 r = r * min 1 (1 / r)` for `r > 0`.
  have hkey : min 1 r = r * min 1 (1 / r) := by
    by_cases h : r ≤ 1
    · rw [min_eq_right h, min_eq_left ((le_div_iff₀ hrpos).2 (by nlinarith)), mul_one]
    · rw [min_eq_left (show 1 ≤ r by linarith),
        min_eq_right ((div_le_iff₀ hrpos).2 (by nlinarith)), one_div,
        mul_inv_cancel₀ (ne_of_gt hrpos)]
  show (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * min 1 r =
    (p₀y * Real.exp (β₁ * ℓy) * (p₀x * Real.exp (β₂ * ℓx))) *
      min 1 (Real.exp ((β₂ - β₁) * (ℓy - ℓx)))
  rw [hkey, hryx]
  -- The swap ratio multiplies the pair `(exp (β₁ ℓx), exp (β₂ ℓy))`.
  have hexp : Real.exp (β₁ * ℓx) * Real.exp (β₂ * ℓy) * r =
      Real.exp (β₂ * ℓx) * Real.exp (β₁ * ℓy) := by
    rw [hr]
    simp only [← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  calc (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * (r * min 1 (1 / r))
      = ((p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * r) * min 1 (1 / r) := by
        ring
    _ = (p₀y * Real.exp (β₁ * ℓy) * (p₀x * Real.exp (β₂ * ℓx))) * min 1 (1 / r) := by
        have h2 : (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * r =
            p₀x * p₀y * (Real.exp (β₁ * ℓx) * Real.exp (β₂ * ℓy) * r) := by ring
        rw [h2, hexp]
        ring

namespace Phase3CascadeDeep

/-- Alias of `CascadeVNext.dobrushin_tv_contraction` under the module's own namespace. -/
theorem dobrushin_tv_contraction : CascadeVNext.Phase3CascadeDeepSpec.dobrushin_tv_contraction :=
  CascadeVNext.dobrushin_tv_contraction

/-- Alias of `CascadeVNext.reversible_self_adjoint_l2` under the module's own namespace. -/
theorem reversible_self_adjoint_l2 : CascadeVNext.Phase3CascadeDeepSpec.reversible_self_adjoint_l2 :=
  CascadeVNext.reversible_self_adjoint_l2

/-- Alias of `CascadeVNext.spectral_gap_variance_decay` under the module's own namespace. -/
theorem spectral_gap_variance_decay : CascadeVNext.Phase3CascadeDeepSpec.spectral_gap_variance_decay :=
  CascadeVNext.spectral_gap_variance_decay

/-- Alias of `CascadeVNext.peskun_tierney_dirichlet_order` under the module's own namespace. -/
theorem peskun_tierney_dirichlet_order : CascadeVNext.Phase3CascadeDeepSpec.peskun_tierney_dirichlet_order :=
  CascadeVNext.peskun_tierney_dirichlet_order

/-- Alias of `CascadeVNext.barker_vs_mh_peskun` under the module's own namespace. -/
theorem barker_vs_mh_peskun : CascadeVNext.Phase3CascadeDeepSpec.barker_vs_mh_peskun :=
  CascadeVNext.barker_vs_mh_peskun

/-- Alias of `CascadeVNext.smc_ess_tempering_curvature` under the module's own namespace. -/
theorem smc_ess_tempering_curvature : CascadeVNext.Phase3CascadeDeepSpec.smc_ess_tempering_curvature :=
  CascadeVNext.smc_ess_tempering_curvature

/-- Alias of `CascadeVNext.is_variance_chi2_identity` under the module's own namespace. -/
theorem is_variance_chi2_identity : CascadeVNext.Phase3CascadeDeepSpec.is_variance_chi2_identity :=
  CascadeVNext.is_variance_chi2_identity

/-- Alias of `CascadeVNext.parallel_tempering_swap_detailed_balance` under the module's own namespace. -/
theorem parallel_tempering_swap_detailed_balance : CascadeVNext.Phase3CascadeDeepSpec.parallel_tempering_swap_detailed_balance :=
  CascadeVNext.parallel_tempering_swap_detailed_balance

end Phase3CascadeDeep

end CascadeVNext

#print axioms CascadeVNext.dobrushin_tv_contraction
#print axioms CascadeVNext.reversible_self_adjoint_l2
#print axioms CascadeVNext.spectral_gap_variance_decay
#print axioms CascadeVNext.peskun_tierney_dirichlet_order
#print axioms CascadeVNext.barker_vs_mh_peskun
#print axioms CascadeVNext.smc_ess_tempering_curvature
#print axioms CascadeVNext.is_variance_chi2_identity
#print axioms CascadeVNext.parallel_tempering_swap_detailed_balance
#print axioms CascadeVNext.Phase3CascadeDeep.dobrushin_tv_contraction
#print axioms CascadeVNext.Phase3CascadeDeep.reversible_self_adjoint_l2
#print axioms CascadeVNext.Phase3CascadeDeep.spectral_gap_variance_decay
#print axioms CascadeVNext.Phase3CascadeDeep.peskun_tierney_dirichlet_order
#print axioms CascadeVNext.Phase3CascadeDeep.barker_vs_mh_peskun
#print axioms CascadeVNext.Phase3CascadeDeep.smc_ess_tempering_curvature
#print axioms CascadeVNext.Phase3CascadeDeep.is_variance_chi2_identity
#print axioms CascadeVNext.Phase3CascadeDeep.parallel_tempering_swap_detailed_balance
