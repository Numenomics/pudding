import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cascade v0.6: Intra-`logsumexp` mode scouting, signed logistic canonicalization,
# and composite multiplicative + truncation error bounds

Formalizes the core algebraic and analytical identities for:

1. **Intra-`logsumexp` tempered mode scouting (`numenomics#77` Pass 2)**:
   tempered log-sum-exp bounds, normalized probability weights, exact mode-order
   preservation, and power-law lifting of minor-mode ratios for `0 < β ≤ 1`.
2. **Shifted-equivalent signed logistic forest canonicalization (`numenomics#75`)**:
   the exact signed logistic-to-`cosh` identity, the global vertex-shift and
   sign-propagation canonicalization theorem on arbitrary finite graphs, and
   sign-flip invariance of the canonical log-density.
3. **Composite multiplicative + truncation TV and log-evidence error bounds
   (`numenomics#75` scalar trees & `numenomics#77` Gauss-Hermite leaves)**:
   normalizer bounds, exact log-evidence error bound (with the zero-truncation
   corollary), and total-variation bounds (both the tight `(1 - τ)(1 - exp(-2δ))`
   form and the coarser `exp(2δ) - 1` form).
-/

noncomputable section

namespace Cascade.Transforms.IntraLogSumExpAndTreeV06

open scoped BigOperators

/-! ## 1. Intra-`logsumexp` tempered mode scouting -/

/-- Tempered log-sum-exp objective at inverse temperature `β` over `K` components. -/
def temperedLse {K : ℕ} (β : ℝ) (a : Fin K → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ k : Fin K, Real.exp (β * a k))

/-- Normalized tempered mixture weights at inverse temperature `β`. -/
def temperedWeight {K : ℕ} (β : ℝ) (a : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (β * a k) / ∑ j : Fin K, Real.exp (β * a j)

private lemma sum_exp_pos {K : ℕ} (hK : 0 < K) (β : ℝ) (a : Fin K → ℝ) :
    0 < ∑ j : Fin K, Real.exp (β * a j) := by
  have hk : (⟨0, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hK⟩, hk⟩

private lemma sum_exp_pos_of_mem {K : ℕ} (β : ℝ) (a : Fin K → ℝ) (k : Fin K) :
    0 < ∑ j : Fin K, Real.exp (β * a j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩

/-- At `β = 1`, `temperedLse` recovers the unmodified mixture `logsumexp`. -/
theorem temperedLse_one {K : ℕ} (a : Fin K → ℝ) :
    temperedLse 1 a = Real.log (∑ k : Fin K, Real.exp (a k)) := by
  simp [temperedLse]

/-- Every component log-density lower-bounds `temperedLse β a` for `β > 0`. -/
theorem temperedLse_ge_entry {K : ℕ} {β : ℝ} (hβ : 0 < β) (a : Fin K → ℝ) (k : Fin K) :
    a k ≤ temperedLse β a := by
  unfold temperedLse
  have hle : Real.exp (β * a k) ≤ ∑ j : Fin K, Real.exp (β * a j) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  have hlog : β * a k ≤ Real.log (∑ j : Fin K, Real.exp (β * a j)) := by
    rw [← Real.log_exp (β * a k)]
    exact Real.log_le_log (Real.exp_pos _) hle
  have hinv : 0 < 1 / β := one_div_pos.mpr hβ
  have hmul := mul_le_mul_of_nonneg_left hlog hinv.le
  have hcancel : (1 / β) * (β * a k) = a k := by field_simp [hβ.ne']
  rwa [hcancel] at hmul

/-- Any uniform upper bound `M` on the entries yields `temperedLse β a ≤ M + log K / β`. -/
theorem temperedLse_le_max_add {K : ℕ} (hK : 0 < K) {β M : ℝ} (hβ : 0 < β)
    (a : Fin K → ℝ) (hM : ∀ k : Fin K, a k ≤ M) :
    temperedLse β a ≤ M + Real.log (K : ℝ) / β := by
  unfold temperedLse
  have hsum_le : ∑ k : Fin K, Real.exp (β * a k) ≤ (K : ℝ) * Real.exp (β * M) := by
    calc ∑ k : Fin K, Real.exp (β * a k)
        ≤ ∑ _k : Fin K, Real.exp (β * M) :=
          Finset.sum_le_sum fun k _ =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM k) hβ.le)
      _ = (K : ℝ) * Real.exp (β * M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog : Real.log (∑ k : Fin K, Real.exp (β * a k)) ≤ Real.log (K : ℝ) + β * M := by
    calc Real.log (∑ k : Fin K, Real.exp (β * a k))
        ≤ Real.log ((K : ℝ) * Real.exp (β * M)) :=
          Real.log_le_log (sum_exp_pos hK β a) hsum_le
      _ = Real.log (K : ℝ) + Real.log (Real.exp (β * M)) :=
          Real.log_mul hKpos.ne' (Real.exp_pos _).ne'
      _ = Real.log (K : ℝ) + β * M := by rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hβ).le
  have hrhs : (1 / β) * (Real.log (K : ℝ) + β * M) = M + Real.log (K : ℝ) / β := by
    field_simp [hβ.ne']
    ring
  rwa [hrhs] at hmul

/-- Every tempered weight is strictly positive. -/
theorem temperedWeight_pos {K : ℕ} (β : ℝ) (a : Fin K → ℝ) (k : Fin K) :
    0 < temperedWeight β a k :=
  div_pos (Real.exp_pos _) (sum_exp_pos_of_mem β a k)

/-- Tempered weights sum to `1` whenever `K > 0`. -/
theorem temperedWeight_sum_one {K : ℕ} (hK : 0 < K) (β : ℝ) (a : Fin K → ℝ) :
    ∑ k : Fin K, temperedWeight β a k = 1 := by
  unfold temperedWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (sum_exp_pos hK β a).ne'

/-- Tempering preserves the exact ordering of component log-densities for every `β > 0`. -/
theorem temperedWeight_order_preserving {K : ℕ} {β : ℝ} (hβ : 0 < β)
    (a : Fin K → ℝ) (i j : Fin K) :
    a i ≤ a j ↔ temperedWeight β a i ≤ temperedWeight β a j := by
  unfold temperedWeight
  have hZ : 0 < ∑ k : Fin K, Real.exp (β * a k) := sum_exp_pos_of_mem β a i
  rw [div_le_div_iff_of_pos_right hZ, Real.exp_le_exp]
  exact ⟨fun h => mul_le_mul_of_nonneg_left h hβ.le,
    fun h => le_of_mul_le_mul_left h hβ⟩

/-- Pairwise tempered weight ratios equal the `β`-th power of the untempered weight ratios. -/
theorem temperedWeight_ratio_power {K : ℕ} (β : ℝ) (a : Fin K → ℝ) (i j : Fin K) :
    temperedWeight β a i / temperedWeight β a j =
      (temperedWeight 1 a i / temperedWeight 1 a j) ^ β := by
  unfold temperedWeight
  have hZβ : (∑ k : Fin K, Real.exp (β * a k)) ≠ 0 := (sum_exp_pos_of_mem β a i).ne'
  have hZ1 : (∑ k : Fin K, Real.exp (1 * a k)) ≠ 0 := (sum_exp_pos_of_mem 1 a i).ne'
  rw [div_div_div_cancel_right₀ hZβ, div_div_div_cancel_right₀ hZ1]
  rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_mul]
  congr 1
  ring

/-- For `β ≤ 1` (in particular `0 < β ≤ 1`), suppressed minor modes (`a i ≤ a j`) are weakly
lifted toward parity. -/
theorem temperedWeight_ratio_lifted {K : ℕ} {β : ℝ} (hβ1 : β ≤ 1)
    (a : Fin K → ℝ) {i j : Fin K} (hij : a i ≤ a j) :
    temperedWeight 1 a i / temperedWeight 1 a j ≤
      temperedWeight β a i / temperedWeight β a j := by
  rw [temperedWeight_ratio_power β a i j]
  set r := temperedWeight 1 a i / temperedWeight 1 a j
  have hr_pos : 0 < r := div_pos (temperedWeight_pos 1 a i) (temperedWeight_pos 1 a j)
  have hr_le_one : r ≤ 1 := by
    rw [div_le_one (temperedWeight_pos 1 a j)]
    exact (temperedWeight_order_preserving one_pos a i j).mp hij
  calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
    _ ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hβ1

/-- For `β < 1` (in particular `0 < β < 1`), strictly suppressed minor modes (`a i < a j`) are
strictly lifted. -/
theorem temperedWeight_ratio_strictly_lifted {K : ℕ} {β : ℝ} (hβ1 : β < 1)
    (a : Fin K → ℝ) {i j : Fin K} (hij : a i < a j) :
    temperedWeight 1 a i / temperedWeight 1 a j <
      temperedWeight β a i / temperedWeight β a j := by
  rw [temperedWeight_ratio_power β a i j]
  set r := temperedWeight 1 a i / temperedWeight 1 a j
  have hr_pos : 0 < r := div_pos (temperedWeight_pos 1 a i) (temperedWeight_pos 1 a j)
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (temperedWeight_pos 1 a j)]
    have hZ : 0 < ∑ k : Fin K, Real.exp (1 * a k) := sum_exp_pos_of_mem 1 a i
    unfold temperedWeight
    rw [div_lt_div_iff_of_pos_right hZ, Real.exp_lt_exp]
    linarith
  calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
    _ < r ^ β := Real.rpow_lt_rpow_of_exponent_gt hr_pos hr_lt_one hβ1

/-! ## 2. Shifted-equivalent signed logistic forest canonicalization -/

private lemma cosh_mul_sign {r x : ℝ} (hr : r ^ 2 = 1) :
    Real.cosh (r * x) = Real.cosh x := by
  have hr' : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr
  rcases hr' with rfl | rfl
  · simp
  · simp [Real.cosh_neg]

/-- Exact scalar identity rewriting a signed logistic log-factor as a linear term minus
`log (2 * cosh (η / 2))`. -/
theorem signed_logistic_to_cosh {r η : ℝ} (hr : r ^ 2 = 1) :
    -Real.log (1 + Real.exp (-(r * η))) =
      (r * η) / 2 - Real.log (2 * Real.cosh (η / 2)) := by
  have hfact : 1 + Real.exp (-(r * η)) =
      Real.exp (-(r * η) / 2) * (2 * Real.cosh (η / 2)) := by
    rw [← cosh_mul_sign hr (x := η / 2), Real.cosh_eq]
    have h2 : 2 * ((Real.exp (r * (η / 2)) + Real.exp (-(r * (η / 2)))) / 2) =
        Real.exp (r * η / 2) + Real.exp (-(r * η / 2)) := by
      ring_nf
    rw [h2, mul_add, ← Real.exp_add, ← Real.exp_add]
    have ha : -(r * η) / 2 + r * η / 2 = 0 := by ring
    have hb : -(r * η) / 2 + -(r * η / 2) = -(r * η) := by ring
    rw [ha, hb, Real.exp_zero]
  have hcosh_pos : 0 < 2 * Real.cosh (η / 2) := by
    have := Real.cosh_pos (η / 2)
    linarith
  rw [hfact, Real.log_mul (Real.exp_pos _).ne' hcosh_pos.ne', Real.log_exp]
  ring

/-- Vertex shift vector induced by the linear halves of the signed logistic edge factors. -/
def shiftH {n m : ℕ} (u v : Fin m → Fin n) (r s_u s_v : Fin m → ℝ) (i : Fin n) : ℝ :=
  (1 / 2) * (∑ e : Fin m, if u e = i then r e * s_u e else 0) +
    (1 / 2) * (∑ e : Fin m, if v e = i then r e * s_v e else 0)

/-- Constant term produced by completing the square around `shiftH`. -/
def canonicalConst {n m : ℕ} (u v : Fin m → Fin n) (r s_u s_v g : Fin m → ℝ) : ℝ :=
  (1 / 2) * (∑ e : Fin m, r e * g e + ∑ i : Fin n, (shiftH u v r s_u s_v i) ^ 2)

/-- Canonical `cosh` edge offset after vertex shifting and sign propagation. -/
def canonicalBias {n m : ℕ} (u v : Fin m → Fin n) (r s_u s_v g : Fin m → ℝ)
    (a : Fin n → ℝ) (e : Fin m) : ℝ :=
  s_u e * a (u e) * (g e + s_u e * shiftH u v r s_u s_v (u e) + s_v e * shiftH u v r s_u s_v (v e))

/-- Canonicalized log-density with standard Gaussian vertex prior and `cosh` edge potentials. -/
def canonicalLogDensity {n m : ℕ} (u v : Fin m → Fin n) (b : Fin m → ℝ) (z : Fin n → ℝ) : ℝ :=
  -(1 / 2) * ∑ i : Fin n, (z i) ^ 2 -
    ∑ e : Fin m, Real.log (2 * Real.cosh ((z (u e) - z (v e) + b e) / 2))

private lemma sum_edge_weight_eq_sum_vertex {n m : ℕ}
    (idx : Fin m → Fin n) (w : Fin m → ℝ) (x : Fin n → ℝ) :
    ∑ e : Fin m, w e * x (idx e) =
      ∑ i : Fin n, (∑ e : Fin m, if idx e = i then w e else 0) * x i := by
  calc ∑ e : Fin m, w e * x (idx e)
      = ∑ e : Fin m, ∑ i : Fin n, (if idx e = i then w e else 0) * x i := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
    _ = ∑ i : Fin n, ∑ e : Fin m, (if idx e = i then w e else 0) * x i :=
        Finset.sum_comm
    _ = ∑ i : Fin n, (∑ e : Fin m, if idx e = i then w e else 0) * x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

/-- Exact global canonicalization identity: under the vertex shift `x i = h i + a i * z i`
and edge sign-propagation invariant `a (v e) = -(s_u e * s_v e * a (u e))`, a standard Gaussian
plus signed logistic edge factors equals a constant plus `canonicalLogDensity`. -/
theorem signed_logistic_canonical_identity {n m : ℕ}
    (u v : Fin m → Fin n)
    (r s_u s_v g : Fin m → ℝ)
    (hr : ∀ e, (r e) ^ 2 = 1)
    (hsu : ∀ e, (s_u e) ^ 2 = 1)
    (hsv : ∀ e, (s_v e) ^ 2 = 1)
    (a : Fin n → ℝ)
    (ha : ∀ i, (a i) ^ 2 = 1)
    (hprop : ∀ e, a (v e) = -(s_u e * s_v e * a (u e)))
    (z : Fin n → ℝ) :
    let h := shiftH u v r s_u s_v
    let x := fun i => h i + a i * z i
    let C := canonicalConst u v r s_u s_v g
    let b := canonicalBias u v r s_u s_v g a;
    -(1 / 2) * ∑ i : Fin n, (x i) ^ 2 +
        ∑ e : Fin m, (-Real.log (1 + Real.exp (-(r e * (g e + s_u e * x (u e) + s_v e * x (v e)))))) =
      C + canonicalLogDensity u v b z := by
  intro h x C b
  have hlog :
      ∑ e : Fin m, (-Real.log (1 + Real.exp (-(r e * (g e + s_u e * x (u e) + s_v e * x (v e)))))) =
        (∑ e : Fin m, r e * (g e + s_u e * x (u e) + s_v e * x (v e)) / 2) -
          ∑ e : Fin m, Real.log (2 * Real.cosh ((g e + s_u e * x (u e) + s_v e * x (v e)) / 2)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => signed_logistic_to_cosh (hr e)
  rw [hlog]
  have hlin :
      ∑ e : Fin m, r e * (g e + s_u e * x (u e) + s_v e * x (v e)) / 2 =
        (1 / 2) * ∑ e : Fin m, r e * g e + ∑ i : Fin n, h i * x i := by
    have hsplit : ∀ e : Fin m,
        r e * (g e + s_u e * x (u e) + s_v e * x (v e)) / 2 =
          (1 / 2) * (r e * g e) +
            (1 / 2) * (r e * s_u e * x (u e)) +
            (1 / 2) * (r e * s_v e * x (v e)) := fun e => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_edge_weight_eq_sum_vertex u (fun e => r e * s_u e) x,
        sum_edge_weight_eq_sum_vertex v (fun e => r e * s_v e) x]
    have hcomb :
        (1 / 2) * ∑ i : Fin n, (∑ e : Fin m, if u e = i then r e * s_u e else 0) * x i +
          (1 / 2) * ∑ i : Fin n, (∑ e : Fin m, if v e = i then r e * s_v e else 0) * x i =
          ∑ i : Fin n, h i * x i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = shiftH u v r s_u s_v i * x i
      unfold shiftH
      ring
    linarith
  have hquad :
      -(1 / 2) * ∑ i : Fin n, (x i) ^ 2 + ∑ i : Fin n, h i * x i =
        (1 / 2) * ∑ i : Fin n, (h i) ^ 2 - (1 / 2) * ∑ i : Fin n, (z i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hai := ha i
    dsimp only [x]
    nlinarith
  have hcosh :
      ∑ e : Fin m, Real.log (2 * Real.cosh ((g e + s_u e * x (u e) + s_v e * x (v e)) / 2)) =
        ∑ e : Fin m, Real.log (2 * Real.cosh ((z (u e) - z (v e) + b e) / 2)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hσ_sq : (s_u e * a (u e)) ^ 2 = 1 := by
      have h1 := hsu e
      have h2 := ha (u e)
      nlinarith
    have harg : (s_u e * a (u e)) * ((g e + s_u e * x (u e) + s_v e * x (v e)) / 2) =
        (z (u e) - z (v e) + b e) / 2 := by
      have hv := hprop e
      dsimp only [x, b, canonicalBias, h]
      rw [hv]
      rcases sq_eq_one_iff.mp (hsu e) with h1 | h1 <;>
        rcases sq_eq_one_iff.mp (hsv e) with h2 | h2 <;>
        rcases sq_eq_one_iff.mp (ha (u e)) with h3 | h3 <;>
        simp [h1, h2, h3] <;> ring
    have hcosh_e : Real.cosh ((g e + s_u e * x (u e) + s_v e * x (v e)) / 2) =
        Real.cosh ((z (u e) - z (v e) + b e) / 2) := by
      rw [← cosh_mul_sign hσ_sq, harg]
    rw [hcosh_e]
  have hC : C = (1 / 2) * (∑ e : Fin m, r e * g e + ∑ i : Fin n, (h i) ^ 2) := rfl
  unfold canonicalLogDensity
  rw [hC, hlin, hcosh]
  linarith

/-- Negating all coordinates `z` and all canonical biases `b` leaves the canonical
log-density invariant. -/
theorem canonical_potential_sign_flip {n m : ℕ}
    (u v : Fin m → Fin n) (b : Fin m → ℝ) (z : Fin n → ℝ) :
    canonicalLogDensity u v (-b) (-z) = canonicalLogDensity u v b z := by
  unfold canonicalLogDensity
  have hq : ∑ i : Fin n, ((-z) i) ^ 2 = ∑ i : Fin n, (z i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.neg_apply]
  have hc : ∑ e : Fin m, Real.log (2 * Real.cosh (((-z) (u e) - (-z) (v e) + (-b) e) / 2)) =
      ∑ e : Fin m, Real.log (2 * Real.cosh ((z (u e) - z (v e) + b e) / 2)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hneg : ((-z) (u e) - (-z) (v e) + (-b) e) / 2 = -((z (u e) - z (v e) + b e) / 2) := by
      change (-z (u e) - -z (v e) + -b e) / 2 = _
      ring
    rw [hneg, Real.cosh_neg]
  rw [hq, hc]

/-! ## 3. Composite multiplicative + truncation TV and log-evidence error bounds -/

/-- Total unnormalized mass of a finite non-negative weight vector. -/
def totalMass {M : ℕ} (w : Fin M → ℝ) : ℝ := ∑ i : Fin M, w i

/-- Truncated fraction of target mass lying outside the retained subset `S`. -/
def truncMass {M : ℕ} (p : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  (∑ i ∈ Sᶜ, p i) / totalMass p

private lemma retained_sum_eq {M : ℕ} {p : Fin M → ℝ} {S : Finset (Fin M)}
    (hZp : 0 < totalMass p) :
    ∑ i ∈ S, p i = (1 - truncMass p S) * totalMass p := by
  unfold truncMass totalMass at *
  have hsplit : ∑ i ∈ S, p i + ∑ i ∈ Sᶜ, p i = ∑ i : Fin M, p i :=
    Finset.sum_add_sum_compl S p
  field_simp [hZp.ne']
  linarith

private lemma truncMass_nonneg {M : ℕ} {p : Fin M → ℝ} {S : Finset (Fin M)}
    (hp : ∀ i, 0 ≤ p i) (hZp : 0 < totalMass p) :
    0 ≤ truncMass p S :=
  div_nonneg (Finset.sum_nonneg fun i _ => hp i) hZp.le

private lemma truncMass_le_one {M : ℕ} {p : Fin M → ℝ} {S : Finset (Fin M)}
    (hp : ∀ i, 0 ≤ p i) (hZp : 0 < totalMass p) :
    truncMass p S ≤ 1 := by
  unfold truncMass totalMass at *
  rw [div_le_one hZp]
  calc ∑ i ∈ Sᶜ, p i
      ≤ ∑ i ∈ S, p i + ∑ i ∈ Sᶜ, p i := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hp i)
    _ = ∑ i : Fin M, p i := Finset.sum_add_sum_compl S p

private lemma totalMass_q_eq_sum_S {M : ℕ} {q : Fin M → ℝ} {S : Finset (Fin M)}
    (hq_out : ∀ i ∉ S, q i = 0) :
    totalMass q = ∑ i ∈ S, q i := by
  unfold totalMass
  rw [← Finset.sum_add_sum_compl S q]
  have h0 : ∑ i ∈ Sᶜ, q i = 0 :=
    Finset.sum_eq_zero fun i hi => hq_out i (Finset.mem_compl.mp hi)
  linarith

/-- Two-sided normalizer bounds under truncation mass `τ` and multiplicative error `δ`. -/
theorem Z_q_bounds {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    (1 - truncMass p S) * Real.exp (-δ) * totalMass p ≤ totalMass q ∧
      totalMass q ≤ Real.exp δ * totalMass p := by
  rw [totalMass_q_eq_sum_S hq_out]
  refine ⟨?_, ?_⟩
  · calc (1 - truncMass p S) * Real.exp (-δ) * totalMass p
        = Real.exp (-δ) * ((1 - truncMass p S) * totalMass p) := by ring
      _ = Real.exp (-δ) * ∑ i ∈ S, p i := by rw [← retained_sum_eq hZp]
      _ = ∑ i ∈ S, Real.exp (-δ) * p i := Finset.mul_sum ..
      _ ≤ ∑ i ∈ S, q i := Finset.sum_le_sum fun i hi => (hq_in i hi).1
  · calc ∑ i ∈ S, q i
        ≤ ∑ i ∈ S, Real.exp δ * p i := Finset.sum_le_sum fun i hi => (hq_in i hi).2
      _ = Real.exp δ * ∑ i ∈ S, p i := (Finset.mul_sum ..).symm
      _ ≤ Real.exp δ * totalMass p := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          unfold totalMass
          rw [← Finset.sum_add_sum_compl S p]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i)

/-- Strict positivity of the approximate normalizer when truncation mass is strictly below `1`. -/
theorem Z_q_pos {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hτ : truncMass p S < 1)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    0 < totalMass q := by
  have hlo := (Z_q_bounds p q S hp hZp hq_in hq_out).1
  have hpos : 0 < (1 - truncMass p S) * Real.exp (-δ) * totalMass p :=
    mul_pos (mul_pos (sub_pos.mpr hτ) (Real.exp_pos _)) hZp
  exact lt_of_lt_of_le hpos hlo

/-- Log-evidence error bound combining multiplicative accuracy `δ` and truncation mass `τ`. -/
theorem log_evidence_error_bound {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hτ : truncMass p S < 1)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    |Real.log (totalMass q) - Real.log (totalMass p)| ≤ δ + (-Real.log (1 - truncMass p S)) := by
  have hbounds := Z_q_bounds p q S hp hZp hq_in hq_out
  have hZq : 0 < totalMass q := Z_q_pos p q S hp hZp hτ hq_in hq_out
  have h1mτ_pos : 0 < 1 - truncMass p S := sub_pos.mpr hτ
  have h1mτ_le1 : 1 - truncMass p S ≤ 1 := sub_le_self 1 (truncMass_nonneg hp hZp)
  have hneg_log_nonneg : 0 ≤ -Real.log (1 - truncMass p S) :=
    neg_nonneg.mpr (Real.log_nonpos h1mτ_pos.le h1mτ_le1)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlog_lo :
        Real.log ((1 - truncMass p S) * Real.exp (-δ) * totalMass p) ≤ Real.log (totalMass q) :=
      Real.log_le_log (mul_pos (mul_pos h1mτ_pos (Real.exp_pos _)) hZp) hbounds.1
    rw [Real.log_mul (mul_pos h1mτ_pos (Real.exp_pos _)).ne' hZp.ne',
        Real.log_mul h1mτ_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog_lo
    linarith
  · have hlog_hi :
        Real.log (totalMass q) ≤ Real.log (Real.exp δ * totalMass p) :=
      Real.log_le_log hZq hbounds.2
    rw [Real.log_mul (Real.exp_pos _).ne' hZp.ne', Real.log_exp] at hlog_hi
    linarith

/-- Zero-truncation corollary: when `truncMass p S = 0`, log-evidence error is bounded by `δ`. -/
theorem log_evidence_error_bound_no_trunc {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hτ0 : truncMass p S = 0)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    |Real.log (totalMass q) - Real.log (totalMass p)| ≤ δ := by
  have h := log_evidence_error_bound p q S hp hZp (by linarith) hq_in hq_out
  simpa [hτ0] using h

private lemma half_sum_abs_eq_sum_pos {M : ℕ} (d : Fin M → ℝ) (hd : ∑ i : Fin M, d i = 0) :
    (1 / 2) * ∑ i : Fin M, |d i| = ∑ i : Fin M, max 0 (d i) := by
  have hpt : ∀ i : Fin M, |d i| = 2 * max 0 (d i) - d i := fun i => by
    rcases le_or_gt 0 (d i) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_neg h, max_eq_left h.le]; ring
  calc (1 / 2) * ∑ i : Fin M, |d i|
      = (1 / 2) * ∑ i : Fin M, (2 * max 0 (d i) - d i) := by
        simp_rw [hpt]
    _ = (1 / 2) * (2 * ∑ i : Fin M, max 0 (d i) - ∑ i : Fin M, d i) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i : Fin M, max 0 (d i) := by
        rw [hd]; ring

/-- Tight composite total-variation bound:
`TV(p / Z_p, q / Z_q) ≤ τ + (1 - τ) * (1 - exp (-2 * δ))`. -/
theorem composite_tv_error_bound_tight {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hδ : 0 ≤ δ)
    (hτ : truncMass p S < 1)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    (1 / 2) * ∑ i : Fin M, |p i / totalMass p - q i / totalMass q| ≤
      truncMass p S + (1 - truncMass p S) * (1 - Real.exp (-2 * δ)) := by
  have hbounds := Z_q_bounds p q S hp hZp hq_in hq_out
  have hZq : 0 < totalMass q := Z_q_pos p q S hp hZp hτ hq_in hq_out
  have hsum_zero : ∑ i : Fin M, (p i / totalMass p - q i / totalMass q) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
    change totalMass p / totalMass p - totalMass q / totalMass q = 0
    rw [div_self hZp.ne', div_self hZq.ne', sub_self]
  rw [half_sum_abs_eq_sum_pos _ hsum_zero, ← Finset.sum_add_sum_compl S]
  have hout : ∑ i ∈ Sᶜ, max 0 (p i / totalMass p - q i / totalMass q) = truncMass p S := by
    calc ∑ i ∈ Sᶜ, max 0 (p i / totalMass p - q i / totalMass q)
        = ∑ i ∈ Sᶜ, (p i / totalMass p) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hq_out i (Finset.mem_compl.mp hi), zero_div, sub_zero]
          exact max_eq_right (div_nonneg (hp i) hZp.le)
      _ = truncMass p S := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
          rfl
  have hfac_nonneg : 0 ≤ 1 - Real.exp (-2 * δ) := by
    have : Real.exp (-2 * δ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa [Real.exp_zero] using sub_nonneg.mpr this
  have hin : ∑ i ∈ S, max 0 (p i / totalMass p - q i / totalMass q) ≤
      (1 - truncMass p S) * (1 - Real.exp (-2 * δ)) := by
    calc ∑ i ∈ S, max 0 (p i / totalMass p - q i / totalMass q)
        ≤ ∑ i ∈ S, (1 - Real.exp (-2 * δ)) * (p i / totalMass p) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine max_le (mul_nonneg hfac_nonneg (div_nonneg (hp i) hZp.le)) ?_
          have hq_norm_lo : Real.exp (-2 * δ) * (p i / totalMass p) ≤ q i / totalMass q := by
            have h1 : Real.exp (-δ) * p i / (Real.exp δ * totalMass p) ≤ q i / totalMass q :=
              calc Real.exp (-δ) * p i / (Real.exp δ * totalMass p)
                  ≤ Real.exp (-δ) * p i / totalMass q :=
                    div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hp i)) hZq hbounds.2
                _ ≤ q i / totalMass q :=
                    div_le_div_of_nonneg_right (hq_in i hi).1 hZq.le
            have h2 : Real.exp (-2 * δ) * (p i / totalMass p) =
                Real.exp (-δ) * p i / (Real.exp δ * totalMass p) := by
              rw [show (-2 * δ : ℝ) = -δ - δ by ring, Real.exp_sub]
              field_simp [hZp.ne', (Real.exp_pos δ).ne']
            rwa [← h2] at h1
          linarith
      _ = (1 - Real.exp (-2 * δ)) * ((∑ i ∈ S, p i) / totalMass p) := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
      _ = (1 - truncMass p S) * (1 - Real.exp (-2 * δ)) := by
          rw [retained_sum_eq hZp]
          field_simp [hZp.ne']
  linarith

/-- Composite total-variation error bound:
`TV(p / Z_p, q / Z_q) ≤ τ + (exp (2 * δ) - 1)`. -/
theorem composite_tv_error_bound {M : ℕ} (p q : Fin M → ℝ) (S : Finset (Fin M)) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hZp : 0 < totalMass p)
    (hδ : 0 ≤ δ)
    (hτ : truncMass p S < 1)
    (hq_in : ∀ i ∈ S, Real.exp (-δ) * p i ≤ q i ∧ q i ≤ Real.exp δ * p i)
    (hq_out : ∀ i ∉ S, q i = 0) :
    (1 / 2) * ∑ i : Fin M, |p i / totalMass p - q i / totalMass q| ≤
      truncMass p S + (Real.exp (2 * δ) - 1) := by
  have htight := composite_tv_error_bound_tight p q S hp hZp hδ hτ hq_in hq_out
  have hfac_nonneg : 0 ≤ 1 - Real.exp (-2 * δ) := by
    have : Real.exp (-2 * δ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa [Real.exp_zero] using sub_nonneg.mpr this
  have h1mτ_le1 : 1 - truncMass p S ≤ 1 := sub_le_self 1 (truncMass_nonneg hp hZp)
  have hstep1 : (1 - truncMass p S) * (1 - Real.exp (-2 * δ)) ≤ 1 - Real.exp (-2 * δ) := by
    simpa using mul_le_mul_of_nonneg_right h1mτ_le1 hfac_nonneg
  have hstep2 : 1 - Real.exp (-2 * δ) ≤ Real.exp (2 * δ) - 1 := by
    have hmul : 0 ≤ Real.exp (2 * δ) * (Real.exp (2 * δ) + Real.exp (-2 * δ) - 2) := by
      have hid : Real.exp (2 * δ) * (Real.exp (2 * δ) + Real.exp (-2 * δ) - 2) =
          (Real.exp (2 * δ) - 1) ^ 2 := by
        have h1 : Real.exp (2 * δ) * Real.exp (-2 * δ) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      rw [hid]
      exact sq_nonneg _
    have hpos : 0 < Real.exp (2 * δ) := Real.exp_pos _
    have hsum : 0 ≤ Real.exp (2 * δ) + Real.exp (-2 * δ) - 2 :=
      nonneg_of_mul_nonneg_right hmul hpos
    linarith
  linarith

end Cascade.Transforms.IntraLogSumExpAndTreeV06
