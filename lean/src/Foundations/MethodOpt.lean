/-
  Cascade vNext — Phase 3 Method Optimization Proofs (Upgrade B):
  1. Affine-covariant involutive mode teleportation (`T_{j -> i} ∘ T_{i -> j} = id` and
     exact Jacobian-weighted detailed balance / π-invariance).
  2. Per-chart / mixture reversible MCMC kernels (`ε_c` per chart, exact π-invariance
     of convex mixtures and finite compositions).
  3. Semi-discrete OT Kantorovich dual (concavity, Laguerre power-cell supergradient,
     and global optimality at exact mass balance).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3MethodOpt

open scoped BigOperators Matrix
open Finset

/-! ## 1. Affine-Covariant Involutive Mode Teleportation -/

/-- Affine-covariant mode-teleportation map `T_{i -> j}(x) = c_j + L_j L_i⁻¹ (x - c_i)`. -/
def affineTeleport {d : ℕ} (c_i c_j : Fin d → ℝ) (L_i_inv L_j : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  c_j + L_j *ᵥ (L_i_inv *ᵥ (x - c_i))

/-- Exact involution property: `T_{j -> i}(T_{i -> j}(x)) = x` whenever `L_i, L_j` have
    two-sided matrix inverses `L_i_inv, L_j_inv`. -/
theorem affine_teleport_involution {d : ℕ}
    (c_i c_j : Fin d → ℝ)
    (L_i L_i_inv L_j L_j_inv : Matrix (Fin d) (Fin d) ℝ)
    (h_i : L_i * L_i_inv = 1)
    (h_j : L_j_inv * L_j = 1)
    (x : Fin d → ℝ) :
    affineTeleport c_j c_i L_j_inv L_i (affineTeleport c_i c_j L_i_inv L_j x) = x := by
  unfold affineTeleport
  have hsub : (c_j + L_j *ᵥ (L_i_inv *ᵥ (x - c_i))) - c_j = L_j *ᵥ (L_i_inv *ᵥ (x - c_i)) := by
    ext r; simp [Pi.add_apply, Pi.sub_apply]
  have h1 : L_j_inv *ᵥ (L_j *ᵥ (L_i_inv *ᵥ (x - c_i))) = L_i_inv *ᵥ (x - c_i) := by
    rw [Matrix.mulVec_mulVec, h_j, Matrix.one_mulVec]
  rw [hsub, h1, Matrix.mulVec_mulVec, h_i, Matrix.one_mulVec]
  ext r; simp [Pi.add_apply, Pi.sub_apply]

/-- Exact Jacobian-weighted detailed balance of the affine-covariant mode-teleportation
    Metropolis–Hastings kernel:
    `π(x) q(i | x) p(j | i) α_{i -> j}(x) = π(y) q(j | y) p(i | j) α_{j -> i}(y) · (|det L_j| / |det L_i|)`.
    Here `det_i = |det L_i| > 0`, `det_j = |det L_j| > 0`, `q_x = q(i | x) > 0`,
    `q_y = q(j | y) > 0`, `p_fwd = p(j | i) > 0`, `p_rev = p(i | j) > 0`. -/
theorem affine_teleport_detailed_balance
    (π_x π_y det_i det_j q_x q_y p_fwd p_rev : ℝ)
    (hπx : 0 < π_x) (hπy : 0 < π_y)
    (hdi : 0 < det_i) (hdj : 0 < det_j)
    (hqx : 0 < q_x) (hqy : 0 < q_y)
    (hpf : 0 < p_fwd) (hpr : 0 < p_rev) :
    let A := π_x * det_i * q_x * p_fwd
    let B := π_y * det_j * q_y * p_rev
    π_x * q_x * p_fwd * min 1 (B / A) =
      π_y * q_y * p_rev * min 1 (A / B) * (det_j / det_i) := by
  intro A B
  have hA : 0 < A := mul_pos (mul_pos (mul_pos hπx hdi) hqx) hpf
  have hB : 0 < B := mul_pos (mul_pos (mul_pos hπy hdj) hqy) hpr
  have h1 : π_x * q_x * p_fwd = A / det_i := by
    dsimp [A]; field_simp [ne_of_gt hdi]
  have h2 : π_y * q_y * p_rev = B / det_j := by
    dsimp [B]; field_simp [ne_of_gt hdj]
  rw [h1, h2]
  by_cases hAB : B ≤ A
  · have hBA : B / A ≤ 1 := (div_le_one hA).mpr hAB
    have hAB1 : 1 ≤ A / B := (one_le_div hB).mpr hAB
    rw [min_eq_right hBA, min_eq_left hAB1]
    field_simp [ne_of_gt hA, ne_of_gt hdi, ne_of_gt hdj]
  · have hBA : A ≤ B := le_of_not_ge hAB
    have h1BA : 1 ≤ B / A := (one_le_div hA).mpr hBA
    have hAB1 : A / B ≤ 1 := (div_le_one hB).mpr hBA
    rw [min_eq_left h1BA, min_eq_right hAB1]
    field_simp [ne_of_gt hB, ne_of_gt hdi, ne_of_gt hdj]

/-- When two Gaussian modes have matched whitened densities (`π_x * det_i = π_y * det_j`)
    and balanced proposal factors (`q_x * p_fwd = q_y * p_rev`), the affine-covariant
    teleportation move accepts with probability `1`. -/
theorem affine_teleport_matched_acceptance_one
    (π_x π_y det_i det_j q_x q_y p_fwd p_rev : ℝ)
    (hπx : 0 < π_x) (hdi : 0 < det_i) (hqx : 0 < q_x) (hpf : 0 < p_fwd)
    (hscale : π_x * det_i = π_y * det_j)
    (hprop : q_x * p_fwd = q_y * p_rev) :
    min 1 ((π_y * det_j * q_y * p_rev) / (π_x * det_i * q_x * p_fwd)) = 1 := by
  have hA : 0 < π_x * det_i * q_x * p_fwd := mul_pos (mul_pos (mul_pos hπx hdi) hqx) hpf
  have hnum : π_y * det_j * q_y * p_rev = π_x * det_i * q_x * p_fwd := by
    calc π_y * det_j * q_y * p_rev
        = (π_y * det_j) * (q_y * p_rev) := by ring
      _ = (π_x * det_i) * (q_x * p_fwd) := by rw [hscale, hprop]
      _ = π_x * det_i * q_x * p_fwd := by ring
  rw [hnum, div_self (ne_of_gt hA), min_self]

/-! ## 2. Per-Chart / Mixture Reversible MCMC Kernels -/

/-- A finite-state mixture of `π`-reversible kernels (such as per-chart HMC kernels with
    chart-local step sizes `ε_c` and metrics `M_c`) is itself `π`-reversible. -/
theorem per_chart_mixture_reversible {n K : ℕ}
    (π : Fin n → ℝ) (P : Fin K → Fin n → Fin n → ℝ) (w : Fin K → ℝ)
    (hrev : ∀ c x y, π x * P c x y = π y * P c y x)
    (x y : Fin n) :
    π x * (∑ c, w c * P c x y) = π y * (∑ c, w c * P c y x) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc π x * (w c * P c x y) = w c * (π x * P c x y) := by ring
    _ = w c * (π y * P c y x) := by rw [hrev c x y]
    _ = π y * (w c * P c y x) := by ring

/-- A convex mixture of `π`-reversible row-stochastic kernels leaves `π` invariant. -/
theorem per_chart_mixture_invariant {n K : ℕ}
    (π : Fin n → ℝ) (P : Fin K → Fin n → Fin n → ℝ) (w : Fin K → ℝ)
    (hrow : ∀ c x, ∑ y, P c x y = 1)
    (hrev : ∀ c x y, π x * P c x y = π y * P c y x)
    (hw : ∑ c, w c = 1)
    (y : Fin n) :
    ∑ x, π x * (∑ c, w c * P c x y) = π y := by
  have hmix_rev : ∀ x z, π x * (∑ c, w c * P c x z) = π z * (∑ c, w c * P c z x) :=
    per_chart_mixture_reversible π P w hrev
  have hmix_row : ∀ z, ∑ x, ∑ c, w c * P c z x = 1 := by
    intro z
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, hw]
  calc ∑ x, π x * (∑ c, w c * P c x y)
      = ∑ x, π y * (∑ c, w c * P c y x) :=
        Finset.sum_congr rfl fun x _ => hmix_rev x y
    _ = π y * ∑ x, ∑ c, w c * P c y x := (Finset.mul_sum _ _ _).symm
    _ = π y := by rw [hmix_row y, mul_one]

/-- Composing any finite sequence of `π`-invariant kernels (such as cycling per-chart
    `(M_c, ε_c)` moves in waste-free SMC) preserves `π`-invariance. -/
theorem kernel_comp_invariant {n : ℕ}
    (π : Fin n → ℝ) (K₁ K₂ : Fin n → Fin n → ℝ)
    (h₁ : ∀ y, ∑ x, π x * K₁ x y = π y)
    (h₂ : ∀ z, ∑ y, π y * K₂ y z = π z)
    (z : Fin n) :
    ∑ x, π x * (∑ y, K₁ x y * K₂ y z) = π z := by
  calc ∑ x, π x * (∑ y, K₁ x y * K₂ y z)
      = ∑ x, ∑ y, (π x * K₁ x y) * K₂ y z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y, (∑ x, π x * K₁ x y) * K₂ y z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y, π y * K₂ y z :=
        Finset.sum_congr rfl fun y _ => by rw [h₁ y]
    _ = π z := h₂ z

/-! ## 3. Semi-Discrete OT Kantorovich Dual & Laguerre Power Cells -/

/-- Concave semi-discrete OT Kantorovich dual objective:
    `g(ψ) = ∑_i p_i min_k (cost(i, k) - ψ_k) + ∑_k ν_k ψ_k`. -/
noncomputable def kantorovichDual {N K : ℕ} [NeZero K]
    (p : Fin N → ℝ) (cost : Fin N → Fin K → ℝ) (ν ψ : Fin K → ℝ) : ℝ :=
  (∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ k)) +
    ∑ k : Fin K, ν k * ψ k

/-- Empirical target mass assigned to Laguerre power cell `k`. -/
def laguerreCellMass {N K : ℕ} (p : Fin N → ℝ) (cell : Fin N → Fin K) (k : Fin K) : ℝ :=
  ∑ i : Fin N, if cell i = k then p i else 0

/-- Concavity of the semi-discrete OT Kantorovich dual objective `g(ψ)`. -/
theorem kantorovichDual_concave {N K : ℕ} [NeZero K]
    (p : Fin N → ℝ) (cost : Fin N → Fin K → ℝ) (ν ψ₁ ψ₂ : Fin K → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * kantorovichDual p cost ν ψ₁ + (1 - t) * kantorovichDual p cost ν ψ₂ ≤
      kantorovichDual p cost ν (fun k => t * ψ₁ k + (1 - t) * ψ₂ k) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hinf : ∀ i : Fin N,
      t * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₁ k) +
        (1 - t) * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₂ k) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun k => cost i k - (t * ψ₁ k + (1 - t) * ψ₂ k)) := by
    intro i
    rw [Finset.le_inf'_iff]
    intro k hk
    have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₁ k) ≤
        cost i k - ψ₁ k := Finset.inf'_le _ hk
    have hle2 : Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₂ k) ≤
        cost i k - ψ₂ k := Finset.inf'_le _ hk
    have hm1 := mul_le_mul_of_nonneg_left hle1 ht0
    have hm2 := mul_le_mul_of_nonneg_left hle2 h1t
    linarith
  have hsum : ∑ i : Fin N, p i * (
      t * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₁ k) +
      (1 - t) * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₂ k)) ≤
      ∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty
        (fun k => cost i k - (t * ψ₁ k + (1 - t) * ψ₂ k)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinf i) (hp i)
  unfold kantorovichDual
  have hlin1 : t * (∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₁ k)) +
      (1 - t) * (∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₂ k)) =
      ∑ i : Fin N, p i * (
        t * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₁ k) +
        (1 - t) * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ₂ k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlin2 : t * (∑ k : Fin K, ν k * ψ₁ k) + (1 - t) * (∑ k : Fin K, ν k * ψ₂ k) =
      ∑ k : Fin K, ν k * (t * ψ₁ k + (1 - t) * ψ₂ k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Exact supergradient inequality: if `cell : Fin N → Fin K` assigns every draw `i` to a
    Laguerre power-cell minimizer for `ψ`, then `ν - laguerreCellMass p cell` is a
    supergradient of `kantorovichDual p cost ν` at `ψ`. -/
theorem laguerre_cell_supergradient {N K : ℕ} [NeZero K]
    (p : Fin N → ℝ) (cost : Fin N → Fin K → ℝ) (ν ψ φ : Fin K → ℝ)
    (cell : Fin N → Fin K)
    (hp : ∀ i, 0 ≤ p i)
    (hcell : ∀ i k, cost i (cell i) - ψ (cell i) ≤ cost i k - ψ k) :
    kantorovichDual p cost ν φ ≤
      kantorovichDual p cost ν ψ + ∑ k : Fin K, (ν k - laguerreCellMass p cell k) * (φ k - ψ k) := by
  have hmin_psi : ∀ i,
      Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ k) =
        cost i (cell i) - ψ (cell i) := by
    intro i
    exact le_antisymm
      (Finset.inf'_le _ (Finset.mem_univ (cell i)))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ => hcell i k)
  have hmin_phi : ∀ i,
      Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - φ k) ≤
        cost i (cell i) - φ (cell i) :=
    fun i => Finset.inf'_le _ (Finset.mem_univ (cell i))
  have hdiff_i : ∀ i,
      p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - φ k) -
      p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ k) ≤
        - (p i * (φ (cell i) - ψ (cell i))) := by
    intro i
    rw [hmin_psi i]
    have := mul_le_mul_of_nonneg_left (hmin_phi i) (hp i)
    linarith
  have hsum_diff :
      (∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - φ k)) -
      (∑ i : Fin N, p i * Finset.univ.inf' Finset.univ_nonempty (fun k => cost i k - ψ k)) ≤
        - ∑ i : Fin N, p i * (φ (cell i) - ψ (cell i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => hdiff_i i
  have hcell_sum :
      ∑ k : Fin K, laguerreCellMass p cell k * (φ k - ψ k) =
        ∑ i : Fin N, p i * (φ (cell i) - ψ (cell i)) := by
    unfold laguerreCellMass
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∀ k : Fin K,
        (if cell i = k then p i else 0) * (φ k - ψ k) =
        if k = cell i then p i * (φ (cell i) - ψ (cell i)) else 0 := by
      intro k
      by_cases hk : k = cell i
      · subst hk; simp
      · have hk' : cell i ≠ k := fun h => hk h.symm
        simp [hk, hk']
    simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold kantorovichDual
  have hlin : ∑ k : Fin K, (ν k - laguerreCellMass p cell k) * (φ k - ψ k) =
      (∑ k : Fin K, ν k * φ k) - (∑ k : Fin K, ν k * ψ k) -
        ∑ k : Fin K, laguerreCellMass p cell k * (φ k - ψ k) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    have : ∑ k : Fin K, ν k * (φ k - ψ k) =
        (∑ k : Fin K, ν k * φ k) - ∑ k : Fin K, ν k * ψ k := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  linarith

/-- Global optimality of exact Laguerre mass balance: if `laguerreCellMass p cell k = ν k`
    for every cell `k`, then `ψ` globally maximizes the Kantorovich dual objective. -/
theorem laguerre_mass_balance_global_optimum {N K : ℕ} [NeZero K]
    (p : Fin N → ℝ) (cost : Fin N → Fin K → ℝ) (ν ψ : Fin K → ℝ)
    (cell : Fin N → Fin K)
    (hp : ∀ i, 0 ≤ p i)
    (hcell : ∀ i k, cost i (cell i) - ψ (cell i) ≤ cost i k - ψ k)
    (hbal : ∀ k, laguerreCellMass p cell k = ν k)
    (φ : Fin K → ℝ) :
    kantorovichDual p cost ν φ ≤ kantorovichDual p cost ν ψ := by
  have hsup := laguerre_cell_supergradient p cost ν ψ φ cell hp hcell
  have hzero : ∑ k : Fin K, (ν k - laguerreCellMass p cell k) * (φ k - ψ k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hbal k, sub_self, zero_mul]
  linarith

end CascadeVNext.Phase3MethodOpt
