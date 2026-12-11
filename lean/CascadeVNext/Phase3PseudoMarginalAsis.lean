import CascadeVNext.Phase3PseudoMarginalAsisSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Pseudo-Marginal ASIS Proofs

Machine-checked proofs of the five frozen `Prop` targets in
`CascadeVNext.Phase3PseudoMarginalAsisSpec`: Andrieu–Roberts extended-space
detailed balance and invariance of pseudo-marginal MH for any nonnegative
unbiased estimator, its exact marginal `pi`-invariance, ASIS composition
invariance (`K_cond ∘ K_marg`), and positivity/monotonicity of the
Pitt–dos Santos–Giordani cap `2 * ln (1 + eps)`.
-/

noncomputable section

open Real
open scoped BigOperators

namespace CascadeVNext
namespace Phase3PseudoMarginalAsis

/-- `a * min 1 (b / a) = min a b` for `a, b ≥ 0` (the MH min-identity,
including the zero-density extended states `Z_hat = 0`). -/
private theorem mul_min_one_div_eq_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha'.le, mul_one, mul_div_cancel₀ _ ha'.ne']

theorem pm_extended_detailed_balance :
    CascadeVNext.Phase3PseudoMarginalAsisSpec.pm_extended_detailed_balance := by
  intro Φ U _ _ _ _ piMarg Z Zhat psi q hpi hZ hZhat hpsi hq _hUnb s s'
  dsimp only
  have hE : ∀ t : Φ × U, 0 ≤ piMarg t.1 * (Zhat t.1 t.2 / Z t.1) * psi t.1 t.2 := by
    intro t
    exact mul_nonneg
      (mul_nonneg (hpi t.1).le (div_nonneg (hZhat t.1 t.2) (hZ t.1).le)) (hpsi t.1 t.2).le
  have hP : ∀ t w : Φ × U, 0 < q t.1 w.1 * psi w.1 w.2 :=
    fun t w => mul_pos (hq t.1 w.1) (hpsi w.1 w.2)
  have h1 := mul_min_one_div_eq_min
    (a := (piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) * (q s.1 s'.1 * psi s'.1 s'.2))
    (b := (piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) * (q s'.1 s.1 * psi s.1 s.2))
    (mul_nonneg (hE s) (hP s s').le)
    (mul_nonneg (hE s') (hP s' s).le)
  have h2 := mul_min_one_div_eq_min
    (a := (piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) * (q s'.1 s.1 * psi s.1 s.2))
    (b := (piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) * (q s.1 s'.1 * psi s'.1 s'.2))
    (mul_nonneg (hE s') (hP s' s).le)
    (mul_nonneg (hE s) (hP s s').le)
  calc
    (piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
        ((q s.1 s'.1 * psi s'.1 s'.2) *
          min 1 (((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2)) /
            ((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2))))
        = ((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2)) *
          min 1 (((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2)) /
            ((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2))) := by ring
    _ = min ((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2))
          ((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2)) := h1
    _ = min ((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2))
          ((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2)) := min_comm _ _
    _ = ((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2)) *
          min 1 (((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2)) /
            ((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2))) := h2.symm
    _ = (piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
        ((q s'.1 s.1 * psi s.1 s.2) *
          min 1 (((piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2) *
            (q s.1 s'.1 * psi s'.1 s'.2)) /
            ((piMarg s'.1 * (Zhat s'.1 s'.2 / Z s'.1) * psi s'.1 s'.2) *
            (q s'.1 s.1 * psi s.1 s.2)))) := by ring

theorem pm_extended_kernel_invariance :
    CascadeVNext.Phase3PseudoMarginalAsisSpec.pm_extended_kernel_invariance := by
  intro Φ U _ _ _ _ piMarg Z Zhat psi q hpi hZ hZhat hpsi hq _hUnb _hqRow _hpsiRow s'
  dsimp only
  -- Abbreviations for the extended density, proposal and acceptance.
  set E : Φ × U → ℝ := fun s => piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2 with hEdef
  set P : Φ × U → Φ × U → ℝ := fun s t => q s.1 t.1 * psi t.1 t.2 with hPdef
  set α : Φ × U → Φ × U → ℝ := fun s t => min 1 ((E t * P t s) / (E s * P s t)) with hαdef
  set K : Φ × U → Φ × U → ℝ := fun s t =>
    if t = s then P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w)
    else P s t * α s t with hKdef
  have hE : ∀ t : Φ × U, 0 ≤ E t := by
    intro t
    rw [hEdef]
    exact mul_nonneg
      (mul_nonneg (hpi t.1).le (div_nonneg (hZhat t.1 t.2) (hZ t.1).le)) (hpsi t.1 t.2).le
  have hP : ∀ t w : Φ × U, 0 < P t w := by
    intro t w
    rw [hPdef]
    exact mul_pos (hq t.1 w.1) (hpsi w.1 w.2)
  -- Detailed balance for accept moves.
  have hDB : ∀ s t : Φ × U, s ≠ t → E s * K s t = E t * K t s := by
    intro s t hst
    have h1 := mul_min_one_div_eq_min (a := E s * P s t) (b := E t * P t s)
      (mul_nonneg (hE s) (hP s t).le) (mul_nonneg (hE t) (hP t s).le)
    have h2 := mul_min_one_div_eq_min (a := E t * P t s) (b := E s * P s t)
      (mul_nonneg (hE t) (hP t s).le) (mul_nonneg (hE s) (hP s t).le)
    have hK1 : K s t = P s t * α s t := by rw [hKdef]; simp [Ne.symm hst]
    have hK2 : K t s = P t s * α t s := by rw [hKdef]; simp [hst]
    rw [hK1, hK2, hαdef]
    calc
      E s * (P s t * min 1 ((E t * P t s) / (E s * P s t)))
          = (E s * P s t) * min 1 ((E t * P t s) / (E s * P s t)) := by ring
      _ = min (E s * P s t) (E t * P t s) := h1
      _ = min (E t * P t s) (E s * P s t) := min_comm _ _
      _ = (E t * P t s) * min 1 ((E s * P s t) / (E t * P t s)) := h2.symm
      _ = E t * (P t s * min 1 ((E s * P s t) / (E t * P t s))) := by ring
  -- Row sums are 1.
  have hRow : ∀ s : Φ × U, ∑ t : Φ × U, K s t = 1 := by
    intro s
    have hsplit : (∑ t : Φ × U, K s t)
        = K s s + ∑ t ∈ Finset.univ.erase s, K s t :=
      (Finset.add_sum_erase Finset.univ (fun t => K s t) (Finset.mem_univ s)).symm
    have h_erase : (∑ t ∈ Finset.univ.erase s, K s t)
        = ∑ t ∈ Finset.univ.erase s, P s t * α s t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ≠ s := by
        have := Finset.mem_erase.mp ht
        exact this.1
      rw [hKdef]
      simp [hts]
    have hsplit2 : (∑ t : Φ × U, P s t * α s t)
        = P s s * α s s + ∑ t ∈ Finset.univ.erase s, P s t * α s t :=
      (Finset.add_sum_erase Finset.univ (fun t => P s t * α s t) (Finset.mem_univ s)).symm
    have hKss : K s s = P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w) := by
      rw [hKdef]
      simp
    rw [hsplit, h_erase, hKss]
    linarith [hsplit2]
  -- Invariance: reindex by detailed balance, then use the row sum.
  have hterm : ∀ s : Φ × U, E s * K s s' = E s' * K s' s := by
    intro s
    by_cases hss : s = s'
    · subst hss; rfl
    · exact hDB s s' hss
  calc
    (∑ s : Φ × U, E s * K s s') = ∑ s : Φ × U, E s' * K s' s :=
      Finset.sum_congr rfl fun s _ => hterm s
    _ = E s' * ∑ s : Φ × U, K s' s := by rw [Finset.mul_sum]
    _ = E s' := by rw [hRow s', mul_one]

theorem pm_marginal_pi_invariance :
    CascadeVNext.Phase3PseudoMarginalAsisSpec.pm_marginal_pi_invariance := by
  intro Φ U _ _ _ _ piMarg Z Zhat psi q hpi hZ hZhat hpsi hq hUnb hqRow hpsiRow
  refine ⟨?_, ?_⟩
  · intro φ
    have hZne : Z φ ≠ 0 := (hZ φ).ne'
    calc
      (∑ u : U, piMarg φ * (Zhat φ u / Z φ) * psi φ u)
          = (piMarg φ / Z φ) * ∑ u : U, psi φ u * Zhat φ u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            field_simp
      _ = (piMarg φ / Z φ) * Z φ := by rw [hUnb φ]
      _ = piMarg φ := by field_simp
  · intro φ'
    dsimp only
    set E : Φ × U → ℝ := fun s => piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2 with hEdef
    set P : Φ × U → Φ × U → ℝ := fun s t => q s.1 t.1 * psi t.1 t.2 with hPdef
    set α : Φ × U → Φ × U → ℝ := fun s t => min 1 ((E t * P t s) / (E s * P s t)) with hαdef
    set K : Φ × U → Φ × U → ℝ := fun s t =>
      if t = s then P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w)
      else P s t * α s t with hKdef
    have hE : ∀ t : Φ × U, 0 ≤ E t := by
      intro t
      rw [hEdef]
      exact mul_nonneg
        (mul_nonneg (hpi t.1).le (div_nonneg (hZhat t.1 t.2) (hZ t.1).le)) (hpsi t.1 t.2).le
    have hP : ∀ t w : Φ × U, 0 < P t w := by
      intro t w
      rw [hPdef]
      exact mul_pos (hq t.1 w.1) (hpsi w.1 w.2)
    have hDB : ∀ s t : Φ × U, s ≠ t → E s * K s t = E t * K t s := by
      intro s t hst
      have h1 := mul_min_one_div_eq_min (a := E s * P s t) (b := E t * P t s)
        (mul_nonneg (hE s) (hP s t).le) (mul_nonneg (hE t) (hP t s).le)
      have h2 := mul_min_one_div_eq_min (a := E t * P t s) (b := E s * P s t)
        (mul_nonneg (hE t) (hP t s).le) (mul_nonneg (hE s) (hP s t).le)
      have hK1 : K s t = P s t * α s t := by rw [hKdef]; simp [Ne.symm hst]
      have hK2 : K t s = P t s * α t s := by rw [hKdef]; simp [hst]
      rw [hK1, hK2, hαdef]
      calc
        E s * (P s t * min 1 ((E t * P t s) / (E s * P s t)))
            = (E s * P s t) * min 1 ((E t * P t s) / (E s * P s t)) := by ring
        _ = min (E s * P s t) (E t * P t s) := h1
        _ = min (E t * P t s) (E s * P s t) := min_comm _ _
        _ = (E t * P t s) * min 1 ((E s * P s t) / (E t * P t s)) := h2.symm
        _ = E t * (P t s * min 1 ((E s * P s t) / (E t * P t s))) := by ring
    have hRow : ∀ s : Φ × U, ∑ t : Φ × U, K s t = 1 := by
      intro s
      have hsplit : (∑ t : Φ × U, K s t)
          = K s s + ∑ t ∈ Finset.univ.erase s, K s t :=
        (Finset.add_sum_erase Finset.univ (fun t => K s t) (Finset.mem_univ s)).symm
      have h_erase : (∑ t ∈ Finset.univ.erase s, K s t)
          = ∑ t ∈ Finset.univ.erase s, P s t * α s t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hts : t ≠ s := (Finset.mem_erase.mp ht).1
        rw [hKdef]
        simp [hts]
      have hsplit2 : (∑ t : Φ × U, P s t * α s t)
          = P s s * α s s + ∑ t ∈ Finset.univ.erase s, P s t * α s t :=
        (Finset.add_sum_erase Finset.univ (fun t => P s t * α s t) (Finset.mem_univ s)).symm
      have hKss : K s s = P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w) := by
        rw [hKdef]
        simp
      rw [hsplit, h_erase, hKss]
      linarith [hsplit2]
    have hInv : ∀ s' : Φ × U, (∑ s : Φ × U, E s * K s s') = E s' := by
      intro s'
      have hterm : ∀ s : Φ × U, E s * K s s' = E s' * K s' s := by
        intro s
        by_cases hss : s = s'
        · subst hss; rfl
        · exact hDB s s' hss
      calc
        (∑ s : Φ × U, E s * K s s') = ∑ s : Φ × U, E s' * K s' s :=
          Finset.sum_congr rfl fun s _ => hterm s
        _ = E s' * ∑ s : Φ × U, K s' s := by rw [Finset.mul_sum]
        _ = E s' := by rw [hRow s', mul_one]
    -- Marginalize the invariant extended law over u' at phi'.
    have hMarg : ∀ φ : Φ, ∑ u : U, E (φ, u) = piMarg φ := by
      intro φ
      have hZne : Z φ ≠ 0 := (hZ φ).ne'
      calc
        (∑ u : U, E (φ, u))
            = ∑ u : U, piMarg φ * (Zhat φ u / Z φ) * psi φ u := rfl
        _ = (piMarg φ / Z φ) * ∑ u : U, psi φ u * Zhat φ u := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              field_simp
        _ = (piMarg φ / Z φ) * Z φ := by rw [hUnb φ]
        _ = piMarg φ := by field_simp
    calc
      (∑ s : Φ × U, ∑ u' : U, E s * K s (φ', u'))
          = ∑ u' : U, ∑ s : Φ × U, E s * K s (φ', u') := Finset.sum_comm
      _ = ∑ u' : U, E (φ', u') :=
            Finset.sum_congr rfl fun u' _ => hInv (φ', u')
      _ = piMarg φ' := hMarg φ'

theorem asis_composition_invariance :
    CascadeVNext.Phase3PseudoMarginalAsisSpec.asis_composition_invariance := by
  intro S _ pi_dens Kcond Kmarg hCond hMarg s'
  calc
    (∑ s : S, pi_dens s * ∑ t : S, Kmarg s t * Kcond t s')
        = ∑ s : S, ∑ t : S, (pi_dens s * Kmarg s t) * Kcond t s' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : S, ∑ s : S, (pi_dens s * Kmarg s t) * Kcond t s' := Finset.sum_comm
    _ = ∑ t : S, pi_dens t * Kcond t s' := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_mul, hMarg t]
    _ = pi_dens s' := hCond s'

theorem pm_log_z_var_cap_pos_and_mono :
    CascadeVNext.Phase3PseudoMarginalAsisSpec.pm_log_z_var_cap_pos_and_mono := by
  refine ⟨?_, ?_⟩
  · intro eps heps
    have h1 : (1 : ℝ) < 1 + eps := by linarith
    exact mul_pos (by norm_num) (Real.log_pos h1)
  · intro eps₁ eps₂ h₁ hlt
    have hpos : (0 : ℝ) < 1 + eps₁ := by linarith
    have hlt' : (1 : ℝ) + eps₁ < 1 + eps₂ := by linarith
    have h := Real.log_lt_log hpos hlt'
    linarith

end Phase3PseudoMarginalAsis
end CascadeVNext
