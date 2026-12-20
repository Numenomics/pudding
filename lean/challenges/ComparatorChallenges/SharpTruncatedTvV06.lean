import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
Statement-only comparator challenge for `Cascade.Certificates.SharpTruncatedTvV06`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because Lean v4.37.0 computes a different
`ReducibilityHints.regular` height for `signVec` under `module` (`5` vs `23`),
causing `lake comparator`'s strict `ConstantInfo` equality check to reject it.
-/

namespace Cascade.Certificates.SharpTruncatedTvV06
open scoped BigOperators Matrix

noncomputable def sharpTvBound (c R : ℝ) : ℝ :=
  if c * R ≤ 1 then 1 - c else (Real.sqrt R - Real.sqrt c) ^ 2 / (R - 1)
section SharpTruncatedTv
variable {M : ℕ} {γ γ_tilde : Fin M → ℝ} {S : Finset (Fin M)} {l h : ℝ}

theorem Z_tilde_bounds
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    c * Real.exp l * Z ≤ Z_tilde ∧ Z_tilde ≤ c * Real.exp h * Z ∧ 0 < Z_tilde := by
  sorry

theorem log_evidence_ratio_bounds
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    Real.log c + l ≤ Real.log (Z_tilde / Z) ∧ Real.log (Z_tilde / Z) ≤ Real.log c + h := by
  sorry

theorem sharp_truncated_tv_bound
    (hγ : ∀ i, 0 ≤ γ i)
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hlh : l ≤ h)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    (1 / 2 : ℝ) * ∑ i, |γ_tilde i / Z_tilde - γ i / Z| ≤ sharpTvBound c (Real.exp (h - l)) := by
  sorry

theorem sharp_truncated_tv_no_trunc {δ : ℝ} (hδ : 0 ≤ δ) :
    sharpTvBound 1 (Real.exp (2 * δ)) = Real.tanh (δ / 2) := by
  sorry

theorem sharp_truncated_tv_attained_three_point {c l h : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hlh : l ≤ h) :
    let S : Finset (Fin 3) := {0, 1}
    ∃ (γ γ_tilde : Fin 3 → ℝ),
      (∀ i, 0 ≤ γ i) ∧
      (∑ i, γ i = 1) ∧
      ((∑ i ∈ S, γ i) / (∑ i, γ i) = c) ∧
      (∀ i, i ∉ S → γ_tilde i = 0) ∧
      (∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) ∧
      (0 < ∑ i, γ_tilde i) ∧
      (1 / 2 : ℝ) * ∑ i, |γ_tilde i / (∑ j, γ_tilde j) - γ i / (∑ j, γ j)| =
        sharpTvBound c (Real.exp (h - l)) := by
  sorry
end SharpTruncatedTv

noncomputable def projDelProb {m : ℕ} (ℓ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (1 + (∑ j, ℓ j) - ((m + 1 : ℝ)) * ℓ i) / (m + 1)

theorem projDelProb_sum_one {m : ℕ} (ℓ : Fin (m + 1) → ℝ) :
    ∑ i, projDelProb ℓ i = 1 := by
  sorry

theorem projDelProb_nonneg {m : ℕ} (hm : 1 ≤ m) {ℓ : Fin (m + 1) → ℝ}
    (hosc : ∀ i j, ℓ i - ℓ j ≤ 1 / (m : ℝ)) (i : Fin (m + 1)) :
    0 ≤ projDelProb ℓ i := by
  sorry
section OneSpareFinite
variable {α : Type*} [Fintype α] {m : ℕ}

noncomputable def prodMass (p : α → ℝ) (x : Fin m → α) : ℝ := ∏ k, p (x k)

noncomputable def oneSpareDeletedLaw (P Q : α → ℝ) (x : Fin m → α) : ℝ :=
  ∑ i : Fin (m + 1), ∑ d : α,
    let y : Fin (m + 1) → α := i.insertNth d x
    prodMass Q y * projDelProb (fun j => Real.log (P (y j) / Q (y j))) i

theorem one_spare_marginal_density_eq
    (P Q : α → ℝ)
    (hQ_sum : ∑ a, Q a = 1)
    (x : Fin m → α) :
    let ℓ : α → ℝ := fun a => Real.log (P a / Q a)
    let D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
    oneSpareDeletedLaw P Q x = prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) := by
  sorry

theorem one_spare_tv_bound_finite
    (hm : 1 ≤ m)
    (P Q : α → ℝ)
    (hP_pos : ∀ a, 0 < P a)
    (hQ_pos : ∀ a, 0 < Q a)
    (hP_sum : ∑ a, P a = 1)
    (hQ_sum : ∑ a, Q a = 1)
    (hosc : ∀ a b, Real.log (P a / Q a) - Real.log (P b / Q b) ≤ 1 / (m : ℝ)) :
    let D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
    (∀ x : Fin m → α, 0 ≤ oneSpareDeletedLaw P Q x) ∧
    (∑ x : Fin m → α, oneSpareDeletedLaw P Q x = 1) ∧
    (1 / 2 : ℝ) * ∑ x : Fin m → α, |oneSpareDeletedLaw P Q x - prodMass P x| ≤ (m : ℝ) * D := by
  sorry
end OneSpareFinite

def signVec {c : ℕ} (v : Fin c → Bool) (j : Fin c) : ℝ :=
  if v j then 1 else -1

def toggle {c : ℕ} (j₀ : Fin c) (v : Fin c → Bool) : Fin c → Bool :=
  Function.update v j₀ (!v j₀)

theorem rademacher_single_probe_miss_le_half {r c : ℕ}
    (E : Matrix (Fin r) (Fin c) ℝ) (t : ℝ)
    (hE : ∃ i₀ j₀, t < |E i₀ j₀|) :
    letI : DecidablePred (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t) :=
      Classical.decPred _
    ((Finset.univ.filter (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t)).card : ℝ) /
      (Fintype.card (Fin c → Bool) : ℝ) ≤ 1 / 2 := by
  sorry

theorem rademacher_j_probes_miss_le_pow_half {r c j₀ : ℕ}
    (E : Matrix (Fin r) (Fin c) ℝ) (t : ℝ)
    (hE : ∃ i₀ j₀, t < |E i₀ j₀|) :
    letI : DecidablePred (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t) := Classical.decPred _
    ((Finset.univ.filter (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t)).card : ℝ) /
      (Fintype.card (Fin j₀ → Fin c → Bool) : ℝ) ≤ (1 / 2 : ℝ) ^ j₀ := by
  sorry

theorem rademacher_tightness_witness :
    let E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    letI : DecidablePred (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0) :=
      Classical.decPred _
    (∃ i₀ j₀, (0 : ℝ) < |E i₀ j₀|) ∧
    ((Finset.univ.filter (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0)).card : ℝ) /
      (Fintype.card (Fin 2 → Bool) : ℝ) = 1 / 2 := by
  sorry
end Cascade.Certificates.SharpTruncatedTvV06
