module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Statement-only comparator challenge for `Cascade.Transforms.DiscoveryScreen`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

@[expose] public section

namespace Cascade.DiscoveryScreen

open Matrix

noncomputable def commutatorStack {d : ℕ} {ι E : Type*}
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι) : Matrix (Fin d) (E × Fin d) ℝ :=
  Matrix.of fun i p => (H (s p.1) * H (t p.1) - H (t p.1) * H (s p.1)) i p.2

theorem commutator_gram_rank_eq {d : ℕ} {ι E : Type*} [Fintype E]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι) :
    (∑ e, let C := H (s e) * H (t e) - H (t e) * H (s e)
          C * Cᵀ).rank = (commutatorStack H s t).rank := by
  sorry

theorem stacked_commutator_rank_le {d r m : ℕ} {ι E : Type*} [Fintype ι] [Fintype E]
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hsym : ∀ i, (H i)ᵀ = H i)
    (hcomm : ∀ e, (Qᵀ * H (s e) * Q) * (Qᵀ * H (t e) * Q) =
      (Qᵀ * H (t e) * Q) * (Qᵀ * H (s e) * Q)) :
    (commutatorStack H s t).rank ≤ (1 + Fintype.card ι + Fintype.card E) * r := by
  sorry

theorem adjacent_commutator_rank_le {d r m k : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (H : Fin (k + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hsym : ∀ i, (H i)ᵀ = H i)
    (hcomm : ∀ i : Fin k, (Qᵀ * H i.castSucc * Q) * (Qᵀ * H i.succ * Q) =
      (Qᵀ * H i.succ * Q) * (Qᵀ * H i.castSucc * Q)) :
    (commutatorStack H Fin.castSucc Fin.succ).rank ≤ (2 * k + 2) * r := by
  sorry

theorem commutator_rank_le {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hx : Xᵀ = X) (hy : Yᵀ = Y)
    (hcomm : (Qᵀ * X * Q) * (Qᵀ * Y * Q) = (Qᵀ * Y * Q) * (Qᵀ * X * Q)) :
    (X * Y - Y * X).rank ≤ 4 * r := by
  sorry

theorem stacked_rank_gap :
    ∃ H : Fin 3 → Matrix (Fin 8) (Fin 8) ℝ, (∀ i, (H i)ᵀ = H i) ∧
      (∀ i : Fin 2, (H i.castSucc * H i.succ - H i.succ * H i.castSucc).rank = 4) ∧
      (commutatorStack H Fin.castSucc Fin.succ).rank = 8 := by
  sorry

def screen {α : Type*} (bad : α → α → Bool) (prev : α) : List (Option α) → Bool
  | [] => false
  | none :: xs => screen bad prev xs
  | some y :: xs => bad prev y || screen bad y xs

theorem screen_eq_batch {α : Type*} (bad : α → α → Bool) (prev : α)
    (xs : List (Option α)) :
    screen bad prev xs =
      ((prev :: xs.reduceOption).zip xs.reduceOption).any (fun p => bad p.1 p.2) := by
  sorry

theorem screen_prefix {α : Type*} (bad : α → α → Bool) (prev : α)
    (xs ys : List (Option α)) (h : screen bad prev xs = true) :
    screen bad prev (xs ++ ys) = true := by
  sorry

theorem remaining_warmup_after_screen (stop start planned used : ℕ)
    (h : used ≤ planned) :
    stop - (planned - used) - (start + used) = stop - (start + planned) := by
  sorry

end Cascade.DiscoveryScreen
