import Cascade.Transforms.MultiDriverCgtt

/-!
The Stage 1 screen in `numenomics-vnext/src/cascade/discover.rs` tests adjacent
members of the normalized Hessian family. The rank bound concerns exact matrices.
The streaming identity also applies to a deterministic numerical predicate, without
assuming that its finite-difference and eigenvalue thresholds recover exact rank.
-/

namespace Cascade.DiscoveryScreen

open Matrix

/-- Two terms pass through the driver coordinates directly. The transverse
commutator factors through two more copies of the same driver space. -/
theorem commutator_rank_le {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hx : Xᵀ = X) (hy : Yᵀ = Y)
    (hcomm : (Qᵀ * X * Q) * (Qᵀ * Y * Q) = (Qᵀ * Y * Q) * (Qᵀ * X * Q)) :
    (X * Y - Y * X).rank ≤ 4 * r := by
  let C := X * Y - Y * X
  let F := Aᵀ * X * Q
  let G := Aᵀ * Y * Q
  have ht : Qᵀ * C * Q = Fᵀ * G - Gᵀ * F :=
    MultiDriverCgtt.hessian_commutator_transverse_block A Q X Y hframe hx hy hcomm
  let L := fromCols (fromCols A (Q * Qᵀ * C * A)) (fromCols (Q * Fᵀ) (-(Q * Gᵀ)))
  let R := fromRows (fromRows (Aᵀ * C) Aᵀ) (fromRows (G * Qᵀ) (F * Qᵀ))
  have hfac : L * R = C := by
    calc
      L * R = A * Aᵀ * C + Q * Qᵀ * C * (A * Aᵀ) + Q * (Fᵀ * G - Gᵀ * F) * Qᵀ := by
        simp only [L, R, fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
      _ = A * Aᵀ * C + Q * Qᵀ * C * (A * Aᵀ + Q * Qᵀ) := by
        rw [← ht]
        simp only [Matrix.mul_add, Matrix.mul_assoc, add_assoc]
      _ = C := by rw [hframe, Matrix.mul_one, ← Matrix.add_mul, hframe, Matrix.one_mul]
  change C.rank ≤ _
  rw [← hfac]
  refine (rank_mul_le_left L R).trans (L.rank_le_card_width.trans ?_)
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Keep the previous retained matrix when the next change is negligible. -/
def screen {α : Type*} (bad : α → α → Bool) (prev : α) : List (Option α) → Bool
  | [] => false
  | none :: xs => screen bad prev xs
  | some y :: xs => bad prev y || screen bad y xs

/-- Streaming agrees with dropping negligible changes and checking all adjacent
pairs in the resulting list, including the pair starting at the central Hessian. -/
theorem screen_eq_batch {α : Type*} (bad : α → α → Bool) (prev : α)
    (xs : List (Option α)) :
    screen bad prev xs =
      ((prev :: xs.reduceOption).zip xs.reduceOption).any (fun p => bad p.1 p.2) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [screen, ih, List.reduceOption]

/-- A failed prefix needs no further oracle calls to decide this screen. -/
theorem screen_prefix {α : Type*} (bad : α → α → Bool) (prev : α)
    (xs ys : List (Option α)) (h : screen bad prev xs = true) :
    screen bad prev (xs ++ ys) = true := by
  induction xs generalizing prev with
  | nil => simp [screen] at h
  | cons x xs ih =>
    cases x with
    | none => exact ih prev h
    | some y =>
      simp only [List.cons_append, screen, Bool.or_eq_true] at h ⊢
      exact h.imp_right (ih y)

/-- Reducing the warmup ceiling by the unused portion of the anchor sweep
leaves exactly the same tuning allowance as finishing it. The oracle counter
itself only increases by the actual work. All subtractions saturate at zero. -/
theorem remaining_warmup_after_screen (stop start planned used : ℕ)
    (h : used ≤ planned) :
    stop - (planned - used) - (start + used) = stop - (start + planned) := by
  omega

end Cascade.DiscoveryScreen
