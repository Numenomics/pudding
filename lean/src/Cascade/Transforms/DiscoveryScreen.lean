import Cascade.Transforms.MultiDriverCgtt
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
The Stage 1 screen in `numenomics-cascade/src/cascade/discover.rs` tests adjacent
members of the normalized Hessian family. For `k` consecutive pairs, form each
commutator `C` and accumulate `C * Cᵀ`. If this sum has rank above `(2*k + 2)*r`,
the Hessians cannot share a frame with `r` drivers and commuting transverse
blocks on those pairs. The eight-dimensional example below separates this
joint test from the individual `4*r` tests.

The rank bounds concern exact matrices. The streaming identity for the
pairwise screen also applies to a deterministic numerical predicate, without
assuming that its finite-difference and eigenvalue thresholds recover exact rank.
-/

namespace Cascade.DiscoveryScreen

open Matrix

/-- The horizontal stack has a block of columns for each tested pair of Hessians. -/
noncomputable def commutatorStack {d : ℕ} {ι E : Type*}
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι) : Matrix (Fin d) (E × Fin d) ℝ :=
  Matrix.of fun i p => (H (s p.1) * H (t p.1) - H (t p.1) * H (s p.1)) i p.2

/-- Each tested pair can add its contribution to a single `d × d` matrix.
In exact arithmetic this preserves the rank of the whole stack. -/
theorem commutator_gram_rank_eq {d : ℕ} {ι E : Type*} [Fintype E]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι) :
    (∑ e, let C := H (s e) * H (t e) - H (t e) * H (s e)
          C * Cᵀ).rank = (commutatorStack H s t).rank := by
  rw [← rank_self_mul_transpose (commutatorStack H s t)]
  congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    commutatorStack, Matrix.of_apply, Fintype.sum_prod_type]

/-- In a common frame the columns of every commutator lie in the same span.
It needs one block for the drivers, one per Hessian and one per tested pair,
each with at most `r` columns. Only the tested transverse pairs must commute. -/
theorem stacked_commutator_rank_le {d r m : ℕ} {ι E : Type*} [Fintype ι] [Fintype E]
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (s t : E → ι)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hsym : ∀ i, (H i)ᵀ = H i)
    (hcomm : ∀ e, (Qᵀ * H (s e) * Q) * (Qᵀ * H (t e) * Q) =
      (Qᵀ * H (t e) * Q) * (Qᵀ * H (s e) * Q)) :
    (commutatorStack H s t).rank ≤ (1 + Fintype.card ι + Fintype.card E) * r := by
  let C := fun e => H (s e) * H (t e) - H (t e) * H (s e)
  let F := fun i => Aᵀ * H i * Q
  let W : Unit ⊕ ι ⊕ E → Matrix (Fin d) (Fin r) ℝ
    | .inl _ => A
    | .inr (.inl i) => Q * (F i)ᵀ
    | .inr (.inr e) => Q * Qᵀ * C e * A
  let b := fun p : (Unit ⊕ ι ⊕ E) × Fin r => (W p.1).col p.2
  let S := Submodule.span ℝ (Set.range b)
  have hmem (k : Unit ⊕ ι ⊕ E) (R : Matrix (Fin r) (Fin d) ℝ) (j : Fin d) :
      (W k * R).col j ∈ S := by
    have h : LinearMap.range (W k).mulVecLin ≤ S := by
      rw [range_mulVecLin]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨(k, i), rfl⟩)
    exact h ⟨R.col j, rfl⟩
  rw [← finrank_span_range_col]
  refine (Submodule.finrank_mono (t := S) ?_).trans ((finrank_range_le_card (R := ℝ) b).trans ?_)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨e, j⟩, rfl⟩
    change (C e).col j ∈ S
    have ht : Qᵀ * C e * Q = (F (s e))ᵀ * F (t e) - (F (t e))ᵀ * F (s e) :=
      MultiDriverCgtt.hessian_commutator_transverse_block A Q _ _ hframe
        (hsym (s e)) (hsym (t e)) (hcomm e)
    have hfac : C e = A * (Aᵀ * C e) + Q * Qᵀ * C e * A * Aᵀ +
        (Q * (F (s e))ᵀ * (F (t e) * Qᵀ) - Q * (F (t e))ᵀ * (F (s e) * Qᵀ)) := by
      calc
        C e = A * Aᵀ * C e + Q * Qᵀ * C e * (A * Aᵀ + Q * Qᵀ) := by
          rw [hframe, Matrix.mul_one, ← Matrix.add_mul, hframe, Matrix.one_mul]
        _ = A * (Aᵀ * C e) + Q * Qᵀ * C e * A * Aᵀ + Q * (Qᵀ * C e * Q) * Qᵀ := by
          simp only [Matrix.mul_add, Matrix.mul_assoc, add_assoc]
        _ = _ := by rw [ht]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hfac, col_add, Pi.add_apply, col_add, Pi.add_apply, col_sub, Pi.sub_apply]
    exact S.add_mem (S.add_mem (hmem (.inl ()) (Aᵀ * C e) j) (hmem (.inr (.inr e)) Aᵀ j))
      (S.sub_mem (hmem (.inr (.inl (s e))) (F (t e) * Qᵀ) j)
        (hmem (.inr (.inl (t e))) (F (s e) * Qᵀ) j))
  · simp [Fintype.card_sum, Fintype.card_prod, add_assoc]

/-- Along a path of `k` adjacent pairs, a rank above `(2*k + 2)*r` rules out a
shared frame even if every pair separately meets the `4*r` bound. -/
theorem adjacent_commutator_rank_le {d r m k : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (H : Fin (k + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hsym : ∀ i, (H i)ᵀ = H i)
    (hcomm : ∀ i : Fin k, (Qᵀ * H i.castSucc * Q) * (Qᵀ * H i.succ * Q) =
      (Qᵀ * H i.succ * Q) * (Qᵀ * H i.castSucc * Q)) :
    (commutatorStack H Fin.castSucc Fin.succ).rank ≤ (2 * k + 2) * r := by
  simpa only [Fintype.card_fin, show 1 + (k + 1) + k = 2 * k + 2 by omega] using
    stacked_commutator_rank_le A Q H Fin.castSucc Fin.succ hframe hsym hcomm

/-- A single pair occupies the driver block, two Hessian blocks and one pair block. -/
theorem commutator_rank_le {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hframe : A * Aᵀ + Q * Qᵀ = 1) (hx : Xᵀ = X) (hy : Yᵀ = Y)
    (hcomm : (Qᵀ * X * Q) * (Qᵀ * Y * Q) = (Qᵀ * Y * Q) * (Qᵀ * X * Q)) :
    (X * Y - Y * X).rank ≤ 4 * r := by
  let H : Bool → Matrix (Fin d) (Fin d) ℝ := fun b => cond b Y X
  have hsym : ∀ i, (H i)ᵀ = H i := by rintro (_ | _) <;> assumption
  let M := commutatorStack H (fun _ : Unit => false) (fun _ => true)
  have h : M.rank ≤ 4 * r := by
    simpa only [Fintype.card_bool, Fintype.card_unit] using
      stacked_commutator_rank_le A Q H (fun _ : Unit => false) (fun _ => true)
        hframe hsym (fun _ => hcomm)
  exact (rank_submatrix_le M id (fun j => ((), j))).trans h

/-- Each adjacent pair passes the rank test for one driver, yet the joint rank
is eight, above the bound of six for a common one-driver frame. -/
theorem stacked_rank_gap :
    ∃ H : Fin 3 → Matrix (Fin 8) (Fin 8) ℝ, (∀ i, (H i)ᵀ = H i) ∧
      (∀ i : Fin 2, (H i.castSucc * H i.succ - H i.succ * H i.castSucc).rank = 4) ∧
      (commutatorStack H Fin.castSucc Fin.succ).rank = 8 := by
  -- In four dimensions U swaps the two halves and V projects onto the first.
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U := fromBlocks 0 I I 0
  let V := fromBlocks I 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)
  let O : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 0
  let X := fromBlocks U O O O
  let Y := fromBlocks V O O V
  let Z := fromBlocks O O O U
  let e : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  let φ := reindexAlgEquiv ℝ ℝ e
  have ht : ∀ A, (φ A)ᵀ = φ Aᵀ := fun _ => rfl
  have hr : ∀ A, (φ A).rank = A.rank := rank_reindex e e
  let H : Fin 3 → Matrix (Fin 8) (Fin 8) ℝ := Fin.cases (φ X) (Fin.cases (φ Y) (fun _ => φ Z))
  let C := fun A D : Matrix (Fin 8) (Fin 8) ℝ => A * D - D * A
  -- The two Gram matrices project onto complementary four-dimensional blocks.
  have hxy : C (φ X) (φ Y) * (C (φ X) (φ Y))ᵀ = φ (fromBlocks 1 0 0 0) := by
    simp only [C, ← map_mul, ← map_sub, ht]
    simp [X, Y, U, V, I, O, fromBlocks_multiply, fromBlocks_transpose, sub_eq_add_neg,
      fromBlocks_add, fromBlocks_neg, fromBlocks_one]
  have hyz : C (φ Y) (φ Z) * (C (φ Y) (φ Z))ᵀ = φ (fromBlocks 0 0 0 1) := by
    simp only [C, ← map_mul, ← map_sub, ht]
    simp [Y, Z, U, V, I, O, fromBlocks_multiply, fromBlocks_transpose, sub_eq_add_neg,
      fromBlocks_add, fromBlocks_neg, fromBlocks_one]
  have hproj (P Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (h : Pᵀ * P + Qᵀ * Q = 1) :
      (fromBlocks (P * Pᵀ) (P * Qᵀ) (Q * Pᵀ) (Q * Qᵀ)).rank = 4 := by
    rw [← fromRows_mul_fromCols, ← transpose_fromRows, rank_self_mul_transpose,
      ← rank_transpose_mul_self, transpose_fromRows, fromCols_mul_fromRows, h]
    simp
  refine ⟨H, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    change (φ X)ᵀ = φ X ∧ (φ Y)ᵀ = φ Y ∧ (φ Z)ᵀ = φ Z ∧ True
    simp [ht, X, Y, Z, U, V, I, O, fromBlocks_transpose]
  · refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
    · change (C (φ X) (φ Y)).rank = 4
      rw [← rank_self_mul_transpose, hxy, hr]
      simpa using hproj 1 0 (by simp)
    · change (C (φ Y) (φ Z)).rank = 4
      rw [← rank_self_mul_transpose, hyz, hr]
      simpa using hproj 0 1 (by simp)
  · rw [← commutator_gram_rank_eq, Fin.sum_univ_two]
    change (C (φ X) (φ Y) * (C (φ X) (φ Y))ᵀ + C (φ Y) (φ Z) * (C (φ Y) (φ Z))ᵀ).rank = 8
    rw [hxy, hyz, ← map_add, hr, fromBlocks_add]
    simp [fromBlocks_one]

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
