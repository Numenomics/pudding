import Cascade.Specs.Milestone5Spec
import Cascade.Certificates.CrownCert

/-!
# Milestone 5, Slice 3 — Outward Rounding, Wide-Mantissa `Dyadic`, Greedy BSP, & `RefDistTracker`

Proves all 4 Slice 3 target statements of `Cascade.Milestone5Spec`:
- `outwardRoundedIntervalSound`
- `dyadicWideMantissaTruncSound`
- `greedyBspRefinesInductive`
- `refDistTrackerErrorBoundSound`
-/

noncomputable section

open Real Set
open scoped BigOperators

namespace Cascade.CertFloatingPoint

open Cascade

/-! ## Target 6: Outward-rounded interval arithmetic soundness -/

theorem outwardRoundedIntervalSound : Cascade.outwardRoundedIntervalSound := by
  intro r a b x y hx hy
  have ⟨hadd, hsub, hmul, hsq⟩ := Cascade.CrownCert.intervalArithSound a b x y hx hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- addOut
    exact ⟨(r.rd_le _).trans hadd.1, hadd.2.trans (r.le_ru _)⟩
  · -- subOut
    exact ⟨(r.rd_le _).trans hsub.1, hsub.2.trans (r.le_ru _)⟩
  · -- mulOut
    exact ⟨(r.rd_le _).trans hmul.1, hmul.2.trans (r.le_ru _)⟩
  · -- sqOut
    unfold RealInterval.mem RealInterval.sqOut
    dsimp only
    constructor
    · split_ifs
      · exact sq_nonneg x
      · exact max_le (sq_nonneg x) ((r.rd_le _).trans hsq.1)
    · exact hsq.2.trans (r.le_ru _)
  · -- expOut
    unfold RealInterval.mem RealInterval.expOut
    dsimp only
    exact ⟨max_le (Real.exp_pos x).le ((r.rd_le _).trans (Real.exp_le_exp.mpr hx.1)),
      (Real.exp_le_exp.mpr hx.2).trans (r.le_ru _)⟩
  · -- lnOut
    intro hpos
    unfold RealInterval.mem RealInterval.lnOut
    dsimp only
    exact ⟨(r.rd_le _).trans (Real.log_le_log hpos hx.1),
      (Real.log_le_log (lt_of_lt_of_le hpos hx.1) hx.2).trans (r.le_ru _)⟩

/-! ## Target 7: Wide-mantissa `Dyadic` base-`2^32` limb truncation soundness -/

private lemma evalLimbs32_append (l1 l2 : List ℕ) :
    evalLimbs32 (l1 ++ l2) = evalLimbs32 l1 + (2 ^ 32) ^ l1.length * evalLimbs32 l2 := by
  induction l1 with
  | nil => simp [evalLimbs32]
  | cons a t ih =>
      simp only [List.cons_append, evalLimbs32, List.length_cons, pow_succ, ih]
      ring

private lemma evalLimbs32_lt (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 32) :
    evalLimbs32 l < (2 ^ 32) ^ l.length := by
  induction l with
  | nil => simp [evalLimbs32]
  | cons a t ih =>
      have ha : a < 2 ^ 32 := h a (by simp)
      have ht : evalLimbs32 t < (2 ^ 32) ^ t.length :=
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [evalLimbs32, List.length_cons, pow_succ]
      calc a + 2 ^ 32 * evalLimbs32 t
          < 2 ^ 32 + 2 ^ 32 * evalLimbs32 t := Nat.add_lt_add_right ha _
        _ = 2 ^ 32 * (evalLimbs32 t + 1) := by ring
        _ ≤ 2 ^ 32 * (2 ^ 32) ^ t.length := Nat.mul_le_mul_left _ ht
        _ = (2 ^ 32) ^ t.length * 2 ^ 32 := Nat.mul_comm _ _

private lemma evalLimbs32_eq_zero_of_any_false (l : List ℕ)
    (h : l.any (fun x => decide (x ≠ 0)) = false) :
    evalLimbs32 l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        ne_eq, not_not] at h
      simp [evalLimbs32, h.1, ih h.2]

theorem dyadicWideMantissaTruncSound : Cascade.dyadicWideMantissaTruncSound := by
  intro limbs k hlimbs
  dsimp only
  set drop := limbs.length - k
  have hsplit : limbs = limbs.take drop ++ limbs.drop drop :=
    (List.take_append_drop drop limbs).symm
  have hlen : (limbs.take drop).length = drop := by
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.sub_le _ _)
  have heval : evalLimbs32 limbs =
      evalLimbs32 (limbs.take drop) + (2 ^ 32) ^ drop * evalLimbs32 (limbs.drop drop) := by
    conv_lhs => rw [hsplit]
    rw [evalLimbs32_append, hlen]
  constructor
  · rw [heval, mul_comm (evalLimbs32 (limbs.drop drop))]
    exact Nat.le_add_left _ _
  · cases hany : (limbs.take drop).any (fun l => decide (l ≠ 0))
    · have hzero := evalLimbs32_eq_zero_of_any_false (limbs.take drop) hany
      simp [heval, hzero, mul_comm]
    · have hlt : evalLimbs32 (limbs.take drop) < (2 ^ 32) ^ drop := by
        simpa [hlen] using
          evalLimbs32_lt (limbs.take drop) (fun x hx => hlimbs x (List.mem_of_mem_take hx))
      simp only [↓reduceIte, heval]
      rw [Nat.add_mul, one_mul, mul_comm (evalLimbs32 (limbs.drop drop)), add_comm]
      exact Nat.add_le_add_left (Nat.le_of_lt hlt) _

/-! ## Target 8: Executable greedy guillotine-first BSP soundness -/

private lemma bspCovers_mono {d : ℕ} {cells₁ cells₂ : List (Vec d × Vec d)}
    {bLo bHi : Vec d} (hsub : ∀ c ∈ cells₁, c ∈ cells₂) (h : BspCovers cells₁ bLo bHi) :
    BspCovers cells₂ bLo bHi := by
  induction h with
  | leaf lo hi c hc hcov => exact BspCovers.leaf lo hi c (hsub c hc) hcov
  | split lo hi j s h1 h2 _ _ ihL ihR => exact BspCovers.split lo hi j s h1 h2 ihL ihR

theorem greedyBspRefinesInductive : Cascade.greedyBspRefinesInductive := by
  intro d cells bLo bHi budget h
  induction budget generalizing cells bLo bHi with
  | zero =>
      simp [bspVerifyExec] at h
  | succ budget ih =>
      unfold bspVerifyExec at h
      dsimp only at h
      by_cases hempty : cells.isEmpty = true
      · rw [ite_eq_left hempty] at h
        cases h
      · rw [ite_eq_right hempty] at h
        by_cases hany :
            cells.any (fun c => decide (∀ j : Fin d, c.1 j ≤ bLo j ∧ bHi j ≤ c.2 j)) = true
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨c, hc, hcov⟩
          rw [decide_eq_true_eq] at hcov
          exact BspCovers.leaf bLo bHi c hc hcov
        · rw [ite_eq_right hany] at h
          split at h
          · cases h
          · rename_i j s hcut
            have hmem : (j, s) ∈
                (List.finRange d).flatMap fun j' =>
                  (cells.flatMap fun c => [c.1 j', c.2 j']).filterMap fun s' =>
                    if decide (bLo j' < s' ∧ s' < bHi j') then some (j', s') else none := by
              split at hcut
              · rename_i g hfind
                injection hcut with heq
                subst heq
                exact List.mem_of_find?_eq_some hfind
              · exact List.mem_of_head? hcut
            have hbounds : bLo j < s ∧ s < bHi j := by
              rw [List.mem_flatMap] at hmem
              rcases hmem with ⟨j', _, hmem⟩
              rw [List.mem_filterMap] at hmem
              rcases hmem with ⟨s', _, hsome⟩
              split_ifs at hsome with hcond
              injection hsome with heq
              cases heq
              exact of_decide_eq_true hcond
            rw [Bool.and_eq_true] at h
            rcases h with ⟨hL, hR⟩
            have hCovL : BspCovers cells bLo (Function.update bHi j s) :=
              bspCovers_mono (fun c hc => (List.mem_filter.mp hc).1) (ih _ _ _ hL)
            have hCovR : BspCovers cells (Function.update bLo j s) bHi :=
              bspCovers_mono (fun c hc => (List.mem_filter.mp hc).1) (ih _ _ _ hR)
            exact BspCovers.split bLo bHi j s hbounds.1 hbounds.2 hCovL hCovR

/-- Threaded-budget, arbitrary-cut-chooser BSP verifier mirroring `cert.rs:818–911`,
where:
- `chooser` selects ANY legal internal split `(j, s)` (covering Rust's sorted/deduplicated
  face candidates, guillotine-first scan, and median-face fallback);
- a single node budget `rem : ℕ` is threaded sequentially through the left and right
  subcalls (matching Rust's `remaining: &mut usize`).

Returns `some rem'` on verified coverage (with remaining budget `rem' ≤ rem`), or `none`
on failure/budget exhaustion. -/
def bspVerifyThreaded {d : ℕ}
    (chooser : List (Vec d × Vec d) → Vec d → Vec d → Option (Fin d × ℝ))
    (cells : List (Vec d × Vec d)) (bLo bHi : Vec d) : ℕ → Option ℕ
  | 0 => none
  | rem + 1 =>
      open Classical in
      if cells.isEmpty then none
      else if cells.any (fun c => decide (∀ j : Fin d, c.1 j ≤ bLo j ∧ bHi j ≤ c.2 j)) then
        some rem
      else
        match chooser cells bLo bHi with
        | none => none
        | some (j, s) =>
            if decide (bLo j < s ∧ s < bHi j) then
              let leftHi := Function.update bHi j s
              let rightLo := Function.update bLo j s
              let leftCells :=
                cells.filter (fun c => decide (boxesOverlapStrictly bLo leftHi c.1 c.2))
              let rightCells :=
                cells.filter (fun c => decide (boxesOverlapStrictly rightLo bHi c.1 c.2))
              match bspVerifyThreaded chooser leftCells bLo leftHi rem with
              | none => none
              | some remMid =>
                  if remMid ≤ rem then
                    bspVerifyThreaded chooser rightCells rightLo bHi remMid
                  else none
            else none
termination_by rem => rem

/-- Soundness for ANY legal cut chooser and shared threaded node budget (`cert.rs:818–911`):
whenever `bspVerifyThreaded chooser cells bLo bHi rem = some rem'`, the inductive
coverage predicate `BspCovers cells bLo bHi` holds (and hence every point of `boxSet bLo bHi`
lies in some cell by `CrownCert.bspBoxCoverageSound`), regardless of face sorting,
deduplication, median fallback, or node-budget allocation. -/
theorem arbitraryBspCutRefinesInductive {d : ℕ}
    (chooser : List (Vec d × Vec d) → Vec d → Vec d → Option (Fin d × ℝ))
    (cells : List (Vec d × Vec d)) (bLo bHi : Vec d) (rem rem' : ℕ)
    (h : bspVerifyThreaded chooser cells bLo bHi rem = some rem') :
    BspCovers cells bLo bHi := by
  classical
  induction rem using Nat.strong_induction_on generalizing cells bLo bHi rem' with
  | ind rem ih =>
      cases rem with
      | zero =>
          simp [bspVerifyThreaded] at h
      | succ rem =>
          unfold bspVerifyThreaded at h
          dsimp only at h
          by_cases hempty : cells.isEmpty = true
          · rw [ite_eq_left hempty] at h
            cases h
          · rw [ite_eq_right hempty] at h
            by_cases hany :
                cells.any (fun c => decide (∀ j : Fin d, c.1 j ≤ bLo j ∧ bHi j ≤ c.2 j)) = true
            · rw [List.any_eq_true] at hany
              rcases hany with ⟨c, hc, hcov⟩
              rw [decide_eq_true_eq] at hcov
              exact BspCovers.leaf bLo bHi c hc hcov
            · rw [ite_eq_right hany] at h
              cases hch : chooser cells bLo bHi with
              | none =>
                  rw [hch] at h
                  cases h
              | some js =>
                  rcases js with ⟨j, s⟩
                  rw [hch] at h
                  dsimp only at h
                  by_cases hbd : decide (bLo j < s ∧ s < bHi j) = true
                  · rw [ite_eq_left hbd] at h
                    have hbounds : bLo j < s ∧ s < bHi j := of_decide_eq_true hbd
                    cases hL : bspVerifyThreaded chooser
                        (cells.filter (fun c =>
                          decide (boxesOverlapStrictly bLo (Function.update bHi j s) c.1 c.2)))
                        bLo (Function.update bHi j s) rem with
                    | none =>
                        rw [hL] at h
                        cases h
                    | some remMid =>
                        rw [hL] at h
                        dsimp only at h
                        by_cases hle : remMid ≤ rem
                        · rw [ite_eq_left hle] at h
                          have hCovL : BspCovers cells bLo (Function.update bHi j s) :=
                            bspCovers_mono (fun c hc => (List.mem_filter.mp hc).1)
                              (ih rem (Nat.lt_succ_self rem) _ _ _ remMid hL)
                          have hCovR : BspCovers cells (Function.update bLo j s) bHi :=
                            bspCovers_mono (fun c hc => (List.mem_filter.mp hc).1)
                              (ih remMid (Nat.lt_succ_of_le hle) _ _ _ rem' h)
                          exact BspCovers.split bLo bHi j s hbounds.1 hbounds.2 hCovL hCovR
                        · rw [ite_eq_right hle] at h
                          cases h
                  · rw [ite_eq_right hbd] at h
                    cases h

/-! ## Target 9: `RefDistTracker::query_upper` forward-error envelope soundness -/

theorem refDistTrackerErrorBoundSound : Cascade.refDistTrackerErrorBoundSound := by
  intro d a b sA2 sAB sB2 raw errA2 errAB errB2 quadRound dt hA2 hAB hB2 hRaw
  have hexpand :
      (∑ k : Fin d, (a k + dt * b k) ^ 2) =
        (∑ k : Fin d, a k ^ 2) + 2 * dt * (∑ k : Fin d, a k * b k) +
          dt ^ 2 * (∑ k : Fin d, b k ^ 2) := by
    have hterm : ∀ k : Fin d, (a k + dt * b k) ^ 2 =
        a k ^ 2 + 2 * dt * (a k * b k) + dt ^ 2 * b k ^ 2 := fun k => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA2' : (∑ k : Fin d, a k ^ 2) - sA2 ≤ errA2 := by
    have h := (abs_le.mp hA2).1
    linarith
  have hB2' : dt ^ 2 * ((∑ k : Fin d, b k ^ 2) - sB2) ≤ dt ^ 2 * errB2 := by
    have h : (∑ k : Fin d, b k ^ 2) - sB2 ≤ errB2 := by
      have h1 := (abs_le.mp hB2).1
      linarith
    exact mul_le_mul_of_nonneg_left h (sq_nonneg dt)
  have hAB' : dt * ((∑ k : Fin d, a k * b k) - sAB) ≤ |dt| * errAB := by
    have habs : |(∑ k : Fin d, a k * b k) - sAB| ≤ errAB := by
      rw [abs_sub_comm]
      exact hAB
    calc dt * ((∑ k : Fin d, a k * b k) - sAB)
        ≤ |dt * ((∑ k : Fin d, a k * b k) - sAB)| := le_abs_self _
      _ = |dt| * |(∑ k : Fin d, a k * b k) - sAB| := abs_mul _ _
      _ ≤ |dt| * errAB := mul_le_mul_of_nonneg_left habs (abs_nonneg dt)
  have hRaw' : sA2 + dt * (2 * sAB + dt * sB2) - raw ≤ quadRound := by
    have h := (abs_le.mp hRaw).1
    linarith
  have hMax : raw ≤ max 0 raw := le_max_right 0 raw
  rw [hexpand]
  linarith

end Cascade.CertFloatingPoint
