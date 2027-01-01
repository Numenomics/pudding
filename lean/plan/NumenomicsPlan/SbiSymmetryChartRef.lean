import NumenomicsPlan.SbiDiffRef

/-!
# `NumenomicsPlan.SbiSymmetryChartRef` — Layer 2 Zero-Mathlib Contracts for Bounded Stick-Breaking & Exchangeable-Tuple Metadata

Pure, computable Lean 4 discrete algebraic lemmas and executable metadata admission checkers for
exchangeable-tuple parameter spaces with a bounded ordered coordinate (such as
`frontier_damped_spectral_24d`, where `K = 4` exchangeable `(c, s, ω, γ)` oscillator tuples
satisfy `ω_k ∈ (2, 18)` alongside `8` non-symmetric channel coordinates), with **zero Mathlib
dependencies**:

*Scope note:*
- **Part 1** proves exact integer-scaled bounded stick-breaking properties: output length
  (`stickBreakCoords_length`, eliminating vacuous `[]`/`[gapScale]` lists), strict monotonicity
  (`stickBreak_strictly_increasing`), strict open-interval confinement
  (`stickBreak_strictly_in_open_interval`), a concrete 5-equal-gap witness on `(2, 18)` yielding
  `[5200000, 8400000, 11600000, 14800000]`, and a concrete upper-bound overflow counterexample
  for unbounded cumulative deltas (`unboundedOrderedDeltas_can_exceed_upper_bound`).
- **Part 2** proves `Except.ok () ↔ Prop` consistency between the executable metadata checker
  `checkSymmetryChartContract` and its explicit Boolean/integer contract (including feasibility
  `numTuples + 1 ≤ gapScale` and consistent unscaled integer bounds `loUnscaled < hiUnscaled`).
  Runtime whole-tuple sorting, inverse relabeling, tie-handling on zero-measure equal-frequency
  sets (requiring an almost-everywhere distinct-frequency continuous law, or explicit orbit-size
  `K! / |Stab(x)|` accounting for atomic/quantized laws), and the continuous anchored-logit
  stick-breaking Jacobian `log|det J| = K * log(hi - lo) + ∑_{i=1}^{K+1} log g_i` (separate from
  the `-log(K!)` permutation-wedge correction) are downstream obligations outside this
  zero-Mathlib checker layer.
- **Part 3** proves exact discrete replication arithmetic for `K!` equal-mass copies
  (`wedge_replication_arithmetic`, `omitting_factorial_inflates_replicated_mass`), illustrating
  the individual component log-density offset (`+ln 24` for `K = 4`) when omitting `1 / K!`.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiSymmetryChartRef

open NumenomicsPlan.SbiDiffRef

/-! ## Part 1: Bounded Stick-Breaking Simplex — Length, Strict Ordering & Zero Upper-Bound Leakage -/

/-- Parts-per-million fixed-point scale for softmax gap simplex `(g_1, ..., g_{K+1})`. -/
def gapScale : Nat := 1000000

/-- Running prefix sums of positive gaps, returning the cumulative totals after each element. -/
def prefixSumsAux : List Nat → Nat → List Nat
  | [], _ => []
  | g :: gs, acc =>
    let next := acc + g
    next :: prefixSumsAux gs next

/-- First `K` cumulative prefix sums from a `(K + 1)`-gap simplex (dropping the final total `1`). -/
def interiorPrefixSums : List Nat → List Nat
  | [] => []
  | [_] => []
  | g :: g2 :: gs => prefixSumsAux (g :: (g2 :: gs).dropLast) 0

/-- Exact integer-scaled bounded stick-breaking coordinates from unscaled integer bounds
`loUnscaled < hiUnscaled`:
`ω_k * gapScale = loUnscaled * gapScale + (hiUnscaled - loUnscaled) * S_k`,
where `S_k = ∑_{i ≤ k} g_i`. -/
def stickBreakCoords (loUnscaled hiUnscaled : Int) (gaps : List Nat) : List Int :=
  (interiorPrefixSums gaps).map
    (fun s : Nat => loUnscaled * (gapScale : Int) + (hiUnscaled - loUnscaled) * (s : Int))

private theorem foldl_add_shift (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x]
    omega

private theorem sumNat_nil : sumNat [] = 0 := rfl

private theorem sumNat_cons (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := by
  unfold sumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift xs x

private theorem prefixSumsAux_length :
    ∀ (gs : List Nat) (acc : Nat), (prefixSumsAux gs acc).length = gs.length
  | [], _ => rfl
  | _ :: gs, acc => by
    simp only [prefixSumsAux, List.length_cons, prefixSumsAux_length gs (acc + _)]

private theorem prefixSumsAux_gt_acc :
    ∀ (gs : List Nat) (acc : Nat),
      (∀ g ∈ gs, 0 < g) →
      ∀ x ∈ prefixSumsAux gs acc, acc < x
  | [], _, _, _, hx => nomatch hx
  | g :: gs, acc, hpos, x, hx => by
    simp only [prefixSumsAux, List.mem_cons] at hx
    have hg : 0 < g := hpos g (by simp)
    rcases hx with rfl | htail
    · omega
    · have hgt := prefixSumsAux_gt_acc gs (acc + g)
        (fun y hy => hpos y (by simp [hy])) x htail
      omega

private theorem prefixSumsAux_pairwise_lt :
    ∀ (gs : List Nat) (acc : Nat),
      (∀ g ∈ gs, 0 < g) →
      (prefixSumsAux gs acc).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | g :: gs, acc, hpos => by
    simp only [prefixSumsAux, List.pairwise_cons]
    refine ⟨?_, prefixSumsAux_pairwise_lt gs (acc + g) (fun y hy => hpos y (by simp [hy]))⟩
    intro x hx
    exact prefixSumsAux_gt_acc gs (acc + g) (fun y hy => hpos y (by simp [hy])) x hx

private theorem prefixSumsAux_le_acc_add_sum :
    ∀ (gs : List Nat) (acc : Nat),
      ∀ x ∈ prefixSumsAux gs acc, x ≤ acc + sumNat gs
  | [], _, _, hx => nomatch hx
  | g :: gs, acc, x, hx => by
    simp only [prefixSumsAux, List.mem_cons] at hx
    rw [sumNat_cons]
    rcases hx with rfl | htail
    · omega
    · have hle := prefixSumsAux_le_acc_add_sum gs (acc + g) x htail
      omega

private theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [List.cons_append, sumNat_cons, sumNat_cons, ih]
    omega

private theorem list_dropLast_append_last :
    ∀ (xs : List Nat) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: zs, _ => by
    have hne : y :: zs ≠ [] := List.cons_ne_nil y zs
    have ih := list_dropLast_append_last (y :: zs) hne
    simp only [List.dropLast, List.getLast_cons hne, List.cons_append]
    exact congrArg (x :: ·) ih

private theorem mem_dropLast_mem {α : Type} :
    ∀ (xs : List α) (x : α), x ∈ xs.dropLast → x ∈ xs
  | [], _, h => nomatch h
  | [_], _, h => nomatch h
  | a :: b :: cs, x, h => by
    simp only [List.dropLast, List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_dropLast_mem (b :: cs) x ht)

private theorem pairwise_map_strict_mono {α β : Type} (f : α → β)
    (r : α → α → Prop) (q : β → β → Prop)
    (hmono : ∀ a b, r a b → q (f a) (f b)) :
    ∀ (xs : List α), xs.Pairwise r → (xs.map f).Pairwise q
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, pairwise_map_strict_mono f r q hmono xs h.2⟩
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hmono x z (h.1 z hz)

/-- Non-vacuity / exact output length: a `(K + 1)`-gap simplex produces exactly `K` bounded
stick-breaking coordinates (preventing vacuous empty-list proofs). -/
theorem stickBreakCoords_length (loUnscaled hiUnscaled : Int) (gaps : List Nat) (k : Nat)
    (hlen : gaps.length = k + 1) :
    (stickBreakCoords loUnscaled hiUnscaled gaps).length = k := by
  unfold stickBreakCoords
  rw [List.length_map]
  cases gaps with
  | nil => simp at hlen
  | cons g1 rest =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | cons g2 gs =>
      simp only [interiorPrefixSums, prefixSumsAux_length, List.length_cons, List.length_dropLast]
      simp only [List.length_cons] at hlen
      omega

/-- Exact strict monotonicity of bounded stick-breaking coordinates:
for any `loUnscaled < hiUnscaled` and any strictly positive gap simplex `gaps`, the mapped
coordinates `stickBreakCoords loUnscaled hiUnscaled gaps` are strictly increasing. -/
theorem stickBreak_strictly_increasing (loUnscaled hiUnscaled : Int) (gaps : List Nat)
    (hbound : loUnscaled < hiUnscaled) (hpos : ∀ g ∈ gaps, 0 < g) :
    (stickBreakCoords loUnscaled hiUnscaled gaps).Pairwise (· < ·) := by
  unfold stickBreakCoords
  apply pairwise_map_strict_mono
    (fun s : Nat => loUnscaled * (gapScale : Int) + (hiUnscaled - loUnscaled) * (s : Int))
    (· < ·) (· < ·)
  · intro a b hab
    have hdiff : (0 : Int) < hiUnscaled - loUnscaled := by omega
    have hlt : (a : Int) < (b : Int) := by omega
    have hmul : (hiUnscaled - loUnscaled) * (a : Int) < (hiUnscaled - loUnscaled) * (b : Int) :=
      Int.mul_lt_mul_of_pos_left hlt hdiff
    omega
  · cases gaps with
    | nil => exact List.Pairwise.nil
    | cons g1 rest =>
      cases rest with
      | nil => exact List.Pairwise.nil
      | cons g2 gs =>
        simp only [interiorPrefixSums]
        apply prefixSumsAux_pairwise_lt
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hmem
        · exact hpos g (by simp)
        · exact hpos g (List.mem_cons_of_mem g1 (mem_dropLast_mem (g2 :: gs) g hmem))

/-- Exact open-interval confinement of bounded stick-breaking coordinates:
when every gap is strictly positive and `sumNat gaps = gapScale`, every coordinate
`w ∈ stickBreakCoords loUnscaled hiUnscaled gaps` lies strictly inside
`(loUnscaled * gapScale, hiUnscaled * gapScale)` with zero upper-bound or lower-bound leakage. -/
theorem stickBreak_strictly_in_open_interval (loUnscaled hiUnscaled : Int) (gaps : List Nat)
    (hbound : loUnscaled < hiUnscaled)
    (hpos : ∀ g ∈ gaps, 0 < g)
    (hsum : sumNat gaps = gapScale) :
    ∀ w ∈ stickBreakCoords loUnscaled hiUnscaled gaps,
      loUnscaled * (gapScale : Int) < w ∧ w < hiUnscaled * (gapScale : Int) := by
  intro w hw
  unfold stickBreakCoords at hw
  rw [List.mem_map] at hw
  rcases hw with ⟨s, hs, rfl⟩
  have hdiff : (0 : Int) < hiUnscaled - loUnscaled := by omega
  cases gaps with
  | nil => simp [interiorPrefixSums] at hs
  | cons g1 rest =>
    cases rest with
    | nil => simp [interiorPrefixSums] at hs
    | cons g2 gs =>
      simp only [interiorPrefixSums] at hs
      have hne : g2 :: gs ≠ [] := List.cons_ne_nil g2 gs
      have hpos_prefix : ∀ g ∈ g1 :: (g2 :: gs).dropLast, 0 < g := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hmem
        · exact hpos g (by simp)
        · exact hpos g (List.mem_cons_of_mem g1 (mem_dropLast_mem (g2 :: gs) g hmem))
      have hs_pos : 0 < s := prefixSumsAux_gt_acc (g1 :: (g2 :: gs).dropLast) 0 hpos_prefix s hs
      have hs_le : s ≤ sumNat (g1 :: (g2 :: gs).dropLast) := by
        have h := prefixSumsAux_le_acc_add_sum (g1 :: (g2 :: gs).dropLast) 0 s hs
        omega
      have hdecomp : (g2 :: gs).dropLast ++ [(g2 :: gs).getLast hne] = g2 :: gs :=
        list_dropLast_append_last (g2 :: gs) hne
      have hsum_tail : sumNat (g2 :: gs) =
          sumNat ((g2 :: gs).dropLast) + (g2 :: gs).getLast hne := by
        have h := congrArg sumNat hdecomp.symm
        rw [sumNat_append, sumNat_cons ((g2 :: gs).getLast hne) [], sumNat_nil] at h
        omega
      have hlast_mem : (g2 :: gs).getLast hne ∈ g1 :: g2 :: gs :=
        List.mem_cons_of_mem g1 (List.getLast_mem hne)
      have hlast_pos : 0 < (g2 :: gs).getLast hne := hpos _ hlast_mem
      have hs_lt_scale : s < gapScale := by
        rw [sumNat_cons] at hsum hs_le
        omega
      have hlow : (0 : Int) < (hiUnscaled - loUnscaled) * (s : Int) := by
        have hs_int : (0 : Int) < (s : Int) := by omega
        exact Int.mul_pos hdiff hs_int
      have hhigh : (hiUnscaled - loUnscaled) * (s : Int) <
          (hiUnscaled - loUnscaled) * (gapScale : Int) := by
        have hlt : (s : Int) < (gapScale : Int) := by omega
        exact Int.mul_lt_mul_of_pos_left hlt hdiff
      constructor
      · omega
      · have hdist : loUnscaled * (gapScale : Int) + (hiUnscaled - loUnscaled) * (gapScale : Int) =
            hiUnscaled * (gapScale : Int) := by
          rw [← Int.add_mul]
          have : loUnscaled + (hiUnscaled - loUnscaled) = hiUnscaled := by omega
          rw [this]
        omega

/-- Concrete non-vacuous witness on `frontier_damped_spectral_24d` bounds `(2, 18)`:
five equal positive gaps `[200000, 200000, 200000, 200000, 200000]` map directly to
`[5200000, 8400000, 11600000, 14800000]` (scaled frequencies `5.2, 8.4, 11.6, 14.8 ∈ (2, 18)`). -/
theorem equalGaps_frontier24d_witness :
    stickBreakCoords 2 18 [200000, 200000, 200000, 200000, 200000] =
      [5200000, 8400000, 11600000, 14800000] ∧
    sumNat [200000, 200000, 200000, 200000, 200000] = gapScale :=
  ⟨rfl, rfl⟩

/-- Concrete counterexample showing why unbounded cumulative deltas (e.g. `OrderedSoftplus`)
can exceed the upper bound `hi = 18` on `frontier_damped_spectral_24d` (`lo = 2, hi = 18`). -/
theorem unboundedOrderedDeltas_can_exceed_upper_bound :
    ∃ (lo hi : Int) (deltas : List Nat),
      lo = 2 ∧ hi = 18 ∧ (∀ d ∈ deltas, 0 < d) ∧
      hi < lo + (sumNat deltas : Int) := by
  refine ⟨2, 18, [5, 5, 5, 5], rfl, rfl, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  · decide

/-! ## Part 2: Executable Metadata Admission Contract (Consistent Unscaled Integer Bounds) -/

/-- Metadata record for a permutation-symmetric bounded-order chart (e.g. `K = 4` exchangeable
oscillator tuples `(c, s, ω, γ)` with unscaled bounds `loUnscaled = 2, hiUnscaled = 18` + `8`
untouched channel coordinates). Using unscaled integer bounds matches `stickBreakCoords` directly
with zero double-scaling ambiguity. -/
structure SymmetryChartInput where
  numTuples : Nat
  tupleWidth : Nat
  orderedOffsetInTuple : Nat
  untouchedTailDim : Nat
  totalDim : Nat
  loUnscaled : Int
  hiUnscaled : Int
  sortsWholeTuplesAttested : Bool
  usesBoundedStickBreakingAttested : Bool
  appliesLogFactorialCorrectionAttested : Bool
  randomRelabelOnSampleAttested : Bool
  allStackedMembersShareFullSpaceMeasureAttested : Bool
  deriving DecidableEq, Repr, Inhabited

def SymmetryChartValid (input : SymmetryChartInput) : Prop :=
  2 ≤ input.numTuples ∧
  input.numTuples + 1 ≤ gapScale ∧
  1 ≤ input.tupleWidth ∧
  input.orderedOffsetInTuple < input.tupleWidth ∧
  input.totalDim = input.numTuples * input.tupleWidth + input.untouchedTailDim ∧
  input.loUnscaled < input.hiUnscaled ∧
  input.sortsWholeTuplesAttested = true ∧
  input.usesBoundedStickBreakingAttested = true ∧
  input.appliesLogFactorialCorrectionAttested = true ∧
  input.randomRelabelOnSampleAttested = true ∧
  input.allStackedMembersShareFullSpaceMeasureAttested = true

/-- Executable metadata admission checker for bounded permutation-symmetric tuple charts. -/
def checkSymmetryChartContract (input : SymmetryChartInput) : Except String Unit :=
  if input.numTuples < 2 then
    .error "SYM_CHART_TOO_FEW_TUPLES"
  else if gapScale < input.numTuples + 1 then
    .error "SYM_CHART_SIMPLEX_INFEASIBLE"
  else if input.tupleWidth == 0 then
    .error "SYM_CHART_ZERO_TUPLE_WIDTH"
  else if !(input.orderedOffsetInTuple < input.tupleWidth) then
    .error "SYM_CHART_BAD_ORDERED_OFFSET"
  else if input.totalDim != input.numTuples * input.tupleWidth + input.untouchedTailDim then
    .error "SYM_CHART_DIM_MISMATCH"
  else if !(input.loUnscaled < input.hiUnscaled) then
    .error "SYM_CHART_BAD_BOUNDS"
  else if !input.sortsWholeTuplesAttested then
    .error "SYM_CHART_MUST_SORT_WHOLE_TUPLES"
  else if !input.usesBoundedStickBreakingAttested then
    .error "SYM_CHART_UNBOUNDED_ORDER_LEAK"
  else if !input.appliesLogFactorialCorrectionAttested then
    .error "SYM_CHART_MISSING_LOG_FACTORIAL"
  else if !input.randomRelabelOnSampleAttested then
    .error "SYM_CHART_MISSING_RANDOM_RELABEL"
  else if !input.allStackedMembersShareFullSpaceMeasureAttested then
    .error "SYM_CHART_MIXED_MEASURE_STACKING"
  else
    .ok ()

theorem checkSymmetryChartContract_sound (input : SymmetryChartInput) :
    checkSymmetryChartContract input = .ok () ↔ SymmetryChartValid input := by
  unfold checkSymmetryChartContract SymmetryChartValid
  by_cases hk : input.numTuples < 2
  · simp [hk]; omega
  · have hk2 : 2 ≤ input.numTuples := by omega
    by_cases hfeas : gapScale < input.numTuples + 1
    · simp [hk, hfeas]; omega
    · have hfeas_ok : input.numTuples + 1 ≤ gapScale := by omega
      by_cases hw : input.tupleWidth = 0
      · simp [hk, hfeas, hw]
      · have hw1 : 1 ≤ input.tupleWidth := by omega
        by_cases hoff : input.orderedOffsetInTuple < input.tupleWidth
        · by_cases hdim : input.totalDim = input.numTuples * input.tupleWidth + input.untouchedTailDim
          · by_cases hbd : input.loUnscaled < input.hiUnscaled
            · cases hsw : input.sortsWholeTuplesAttested
              · simp [hk, hfeas, hw, hoff, hdim, hbd]
              · cases hsb : input.usesBoundedStickBreakingAttested
                · simp [hk, hfeas, hw, hoff, hdim, hbd]
                · cases hlf : input.appliesLogFactorialCorrectionAttested
                  · simp [hk, hfeas, hw, hoff, hdim, hbd]
                  · cases hrr : input.randomRelabelOnSampleAttested
                    · simp [hk, hfeas, hw, hoff, hdim, hbd]
                    · cases hsm : input.allStackedMembersShareFullSpaceMeasureAttested
                      · simp [hk, hfeas, hw, hoff, hdim, hbd]
                      · simp [hk, hk2, hfeas, hfeas_ok, hw, hw1, hoff, hdim, hbd]
            · simp [hk, hfeas, hw, hoff, hdim, hbd]
          · simp [hk, hfeas, hw, hoff, hdim]
        · simp [hk, hfeas, hw, hoff]

theorem checkSymmetryChartContract_rejects_partial_sort (input : SymmetryChartInput)
    (h : input.sortsWholeTuplesAttested = false) :
    checkSymmetryChartContract input ≠ .ok () := by
  intro hok
  have hv := (checkSymmetryChartContract_sound input).mp hok
  have := hv.2.2.2.2.2.2.1
  rw [h] at this
  cases this

theorem checkSymmetryChartContract_rejects_unbounded_softplus (input : SymmetryChartInput)
    (h : input.usesBoundedStickBreakingAttested = false) :
    checkSymmetryChartContract input ≠ .ok () := by
  intro hok
  have hv := (checkSymmetryChartContract_sound input).mp hok
  have := hv.2.2.2.2.2.2.2.1
  rw [h] at this
  cases this

theorem checkSymmetryChartContract_rejects_missing_factorial_correction (input : SymmetryChartInput)
    (h : input.appliesLogFactorialCorrectionAttested = false) :
    checkSymmetryChartContract input ≠ .ok () := by
  intro hok
  have hv := (checkSymmetryChartContract_sound input).mp hok
  have := hv.2.2.2.2.2.2.2.2.1
  rw [h] at this
  cases this

theorem checkSymmetryChartContract_rejects_mixed_measure_stacking (input : SymmetryChartInput)
    (h : input.allStackedMembersShareFullSpaceMeasureAttested = false) :
    checkSymmetryChartContract input ≠ .ok () := by
  intro hok
  have hv := (checkSymmetryChartContract_sound input).mp hok
  have := hv.2.2.2.2.2.2.2.2.2.2
  rw [h] at this
  cases this

/-! ## Part 3: Exact Factorial Replication Arithmetic & `frontier_damped_spectral_24d` Witness -/

/-- Exact factorial `K!` counting the strict-order permutations in `S_K`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => by
    have ih := fact_pos n
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_ge_two (k : Nat) (hk : 2 ≤ k) : 2 ≤ fact k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ p =>
        have hprev : 2 ≤ fact (p + 2) := ih (by omega)
        change 2 ≤ (p + 3) * fact (p + 2)
        have hmul : 1 * 2 ≤ (p + 3) * fact (p + 2) := Nat.mul_le_mul (by omega) hprev
        omega

private theorem sumNat_replicate (n m : Nat) :
    sumNat (List.replicate n m) = n * m := by
  induction n with
  | zero => simp [sumNat_nil]
  | succ k ih =>
    rw [List.replicate_succ, sumNat_cons, ih, Nat.succ_mul]
    omega

/-- Discrete replication arithmetic: summing `K!` equal copies of mass `m` yields `K! * m`,
and exact integer division by `K!` recovers `m`. -/
theorem wedge_replication_arithmetic (k m : Nat) :
    sumNat (List.replicate (fact k) m) = fact k * m ∧
    (fact k * m) / fact k = m := by
  refine ⟨sumNat_replicate (fact k) m, ?_⟩
  exact Nat.mul_div_right m (fact_pos k)

/-- Discrete replication inflation: for `K ≥ 2` and `m > 0`, summing `K!` equal copies of `m`
without dividing by `K!` strictly exceeds `m` (illustrating the `fact 4 = 24` individual
component density factor, i.e., `+ln 24` individual component log-density offset). -/
theorem omitting_factorial_inflates_replicated_mass (k m : Nat) (hk : 2 ≤ k) (hm : 0 < m) :
    m < sumNat (List.replicate (fact k) m) := by
  rw [sumNat_replicate]
  have hf := fact_ge_two k hk
  have h1 : 1 * m < fact k * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
  omega

/-- Concrete admissible metadata witness matching `frontier_damped_spectral_24d`
(`K = 4` exchangeable `(c, s, ω, γ)` tuples with unscaled `ω_k ∈ (2, 18)` + `8` untouched dims). -/
def frontierDampedSpectral24dChart : SymmetryChartInput :=
  { numTuples := 4
    tupleWidth := 4
    orderedOffsetInTuple := 2
    untouchedTailDim := 8
    totalDim := 24
    loUnscaled := 2
    hiUnscaled := 18
    sortsWholeTuplesAttested := true
    usesBoundedStickBreakingAttested := true
    appliesLogFactorialCorrectionAttested := true
    randomRelabelOnSampleAttested := true
    allStackedMembersShareFullSpaceMeasureAttested := true }

theorem frontierDampedSpectral24dChart_admissible :
    checkSymmetryChartContract frontierDampedSpectral24dChart = .ok () ∧
    stickBreakCoords frontierDampedSpectral24dChart.loUnscaled
      frontierDampedSpectral24dChart.hiUnscaled
      [200000, 200000, 200000, 200000, 200000] =
      [5200000, 8400000, 11600000, 14800000] ∧
    fact 4 = 24 :=
  ⟨rfl, rfl, rfl⟩

end NumenomicsPlan.SbiSymmetryChartRef
