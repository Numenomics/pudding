import NumenomicsPlan.SbiDiffRef

/-!
# `NumenomicsPlan.SbiHighDRef` — Layer 2 Zero-Mathlib Contracts for High-D SBI Scaling, RQS Bisection, Low-Rank+Diag Precision, and `GOAT` Sink Pooling

Pure, computable Lean 4 discrete algebraic theorems and executable metadata admission checkers
with **zero Mathlib dependencies**, formalizing four Wave 2–3 runtime and High-D (`10D–64D+`)
primitives:

1. **Part 1 — Exact Dyadic Bisection Bracket Invariant & Convergence:**
   Models `k`-step monotone bisection on a dyadic integer grid scaled by `2^k`, proving exact
   bracket containment (`bisectIter_preserves_bracket`), exact exponential width shrinkage
   (`bisectIter_width_exact`), the 54-step absolute dyadic width bound (`2^54 > 10^16`, i.e.
   `2^-54 < 10^-16` on `[0, 1]`, tighter than binary64 machine epsilon `2^-52` at unity), and
   tight root localization (`lo_k ≤ r < hi_k`, `bisectIter_contains_monotone_root`).
   Continuous real-line RQS invertibility lives in `Sbi.Prism.ChartMixtureFlow`; this module
   verifies the discrete bracket-halving invariant independently of floating-point rounding.
2. **Part 2 — Low-Rank + Diagonal Precision SPD (`D + U U^T > 0`) & Block-Arrow Hierarchical Sparsity:**
   Proves over exact integers that for any strictly positive diagonal `d` and arbitrary low-rank
   factor columns `uCols`, the quadratic form `v^T (diag(d) + U U^T) v` is non-negative everywhere
   (`lowRankDiagQuadForm_nonneg`) and strictly positive for every non-zero vector `v`
   (`lowRankDiagQuadForm_strict_pos`); proves the exact parameter-count savings inequality
   `d + d * r < d * (d + 1) / 2` whenever `2 * r + 1 < d` (`lowRankDiagParams_lt_fullCholesky`);
   and proves that the hierarchical block-arrow precision mask strictly forbids cross-subject
   entries (`blockArrow_forbids_cross_subject`).
3. **Part 3 — `GOAT` Key-Only Sink Unnormalized Weight Inequalities & Permutation Invariance:**
   Proves over exact natural-number weights `(wSink, ws)` and non-negative magnitudes `v_i` that
   the unnormalized denominator `wSink + natSum ws` is strictly positive even on an empty/all-masked
   token sequence (`goatTotalMass_pos_even_empty`), that the unnormalized token weight sum is
   strictly smaller than the total denominator (`goatTokenMass_strictly_lt_total`, corresponding
   under normalization to token simplex mass `∑ α_i = 1 - α_sink < 1`), that cross-multiplied
   weighted sums are strictly bounded below `goatTotalMass * M` (`goatSinkOutput_strictly_damped`,
   corresponding under normalization to magnitude damping below the max token bound `M`), and that
   both unnormalized total mass and weighted sums are invariant under arbitrary token permutations
   (`goatTotalMass_perm`, `goatWeightedSum_perm`).
4. **Part 4 — Declared Metadata Admission Checker for Stage-0 `T_0` & High-D Flows:**
   Formalizes `checkHighDFlowContract` auditing declared Boolean/Nat metadata fields: conditional
   on `stage0Enabled = true`, it requires `Train`-split fitting and positive diagonal Cholesky
   factors; for `d >= 2`, it requires a declared coarse `hasCrossBlockMixing` attestation
   (covering LU, orthogonal, or permutation mixing); and it requires admissible scale-transform
   metadata, `ActNorm`, zero-initialized residual heads, and every-epoch validation early stopping,
   proving `Except.ok () ↔ Prop` soundness plus targeted rejection theorems, exact RQS-vs-Affine
   head parameter ratios, and exact fixed-point integer ledger additivity across composed layer
   lists (`stageLedger_concat`).

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiHighDRef

open NumenomicsPlan.SbiDiffRef

/-! ## Part 1: Exact Dyadic Bisection Bracket Invariant & Exponential Convergence -/

/-- Monotone left-of-target predicate (`leTarget x = true` represents `f(x) ≤ y`):
if `x ≤ z` and `f(z) ≤ y`, then `f(x) ≤ y`. -/
def MonotoneLeTarget (leTarget : Int → Bool) : Prop :=
  ∀ x z : Int, x ≤ z → leTarget z = true → leTarget x = true

/-- One exact dyadic bisection step on an integer bracket `(lo, hi)`. -/
def bisectStep (leTarget : Int → Bool) (lo hi : Int) : Int × Int :=
  let mid := lo + (hi - lo) / 2
  if leTarget mid then (mid, hi) else (lo, mid)

/-- `k` iterated exact dyadic bisection steps on `(lo, hi)`. -/
def bisectIter (leTarget : Int → Bool) : Nat → Int → Int → Int × Int
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi =>
    let p := bisectStep leTarget lo hi
    bisectIter leTarget k p.1 p.2

theorem bisectStep_preserves_bracket (leTarget : Int → Bool) (lo hi : Int) (span : Nat)
    (hWidth : hi - lo = (2 * span : Nat))
    (hLo : leTarget lo = true) (hHi : leTarget hi = false) :
    let p := bisectStep leTarget lo hi
    p.1 ≤ p.2 ∧ p.2 - p.1 = (span : Int) ∧
      leTarget p.1 = true ∧ leTarget p.2 = false := by
  dsimp only [bisectStep]
  have hDiv : (hi - lo) / 2 = (span : Int) := by
    rw [hWidth]
    omega
  cases h : leTarget (lo + (hi - lo) / 2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, hLo, h⟩
  · simp only [↓reduceIte]
    refine ⟨by omega, by omega, h, hHi⟩

theorem bisectIter_preserves_bracket (leTarget : Int → Bool) :
    ∀ (k : Nat) (lo hi : Int) (span : Nat),
      hi - lo = (span * 2 ^ k : Nat) →
      leTarget lo = true →
      leTarget hi = false →
      let p := bisectIter leTarget k lo hi
      p.1 ≤ p.2 ∧ p.2 - p.1 = (span : Int) ∧
        leTarget p.1 = true ∧ leTarget p.2 = false
  | 0, lo, hi, span, hWidth, hLo, hHi => by
    simp only [bisectIter, Nat.pow_zero, Nat.mul_one] at hWidth ⊢
    exact ⟨by omega, hWidth, hLo, hHi⟩
  | k + 1, lo, hi, span, hWidth, hLo, hHi => by
    have hPow : span * 2 ^ (k + 1) = 2 * (span * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (span * 2 ^ k) 2]
    rw [hPow] at hWidth
    have hStep := bisectStep_preserves_bracket leTarget lo hi (span * 2 ^ k) hWidth hLo hHi
    rcases hStep with ⟨_, hW', hLo', hHi'⟩
    simp only [bisectIter]
    exact bisectIter_preserves_bracket leTarget k
      (bisectStep leTarget lo hi).1 (bisectStep leTarget lo hi).2 span hW' hLo' hHi'

/-- Exact exponential width law: after `k` steps on a dyadic bracket of width `span * 2^k`,
the remaining bracket width satisfies `2^k * (hi_k - lo_k) = hi_0 - lo_0`. -/
theorem bisectIter_width_exact (leTarget : Int → Bool) (k : Nat) (lo hi : Int) (span : Nat)
    (hWidth : hi - lo = (span * 2 ^ k : Nat))
    (hLo : leTarget lo = true) (hHi : leTarget hi = false) :
    let p := bisectIter leTarget k lo hi
    (p.2 - p.1) * (2 ^ k : Nat) = hi - lo := by
  dsimp only
  have h := bisectIter_preserves_bracket leTarget k lo hi span hWidth hLo hHi
  rcases h with ⟨_, hW, _, _⟩
  rw [hW, hWidth]
  exact (Int.natCast_mul span (2 ^ k)).symm

/-- Absolute dyadic width bound: after 54 halvings of a unit interval `[0, 1]`, the absolute
bracket width `2^-54` is strictly smaller than `10^-16` (`10^16 < 2^54`), tighter than IEEE-754
binary64 machine epsilon (`2^-52`) at unity (note: not sub-ULP near zero). -/
theorem bisect54_abs_width_below_1e16 : (10 ^ 16 : Nat) < 2 ^ 54 := by
  decide

/-- For any monotone predicate `leTarget` (`f(x) ≤ y`), any discrete root `r` with
`leTarget r = true` and `leTarget (r + 1) = false` remains tightly localized in `[lo_k, hi_k)`
(`lo_k ≤ r ∧ r < hi_k`) after `k` bisection steps. -/
theorem bisectIter_contains_monotone_root (leTarget : Int → Bool)
    (hMono : MonotoneLeTarget leTarget) (k : Nat) (lo hi r : Int) (span : Nat)
    (hWidth : hi - lo = (span * 2 ^ k : Nat))
    (hLo : leTarget lo = true) (hHi : leTarget hi = false)
    (hRootLe : leTarget r = true) (hRootGt : leTarget (r + 1) = false) :
    let p := bisectIter leTarget k lo hi
    p.1 ≤ r ∧ r < p.2 := by
  dsimp only
  have h := bisectIter_preserves_bracket leTarget k lo hi span hWidth hLo hHi
  rcases h with ⟨_, _, hLoK, hHiK⟩
  constructor
  · by_cases h1 : (bisectIter leTarget k lo hi).1 ≤ r
    · exact h1
    · have hgt : r + 1 ≤ (bisectIter leTarget k lo hi).1 := by omega
      have hbad := hMono (r + 1) (bisectIter leTarget k lo hi).1 hgt hLoK
      rw [hRootGt] at hbad
      cases hbad
  · by_cases h2 : r < (bisectIter leTarget k lo hi).2
    · exact h2
    · have hle : (bisectIter leTarget k lo hi).2 ≤ r := by omega
      have hbad := hMono (bisectIter leTarget k lo hi).2 r hle hRootLe
      rw [hHiK] at hbad
      cases hbad

/-! ## Part 2: Low-Rank + Diagonal Precision SPD (`D + U U^T > 0`) & Block-Arrow Sparsity -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have hn : 0 < -x := by omega
    have hmul : 0 < (-x) * (-x) := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Exact integer inner product `∑_i a_i * b_i`. -/
def intDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + intDot as bs

/-- Exact diagonal quadratic form `v^T diag(d) v = ∑_i d_i * v_i^2`. -/
def diagQuadForm : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | d :: ds, v :: vs => d * (v * v) + diagQuadForm ds vs

/-- Exact low-rank Gram quadratic form `v^T (U U^T) v = ∑_k (u_k · v)^2`. -/
def lowRankQuadForm : List (List Int) → List Int → Int
  | [], _ => 0
  | u :: us, v =>
    let ip := intDot u v
    ip * ip + lowRankQuadForm us v

/-- Combined Low-Rank + Diagonal precision quadratic form `v^T (diag(d) + U U^T) v`. -/
def lowRankDiagQuadForm (d : List Int) (uCols : List (List Int)) (v : List Int) : Int :=
  diagQuadForm d v + lowRankQuadForm uCols v

theorem lowRankQuadForm_nonneg (uCols : List (List Int)) (v : List Int) :
    0 ≤ lowRankQuadForm uCols v := by
  induction uCols with
  | nil => simp [lowRankQuadForm]
  | cons u us ih =>
    simp only [lowRankQuadForm]
    have hsq := int_sq_nonneg (intDot u v)
    omega

theorem diagQuadForm_nonneg :
    ∀ (d v : List Int), (∀ x ∈ d, 0 < x) → 0 ≤ diagQuadForm d v
  | [], _, _ => by simp [diagQuadForm]
  | _ :: _, [], _ => by simp [diagQuadForm]
  | di :: ds, vi :: vs, hd => by
    simp only [diagQuadForm]
    have hdi : 0 < di := hd di (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hd x (by simp [hx])
    have hterm : 0 ≤ di * (vi * vi) := Int.mul_nonneg (by omega) (int_sq_nonneg vi)
    have hrest := diagQuadForm_nonneg ds vs hds
    omega

theorem diagQuadForm_pos_of_nonzero :
    ∀ (d v : List Int),
      d.length = v.length →
      (∀ x ∈ d, 0 < x) →
      (∃ y ∈ v, y ≠ 0) →
      0 < diagQuadForm d v
  | [], [], _, _, ⟨y, hy, _⟩ => by simp at hy
  | _ :: _, [], hLen, _, _ => by simp at hLen
  | [], _ :: _, hLen, _, _ => by simp at hLen
  | di :: ds, vi :: vs, hLen, hd, ⟨y, hy, hne⟩ => by
    simp only [diagQuadForm]
    have hdi : 0 < di := hd di (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hd x (by simp [hx])
    have hLen' : ds.length = vs.length := by simpa using hLen
    have hrestNonneg := diagQuadForm_nonneg ds vs hds
    by_cases hvi : vi ≠ 0
    · have hterm : 0 < di * (vi * vi) := Int.mul_pos hdi (int_sq_pos_of_ne_zero hvi)
      omega
    · have hyTail : y ∈ vs := by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | htail
        · exact False.elim (hvi hne)
        · exact htail
      have hterm : 0 ≤ di * (vi * vi) := Int.mul_nonneg (by omega) (int_sq_nonneg vi)
      have hrestPos := diagQuadForm_pos_of_nonzero ds vs hLen' hds ⟨y, hyTail, hne⟩
      omega

theorem lowRankDiagQuadForm_nonneg (d : List Int) (uCols : List (List Int)) (v : List Int)
    (hd : ∀ x ∈ d, 0 < x) :
    0 ≤ lowRankDiagQuadForm d uCols v := by
  unfold lowRankDiagQuadForm
  have h1 := diagQuadForm_nonneg d v hd
  have h2 := lowRankQuadForm_nonneg uCols v
  omega

/-- Strict positive-definiteness of `diag(d) + U U^T` for every strictly positive diagonal `d > 0`,
arbitrary factor matrix `U`, and non-zero vector `v`. -/
theorem lowRankDiagQuadForm_strict_pos (d : List Int) (uCols : List (List Int)) (v : List Int)
    (hLen : d.length = v.length) (hd : ∀ x ∈ d, 0 < x) (hnz : ∃ y ∈ v, y ≠ 0) :
    0 < lowRankDiagQuadForm d uCols v := by
  unfold lowRankDiagQuadForm
  have h1 := diagQuadForm_pos_of_nonzero d v hLen hd hnz
  have h2 := lowRankQuadForm_nonneg uCols v
  omega

/-- Parameter count of a rank-`r` Low-Rank + Diagonal precision (`d + d * r`) is strictly smaller
than a full `d × d` Cholesky factor (`d * (d + 1) / 2`) whenever `2 * r + 1 < d` and `d > 0`. -/
theorem lowRankDiagParams_lt_fullCholesky (d r : Nat) (_hd : 0 < d) (hr : 2 * r + 1 < d) :
    d + d * r < d * (d + 1) / 2 := by
  have h2 : 2 * (d + d * r) + 1 < d * (d + 1) := by
    have hmul : d * (2 * r + 2) ≤ d * d := Nat.mul_le_mul_left d (by omega)
    have hdist1 : d * (d + 1) = d * d + d := by
      rw [Nat.mul_add, Nat.mul_one]
    have hdist2 : d * (2 * r + 2) = 2 * (d + d * r) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
      omega
    omega
  omega

/-- Hierarchical block-arrow precision sparsity mask for `pPop` population parameters followed by
`J` subjects of `pLoc` local parameters each: permits `(pop, pop)`, `(pop, subj_g)`,
`(subj_g, pop)`, and intra-subject `(subj_g, subj_g)`, while strictly forbidding cross-subject
entries `(subj_g1, subj_g2)` for `g1 ≠ g2`. -/
def blockArrowEntryAllowed (pPop pLoc i j : Nat) : Bool :=
  if i < pPop || j < pPop then
    true
  else if pLoc == 0 then
    false
  else
    (i - pPop) / pLoc == (j - pPop) / pLoc

theorem blockArrow_forbids_cross_subject (pPop pLoc g1 g2 a b : Nat)
    (hpLoc : 0 < pLoc) (ha : a < pLoc) (hb : b < pLoc) (hne : g1 ≠ g2) :
    blockArrowEntryAllowed pPop pLoc (pPop + g1 * pLoc + a) (pPop + g2 * pLoc + b) = false := by
  unfold blockArrowEntryAllowed
  have hi : ¬ (pPop + g1 * pLoc + a < pPop) := by omega
  have hj : ¬ (pPop + g2 * pLoc + b < pPop) := by omega
  have hp0 : (pLoc == 0) = false := by
    cases pLoc with
    | zero => omega
    | succ _ => rfl
  have hsub1 : pPop + g1 * pLoc + a - pPop = a + g1 * pLoc := by omega
  have hsub2 : pPop + g2 * pLoc + b - pPop = b + g2 * pLoc := by omega
  have hdiv1 : (a + g1 * pLoc) / pLoc = g1 := by
    rw [Nat.add_mul_div_right _ _ hpLoc, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hdiv2 : (b + g2 * pLoc) / pLoc = g2 := by
    rw [Nat.add_mul_div_right _ _ hpLoc, Nat.div_eq_of_lt hb, Nat.zero_add]
  simp only [Bool.or_eq_true, decide_eq_true_eq, hp0, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => rcases h with h1 | h2 <;> omega
  · rw [hsub1, hsub2, hdiv1, hdiv2]
    exact beq_false_of_ne hne

/-! ## Part 3: `GOAT` Key-Only Sink Unnormalized Weight Inequalities & Permutation Invariance -/

def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

def natWeightedSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: rest => w * v + natWeightedSum rest

/-- Unnormalized `GOAT` denominator `w_sink + ∑_i w_i` with positive key-only sink weight `wSink`. -/
def goatTotalMass (wSink : Nat) (ws : List Nat) : Nat :=
  wSink + natSum ws

/-- Even on an empty/all-masked token sequence (`ws = []`), positive `wSink` guarantees a strictly
positive unnormalized denominator `wSink + natSum ws > 0`. -/
theorem goatTotalMass_pos_even_empty (wSink : Nat) (ws : List Nat) (hSink : 0 < wSink) :
    0 < goatTotalMass wSink ws := by
  unfold goatTotalMass; omega

/-- Unnormalized token weight sum is strictly less than the `GOAT` denominator
(`natSum ws < wSink + natSum ws`), which under normalization corresponds to total token attention
mass `∑ α_i = 1 - α_sink < 1`. -/
theorem goatTokenMass_strictly_lt_total (wSink : Nat) (ws : List Nat) (hSink : 0 < wSink) :
    natSum ws < goatTotalMass wSink ws := by
  unfold goatTotalMass; omega

private theorem natWeightedSum_le_bound :
    ∀ (pairs : List (Nat × Nat)) (M : Nat),
      (∀ p ∈ pairs, p.2 ≤ M) →
      natWeightedSum pairs ≤ natSum (pairs.map Prod.fst) * M
  | [], _, _ => by simp [natWeightedSum, natSum]
  | (w, v) :: rest, M, hM => by
    simp only [natWeightedSum, List.map_cons, natSum, Nat.add_mul]
    have hv : v ≤ M := hM (w, v) (by simp)
    have hrest := natWeightedSum_le_bound rest M (fun p hp => hM p (by simp [hp]))
    have hterm : w * v ≤ w * M := Nat.mul_le_mul_left w hv
    omega

/-- Cross-multiplied outlier-damping inequality over non-negative natural weights `w_i` and
magnitudes `v_i ≤ M`: with `wSink > 0` and `M > 0`, `∑ w_i * v_i < (w_sink + ∑ w_i) * M`.
Dividing by `goatTotalMass` yields the normalized scalar-magnitude damping interpretation
`(∑ w_i * v_i) / (w_sink + ∑ w_i) < M` when sink value is zero. -/
theorem goatSinkOutput_strictly_damped (wSink M : Nat) (pairs : List (Nat × Nat))
    (hSink : 0 < wSink) (hM : 0 < M) (hBound : ∀ p ∈ pairs, p.2 ≤ M) :
    natWeightedSum pairs < goatTotalMass wSink (pairs.map Prod.fst) * M := by
  have hle := natWeightedSum_le_bound pairs M hBound
  unfold goatTotalMass
  rw [Nat.add_mul]
  have hpos : 0 < wSink * M := Nat.mul_pos hSink hM
  omega

private theorem natSum_perm {xs ys : List Nat} (h : List.Perm xs ys) :
    natSum xs = natSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [natSum, ih]
  | swap x y l => simp [natSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem goatTotalMass_perm (wSink : Nat) {xs ys : List Nat} (h : List.Perm xs ys) :
    goatTotalMass wSink xs = goatTotalMass wSink ys := by
  unfold goatTotalMass
  rw [natSum_perm h]

theorem goatWeightedSum_perm {xs ys : List (Nat × Nat)} (h : List.Perm xs ys) :
    natWeightedSum xs = natWeightedSum ys := by
  induction h with
  | nil => rfl
  | cons p _ ih =>
    cases p
    simp [natWeightedSum, ih]
  | swap p q l =>
    cases p; cases q
    simp [natWeightedSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Part 4: Declared Metadata Admission Checker for Stage-0 `T_0` & High-D Flows -/

inductive Stage0FitSplit where
  | train
  | selection
  | calibration
  | evaluation
  deriving DecidableEq, Repr, Inhabited

inductive ScaleTransformKind where
  | shiftedSoftplusArcsinh
  | boundedTanhClamp (maxFactorX100 : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Scale transform admissibility: unbounded smooth `shifted_softplus(arcsinh(s))` is always
admissible, whereas a bounded `tanh` clamp is admissible only if its maximum contraction factor
covers the declared target contraction (`targetContractionX100 ≤ maxFactorX100`). -/
def scaleTransformAdmissible (kind : ScaleTransformKind) (targetContractionX100 : Nat) : Bool :=
  match kind with
  | .shiftedSoftplusArcsinh => true
  | .boundedTanhClamp maxFactorX100 => decide (targetContractionX100 ≤ maxFactorX100)

/-- Number of unconstrained RQS head outputs per transformed coordinate (`3*K - 1`). -/
def rqsParamsPerDim (nBins : Nat) : Nat := 3 * nBins - 1

/-- Number of affine coupling head outputs per transformed coordinate (`2`). -/
def affineParamsPerDim : Nat := 2

/-- At `K = 8` bins, RQS emits `23` head parameters per coordinate (`> 10×` affine's `2`). -/
theorem rqs_head_ratio_gt_10x : rqsParamsPerDim 8 = 23 ∧ 10 * affineParamsPerDim < rqsParamsPerDim 8 := by
  decide

/-- High-D flow + optional Stage-0 `T_0` declared metadata descriptor.
Note: `stage0FitSplit` and `stage0AllDiagPos` are enforced conditionally when `stage0Enabled = true`;
`hasCrossBlockMixing` is a coarse boolean metadata attestation covering LU, orthogonal, or
permutation mixing. -/
structure HighDFlowContractInput where
  paramDim : Nat
  stage0Enabled : Bool
  stage0FitSplit : Stage0FitSplit
  stage0AllDiagPos : Bool
  hasCrossBlockMixing : Bool
  scaleKind : ScaleTransformKind
  targetContractionX100 : Nat
  actNormEnabled : Bool
  zeroInitHeads : Bool
  everyEpochValEarlyStop : Bool
  deriving DecidableEq, Repr, Inhabited

def HighDFlowContractValid (input : HighDFlowContractInput) : Prop :=
  1 ≤ input.paramDim ∧
  (input.stage0Enabled = true →
    input.stage0FitSplit = .train ∧ input.stage0AllDiagPos = true) ∧
  (2 ≤ input.paramDim → input.hasCrossBlockMixing = true) ∧
  scaleTransformAdmissible input.scaleKind input.targetContractionX100 = true ∧
  input.actNormEnabled = true ∧
  input.zeroInitHeads = true ∧
  input.everyEpochValEarlyStop = true

def checkHighDFlowContract (input : HighDFlowContractInput) : Except String Unit :=
  if input.paramDim == 0 then
    .error "HIGHD_ZERO_PARAM_DIM"
  else if input.stage0Enabled && input.stage0FitSplit != .train then
    .error "HIGHD_STAGE0_SPLIT_LEAKAGE"
  else if input.stage0Enabled && !input.stage0AllDiagPos then
    .error "HIGHD_STAGE0_NONPOS_CHOLESKY_DIAG"
  else if input.paramDim >= 2 && !input.hasCrossBlockMixing then
    .error "HIGHD_MISSING_CROSS_BLOCK_MIXING"
  else if !scaleTransformAdmissible input.scaleKind input.targetContractionX100 then
    .error "HIGHD_SCALE_CLAMP_SATURATION"
  else if !input.actNormEnabled then
    .error "HIGHD_MISSING_ACTNORM"
  else if !input.zeroInitHeads then
    .error "HIGHD_NONZERO_INIT_HEADS"
  else if !input.everyEpochValEarlyStop then
    .error "HIGHD_COARSE_EARLY_STOPPING"
  else
    .ok ()

theorem checkHighDFlowContract_sound (input : HighDFlowContractInput) :
    checkHighDFlowContract input = .ok () ↔ HighDFlowContractValid input := by
  unfold checkHighDFlowContract HighDFlowContractValid
  cases hdim : input.paramDim with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq,
      not_false_eq_true, true_and]
    cases hs0 : input.stage0Enabled <;> cases hsp : input.stage0FitSplit <;>
      cases hdp : input.stage0AllDiagPos <;> cases hmix : input.hasCrossBlockMixing <;>
      cases hsc : scaleTransformAdmissible input.scaleKind input.targetContractionX100 <;>
      cases han : input.actNormEnabled <;> cases hzi : input.zeroInitHeads <;>
      cases hes : input.everyEpochValEarlyStop <;>
      by_cases hge2 : 2 ≤ n + 1 <;>
      simp [hge2]

theorem checkHighDFlowContract_rejects_unmixed_coupling (input : HighDFlowContractInput)
    (hDim : 2 ≤ input.paramDim) (hNoMix : input.hasCrossBlockMixing = false) :
    checkHighDFlowContract input ≠ .ok () := by
  intro h
  have hv := (checkHighDFlowContract_sound input).mp h
  have hm := hv.2.2.1 hDim
  rw [hNoMix] at hm
  cases hm

theorem checkHighDFlowContract_rejects_saturated_scale_clamp (input : HighDFlowContractInput)
    (maxFactor : Nat) (hKind : input.scaleKind = .boundedTanhClamp maxFactor)
    (hSat : maxFactor < input.targetContractionX100) :
    checkHighDFlowContract input ≠ .ok () := by
  intro h
  have hv := (checkHighDFlowContract_sound input).mp h
  have hsc := hv.2.2.2.1
  rw [hKind] at hsc
  simp [scaleTransformAdmissible] at hsc
  omega

theorem checkHighDFlowContract_rejects_non_train_stage0 (input : HighDFlowContractInput)
    (hEn : input.stage0Enabled = true) (hLeak : input.stage0FitSplit ≠ .train) :
    checkHighDFlowContract input ≠ .ok () := by
  intro h
  have hv := (checkHighDFlowContract_sound input).mp h
  exact hLeak (hv.2.1 hEn).1

/-- Exact integer sum of fixed-point per-layer log-det ledger entries. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

private theorem intListSum_append (xs ys : List Int) :
    intListSum (xs ++ ys) = intListSum xs + intListSum ys := by
  induction xs with
  | nil => simp [intListSum]
  | cons x rest ih =>
    simp only [List.cons_append, intListSum, ih]
    omega

/-- Fixed-point integer log-density ledger accumulating base density, optional Stage-0 term,
and per-layer terms across a list of flow layers. (Models the discrete ledger accumulation only;
continuous change-of-variables Jacobian proofs live in `Sbi.Prism.ChartMixtureFlow`.) -/
def stageLedgerSum (ldBase ldStage0 : Int) (layerLogDets : List Int) : Int :=
  ldBase + ldStage0 + intListSum layerLogDets

/-- Exact additive composition of the fixed-point integer ledger when concatenating two
layer-list segments `ls1` and `ls2`. -/
theorem stageLedger_concat (ldBase ldStage0 : Int) (ls1 ls2 : List Int) :
    stageLedgerSum ldBase ldStage0 (ls1 ++ ls2) =
      stageLedgerSum ldBase ldStage0 ls1 + intListSum ls2 := by
  unfold stageLedgerSum
  rw [intListSum_append]
  omega

end NumenomicsPlan.SbiHighDRef
