import Cascade.Specs.PilotSpec

/-!
# Randomized WALNUTS Refinement, Root-Relative Path Ratios & Planar Fold Hysteresis

Formalizes the mathematical invariants for the randomized WALNUTS-inside-NUTS kernel
(`crates/numenomics-algo/src/nuts.rs`) and planar fold slice detector
(`crates/numenomics-cascade/src/sota/plan.rs`):

1. **Sixth-power soft acceptance & log-odds continuation**:
   `walnutsSoftAccept e δ = 1 / (1 + (e / δ)^6)` lies in `(0, 1]`, equals `1` at `e = 0`,
   has continuation probability `(e / δ)^6 / (1 + (e / δ)^6)`, and matches the cancellation-free
   log-odds formula `walnutsLogContinue e δ = -log(1 + exp(6 (log δ - log e)))`.
2. **Dyadic level PMF & coarse-only reversal ratio**:
   `walnutsLevelProb K a k` with fallback `1` at `k = K` is nonnegative on `[0, 1]^K`,
   sums to `1` over `k ∈ {0, ..., K}`, and cancels the selected level's acceptance probability
   under time-symmetric energy error so only coarser levels `j < k` enter `P_rev(k) / P_fwd(k)`.
3. **Root-relative path re-rooting & lazy outer-subtree extension**:
   For an oriented block of edges `[a, b)` with left-going probabilities `rev` and right-going
   probabilities `fwd`, `intervalRootedProb fwd rev a b i` satisfies single-edge telescoping,
   preserves all existing root-relative weights `P(B' | i) / P(B' | s)` unchanged when extending
   outward on either the right (`[b, c)`) or left (`[a', a)`), updates outward boundary ratios
   by `rev b / fwd b` (right step) and `fwd a / rev a` (left step), and satisfies exact pairwise
   biased-progressive Boltzmann flux symmetry.
4. **Hysteresis counterexample & planar fold slice invariants**:
   Concrete curvature-step witness where deterministic threshold WALNUTS suffers a backward
   reversibility rejection while randomized sixth-power WALNUTS retains strictly positive forward
   and reverse probabilities; plus deadband stability of `fold_inside_step` / `fold_peaks_step`
   and convexity of concave-quadratic superlevel sets (ruling out deep interior troughs on
   Gaussian slices while a 3-fold sinusoidal ridge triggers 3 peak entries).
-/

noncomputable section

open Real
open scoped BigOperators

namespace Cascade.RandomizedWalnuts

/-! ## Section 1: Sixth-Power Soft Acceptance & Log-Odds Continuation -/

/-- Sixth-power soft level-acceptance probability `1 / (1 + (e / δ)^6)` (`nuts.rs:4800`). -/
def walnutsSoftAccept (e δ : ℝ) : ℝ :=
  1 / (1 + (e / δ) ^ 6)

/-- Cancellation-free log-continuation probability `-log(1 + exp(6 (log δ - log e)))`
(`nuts.rs:4690`, `-log_add_exp(0.0, 6.0 * (tolerance.ln() - error.ln()))`). -/
def walnutsLogContinue (e δ : ℝ) : ℝ :=
  -Real.log (1 + Real.exp (6 * (Real.log δ - Real.log e)))

private lemma sixth_pow_nonneg (x : ℝ) : 0 ≤ x ^ 6 := by
  have hsq : x ^ 6 = (x ^ 3) ^ 2 := by ring
  rw [hsq]
  positivity

theorem walnutsSoftAccept_at_zero (δ : ℝ) : walnutsSoftAccept 0 δ = 1 := by
  unfold walnutsSoftAccept
  norm_num

theorem walnutsSoftAccept_pos (e δ : ℝ) : 0 < walnutsSoftAccept e δ := by
  unfold walnutsSoftAccept
  have h6 : 0 ≤ (e / δ) ^ 6 := sixth_pow_nonneg (e / δ)
  positivity

theorem walnutsSoftAccept_le_one (e δ : ℝ) : walnutsSoftAccept e δ ≤ 1 := by
  unfold walnutsSoftAccept
  have h6 : 0 ≤ (e / δ) ^ 6 := sixth_pow_nonneg (e / δ)
  exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem one_sub_walnutsSoftAccept (e δ : ℝ) :
    1 - walnutsSoftAccept e δ = (e / δ) ^ 6 / (1 + (e / δ) ^ 6) := by
  unfold walnutsSoftAccept
  have h6 : 0 ≤ (e / δ) ^ 6 := sixth_pow_nonneg (e / δ)
  have hd : 1 + (e / δ) ^ 6 ≠ 0 := by linarith
  field_simp [hd]
  ring

theorem one_sub_walnutsSoftAccept_pos {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    0 < 1 - walnutsSoftAccept e δ := by
  rw [one_sub_walnutsSoftAccept]
  positivity

theorem exp_walnutsLogContinue {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    Real.exp (walnutsLogContinue e δ) = 1 - walnutsSoftAccept e δ := by
  have he0 : e ≠ 0 := he.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hratio : Real.exp (6 * (Real.log δ - Real.log e)) = (δ / e) ^ 6 := by
    have hsub : Real.log δ - Real.log e = Real.log (δ / e) := (Real.log_div hδ0 he0).symm
    have hmul : 6 * Real.log (δ / e) = Real.log ((δ / e) ^ 6) := by
      rw [Real.log_pow]
      ring
    rw [hsub, hmul, Real.exp_log (pow_pos (div_pos hδ he) 6)]
  have hpos1 : 0 < 1 + (δ / e) ^ 6 := by positivity
  have hpos2 : 0 < 1 + (e / δ) ^ 6 := by positivity
  unfold walnutsLogContinue
  rw [hratio, Real.exp_neg, Real.exp_log hpos1, one_sub_walnutsSoftAccept]
  have h1 : 1 + (δ / e) ^ 6 ≠ 0 := hpos1.ne'
  have h2 : 1 + (e / δ) ^ 6 ≠ 0 := hpos2.ne'
  field_simp [he0, hδ0, h1, h2]
  ring

/-! ## Section 2: Dyadic Level Selection PMF & Coarse-Only Reversal Ratio -/

/-- Probability of selecting dyadic halving level `k ∈ {0, ..., K}` with per-level acceptance
probabilities `a` on `0 .. K - 1` and deterministic fallback `1` at `k = K`. -/
def walnutsLevelProb (K : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k < K then a k else if k = K then 1 else 0) *
    ∏ j ∈ Finset.range k, (1 - a j)

theorem walnutsLevelProb_nonneg (K : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j < K, 0 ≤ a j ∧ a j ≤ 1) (k : ℕ) :
    0 ≤ walnutsLevelProb K a k := by
  unfold walnutsLevelProb
  by_cases hlt : k < K
  · simp only [hlt, ↓reduceIte]
    refine mul_nonneg (ha k hlt).1 (Finset.prod_nonneg fun j hj => ?_)
    have hjK : j < K := lt_trans (Finset.mem_range.mp hj) hlt
    linarith [(ha j hjK).2]
  · by_cases heq : k = K
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, one_mul]
      refine Finset.prod_nonneg fun j hj => ?_
      have hjK : j < k := Finset.mem_range.mp hj
      linarith [(ha j hjK).2]
    · simp [hlt, heq]

private lemma prefix_sum_add_tail (a : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, a k * ∏ j ∈ Finset.range k, (1 - a j)) +
      (∏ j ∈ Finset.range m, (1 - a j)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    calc
      (∑ k ∈ Finset.range m, a k * ∏ j ∈ Finset.range k, (1 - a j)) +
          a m * (∏ j ∈ Finset.range m, (1 - a j)) +
          (∏ j ∈ Finset.range m, (1 - a j)) * (1 - a m)
        = (∑ k ∈ Finset.range m, a k * ∏ j ∈ Finset.range k, (1 - a j)) +
            (∏ j ∈ Finset.range m, (1 - a j)) := by ring
      _ = 1 := ih

theorem walnutsLevelProb_sum_eq_one (K : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (K + 1), walnutsLevelProb K a k = 1 := by
  rw [Finset.sum_range_succ]
  have hinit :
      ∑ k ∈ Finset.range K, walnutsLevelProb K a k =
        ∑ k ∈ Finset.range K, a k * ∏ j ∈ Finset.range k, (1 - a j) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < K := Finset.mem_range.mp hk
    simp [walnutsLevelProb, hlt]
  have hlast : walnutsLevelProb K a K = ∏ j ∈ Finset.range K, (1 - a j) := by
    simp [walnutsLevelProb]
  rw [hinit, hlast]
  exact prefix_sum_add_tail a K

/-- Selected-level cancellation (`nuts.rs:4735-4832`): when the selected level `k` has symmetric
forward/reverse acceptance (`aRev k = aFwd k ≠ 0` for `k < K`, or fallback `1 = 1` at `k = K`),
`P_rev(k) / P_fwd(k)` depends exclusively on the `j < k` coarser continuation factors. -/
theorem walnutsLevelProb_coarse_ratio (K k : ℕ) (aFwd aRev : ℕ → ℝ)
    (hk : k ≤ K)
    (hsel : k < K → aRev k = aFwd k ∧ aFwd k ≠ 0)
    (_hcoarse : ∀ j < k, 1 - aFwd j ≠ 0) :
    walnutsLevelProb K aRev k / walnutsLevelProb K aFwd k =
      ∏ j ∈ Finset.range k, ((1 - aRev j) / (1 - aFwd j)) := by
  unfold walnutsLevelProb
  by_cases hlt : k < K
  · obtain ⟨heq, hne⟩ := hsel hlt
    simp only [hlt, ↓reduceIte, heq]
    rw [mul_div_mul_left _ _ hne, ← Finset.prod_div_distrib]
  · have hkeq : k = K := by omega
    subst hkeq
    simp only [lt_irrefl, ↓reduceIte, one_mul]
    rw [← Finset.prod_div_distrib]

/-- Macro-step fast path (`k = 0`): zero reverse coarse checks are needed because the ratio is `1`. -/
theorem walnutsLevelProb_zero_ratio (K : ℕ) (aFwd aRev : ℕ → ℝ)
    (hsel : 0 < K → aRev 0 = aFwd 0 ∧ aFwd 0 ≠ 0) :
    walnutsLevelProb K aRev 0 / walnutsLevelProb K aFwd 0 = 1 := by
  rw [walnutsLevelProb_coarse_ratio K 0 aFwd aRev (Nat.zero_le K) hsel
    (fun _ hj => (Nat.not_lt_zero _ hj).elim)]
  simp

/-! ## Section 3: Root-Relative Path Re-Rooting & Lazy Outer-Subtree Extension -/

/-- Probability factor for generating the labelled edge block `[a, b)` starting from root node `i`,
traversing edges `t < i` leftward (`rev t`) and edges `t ≥ i` rightward (`fwd t`). -/
def intervalRootedProb (fwd rev : ℕ → ℝ) (a b i : ℕ) : ℝ :=
  ∏ t ∈ Finset.Ico a b, if t < i then rev t else fwd t

/-- Single-edge re-rooting identity across edge `i ∈ [a, b)`. -/
theorem intervalRootedProb_step (fwd rev : ℕ → ℝ) {a b i : ℕ}
    (hai : a ≤ i) (hib : i < b) :
    intervalRootedProb fwd rev a b (i + 1) * fwd i =
      intervalRootedProb fwd rev a b i * rev i := by
  unfold intervalRootedProb
  have himem : i ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hai, hib⟩
  rw [← Finset.mul_prod_erase (Finset.Ico a b) _ himem,
    ← Finset.mul_prod_erase (Finset.Ico a b) _ himem]
  have hrest :
      ∏ t ∈ (Finset.Ico a b).erase i, (if t < i + 1 then rev t else fwd t) =
        ∏ t ∈ (Finset.Ico a b).erase i, (if t < i then rev t else fwd t) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    have hne : t ≠ i := (Finset.mem_erase.mp ht).1
    have hiff : (t < i + 1) ↔ (t < i) := by omega
    simp [hiff]
  have hlt1 : i < i + 1 := Nat.lt_succ_self i
  have hlt0 : ¬ (i < i) := lt_irrefl i
  simp only [hlt1, hlt0, ↓reduceIte, hrest]
  ring

private lemma intervalRootedProb_split_right (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hib : i ≤ b) :
    intervalRootedProb fwd rev a c i =
      intervalRootedProb fwd rev a b i * (∏ t ∈ Finset.Ico b c, fwd t) := by
  unfold intervalRootedProb
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have hbt : b ≤ t := (Finset.mem_Ico.mp ht).1
  have hnot : ¬ (t < i) := by omega
  simp [hnot]

private lemma intervalRootedProb_split_left (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hbi : b ≤ i) :
    intervalRootedProb fwd rev a c i =
      (∏ t ∈ Finset.Ico a b, rev t) * intervalRootedProb fwd rev b c i := by
  unfold intervalRootedProb
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have htb : t < b := (Finset.mem_Ico.mp ht).2
  have hlt : t < i := lt_of_lt_of_le htb hbi
  simp [hlt]

/-- Extending an orbit on the right (`[a, b)` to `[a, c)`) multiplies every existing node `i ≤ b`
and the initial root `s ≤ b` by the same factor `∏_{t ∈ [b, c)} fwd t`, leaving all root-relative
weights `P(B | i) / P(B | s)` invariant without rescaling earlier subtrees (`nuts.rs:4969-5035`). -/
theorem intervalRootedProb_extend_right_rel_root (fwd rev : ℕ → ℝ) {a b c i s : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hib : i ≤ b) (hsb : s ≤ b) :
    intervalRootedProb fwd rev a c i * intervalRootedProb fwd rev a b s =
      intervalRootedProb fwd rev a b i * intervalRootedProb fwd rev a c s := by
  rw [intervalRootedProb_split_right fwd rev hab hbc hib,
    intervalRootedProb_split_right fwd rev hab hbc hsb]
  ring

/-- Extending an orbit on the left (`[b, c)` to `[a, c)`) multiplies every existing node `i ≥ b`
and the initial root `s ≥ b` by the same factor `∏_{t ∈ [a, b)} rev t`, leaving all root-relative
weights `P(B | i) / P(B | s)` invariant without rescaling earlier subtrees. -/
theorem intervalRootedProb_extend_left_rel_root (fwd rev : ℕ → ℝ) {a b c i s : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hbi : b ≤ i) (hbs : b ≤ s) :
    intervalRootedProb fwd rev a c i * intervalRootedProb fwd rev b c s =
      intervalRootedProb fwd rev b c i * intervalRootedProb fwd rev a c s := by
  rw [intervalRootedProb_split_left fwd rev hab hbc hbi,
    intervalRootedProb_split_left fwd rev hab hbc hbs]
  ring

/-- Outward right step (`dir > 0`): advancing the right boundary from `b` to `b + 1` updates the
boundary root-relative path ratio by `rev b / fwd b` (`log_path_plus = start_log_path + log_ratio`). -/
theorem intervalRootedProb_outward_right_step (fwd rev : ℕ → ℝ) {a b s : ℕ}
    (hab : a ≤ b) (hsb : s ≤ b)
    (hfwd : fwd b ≠ 0) (hs : intervalRootedProb fwd rev a b s ≠ 0) :
    intervalRootedProb fwd rev a (b + 1) (b + 1) / intervalRootedProb fwd rev a (b + 1) s =
      (intervalRootedProb fwd rev a b b / intervalRootedProb fwd rev a b s) * (rev b / fwd b) := by
  have hb1 : b ≤ b + 1 := Nat.le_succ b
  have hden :
      intervalRootedProb fwd rev a (b + 1) s =
        intervalRootedProb fwd rev a b s * fwd b := by
    rw [intervalRootedProb_split_right fwd rev hab hb1 hsb, Nat.Ico_succ_singleton,
      Finset.prod_singleton]
  have hnum :
      intervalRootedProb fwd rev a (b + 1) (b + 1) =
        intervalRootedProb fwd rev a b b * rev b := by
    unfold intervalRootedProb
    rw [← Finset.prod_Ico_consecutive _ hab hb1, Nat.Ico_succ_singleton, Finset.prod_singleton]
    have hltb : b < b + 1 := Nat.lt_succ_self b
    simp only [hltb, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    have htb : t < b := (Finset.mem_Ico.mp ht).2
    have htb1 : t < b + 1 := Nat.lt_succ_of_lt htb
    simp [htb, htb1]
  rw [hnum, hden]
  have hden0 : intervalRootedProb fwd rev a b s * fwd b ≠ 0 := mul_ne_zero hs hfwd
  field_simp [hs, hfwd, hden0]

/-- Outward left step (`dir < 0`): advancing the left boundary from `a + 1` to `a` updates the
boundary root-relative path ratio by `fwd a / rev a` (`log_path_minus = start_log_path + log_ratio`,
where `rev a` is the leftward forward-in-step probability and `fwd a` is its rightward reverse). -/
theorem intervalRootedProb_outward_left_step (fwd rev : ℕ → ℝ) {a c s : ℕ}
    (hac : a + 1 ≤ c) (has : a + 1 ≤ s)
    (hrev : rev a ≠ 0) (hs : intervalRootedProb fwd rev (a + 1) c s ≠ 0) :
    intervalRootedProb fwd rev a c a / intervalRootedProb fwd rev a c s =
      (intervalRootedProb fwd rev (a + 1) c (a + 1) / intervalRootedProb fwd rev (a + 1) c s) *
        (fwd a / rev a) := by
  have ha1 : a ≤ a + 1 := Nat.le_succ a
  have hden :
      intervalRootedProb fwd rev a c s =
        rev a * intervalRootedProb fwd rev (a + 1) c s := by
    rw [intervalRootedProb_split_left fwd rev ha1 hac has, Nat.Ico_succ_singleton,
      Finset.prod_singleton]
  have hnum :
      intervalRootedProb fwd rev a c a =
        fwd a * intervalRootedProb fwd rev (a + 1) c (a + 1) := by
    unfold intervalRootedProb
    rw [← Finset.prod_Ico_consecutive _ ha1 hac, Nat.Ico_succ_singleton, Finset.prod_singleton]
    have hnot : ¬ (a < a) := lt_irrefl a
    simp only [hnot, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    have hat : a + 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have hna : ¬ (t < a) := by omega
    have hna1 : ¬ (t < a + 1) := by omega
    simp [hna, hna1]
  rw [hnum, hden]
  have hden0 : rev a * intervalRootedProb fwd rev (a + 1) c s ≠ 0 := mul_ne_zero hrev hs
  field_simp [hs, hrev, hden0]

/-- Pairwise biased-progressive Boltzmann flux symmetry on a merged labelled orbit:
with unnormalized node weights `w k = exp(-H k) * intervalRootedProb fwd rev a c k` and positive
half-tree weight sums `wOld` and `wNew`, the cross-half-tree transition flux between `s` (in the
old half-tree) and `i` (in the new half-tree) is symmetric in `(s, i)`. -/
theorem biasedProgressive_labelled_flux_sym
    (H fwd rev : ℕ → ℝ) (a c s i : ℕ) {wOld wNew : ℝ}
    (hOld : 0 < wOld) (hNew : 0 < wNew) :
    let w := fun k => Real.exp (-H k) * intervalRootedProb fwd rev a c k
    w s * (min 1 (wNew / wOld) * (w i / wNew)) =
      w i * (min 1 (wOld / wNew) * (w s / wOld)) := by
  intro w
  have hmin :
      wOld * min 1 (wNew / wOld) = wNew * min 1 (wOld / wNew) := by
    rw [mul_min_of_nonneg _ _ hOld.le, mul_min_of_nonneg _ _ hNew.le,
      mul_one, mul_one, mul_div_cancel₀ _ hOld.ne', mul_div_cancel₀ _ hNew.ne', min_comm]
  have hOld0 : wOld ≠ 0 := hOld.ne'
  have hNew0 : wNew ≠ 0 := hNew.ne'
  calc
    w s * (min 1 (wNew / wOld) * (w i / wNew))
      = (w s * w i) * (wOld * min 1 (wNew / wOld)) / (wOld * wNew) := by
          field_simp [hOld0, hNew0]
    _ = (w s * w i) * (wNew * min 1 (wOld / wNew)) / (wOld * wNew) := by rw [hmin]
    _ = w i * (min 1 (wOld / wNew) * (w s / wOld)) := by
          field_simp [hOld0, hNew0]

/-! ## Section 4: Deterministic WALNUTS Hysteresis Rejection vs Randomized Reversibility -/

/-- Curvature-step hysteresis witness: when a coarse forward trial lands in stiffer curvature
(`eFwd = 1 > δ = 3/4`) so level `0` refines, while the coarse reverse trial from the stiffer
endpoint has smaller error (`eBwd = 1/2 ≤ δ = 3/4`), deterministic threshold WALNUTS rejects the
reverse check (`¬ (eFwd ≤ δ) ∧ eBwd ≤ δ`), whereas randomized sixth-power WALNUTS assigns strictly
positive continuation and acceptance probabilities in both directions. -/
theorem deterministic_vs_randomized_hysteresis_witness :
    let eFwd : ℝ := 1
    let eBwd : ℝ := 1 / 2
    let δ : ℝ := 3 / 4
    (¬ (eFwd ≤ δ) ∧ eBwd ≤ δ) ∧
      0 < 1 - walnutsSoftAccept eFwd δ ∧
      0 < 1 - walnutsSoftAccept eBwd δ ∧
      0 < walnutsSoftAccept eFwd δ ∧
      0 < walnutsSoftAccept eBwd δ := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, walnutsSoftAccept_pos _ _, walnutsSoftAccept_pos _ _⟩
  · exact one_sub_walnutsSoftAccept_pos (by norm_num) (by norm_num)
  · exact one_sub_walnutsSoftAccept_pos (by norm_num) (by norm_num)

/-! ## Section 5: Planar Fold Hysteresis & Concave-Quadratic Slice Bound (`plan.rs`) -/

/-- Exact mirror of `plan.rs::fold_inside_step`. -/
def foldInsideStep (inside belowLow aboveHigh : Bool) : Bool :=
  if belowLow then false else if !inside && aboveHigh then true else inside

/-- Exact mirror of `plan.rs::fold_peaks_step`. -/
def foldPeaksStep (peaks : ℕ) (inside belowLow aboveHigh : Bool) : ℕ :=
  if !belowLow && !inside && aboveHigh then peaks + 1 else peaks

/-- Run the planar fold hysteresis state machine across a list of `(belowLow, aboveHigh)` samples. -/
def foldScan : List (Bool × Bool) → ℕ × Bool → ℕ × Bool
  | [], st => st
  | (lo, hi) :: rest, (peaks, inside) =>
      foldScan rest (foldPeaksStep peaks inside lo hi, foldInsideStep inside lo hi)

/-- Hysteresis deadband stability: once inside a high-density ridge (`inside = true`), arbitrary
fluctuations across the upper threshold `anchor - 3` never split the contour into extra peaks so
long as the slice stays above the deep-trough reset `anchor - 6` (`belowLow = false`). -/
theorem foldScan_deadband_no_split (samples : List (Bool × Bool))
    (hnoTrough : ∀ p ∈ samples, p.1 = false) (peaks : ℕ) :
    foldScan samples (peaks, true) = (peaks, true) := by
  induction samples generalizing peaks with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    have hlo : lo = false := hnoTrough (lo, hi) (by simp)
    subst hlo
    have htail : ∀ p ∈ tl, p.1 = false := fun p hp => hnoTrough p (by simp [hp])
    simpa [foldScan, foldPeaksStep, foldInsideStep] using ih htail peaks

/-- Superlevel convexity along any 1-D slice of a concave quadratic log-density
`lp(t) = c - a (t - t₀)^2` (`a ≥ 0`): if two points `t₁ ≤ t₂` lie above threshold `θ`, every
intermediate point `t ∈ [t₁, t₂]` also satisfies `θ ≤ lp(t)`, so no interior trough can occur. -/
theorem quadratic_slice_superlevel_convex {c a t₀ θ t₁ t₂ t : ℝ}
    (ha : 0 ≤ a) (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (hlp1 : θ ≤ c - a * (t₁ - t₀) ^ 2) (hlp2 : θ ≤ c - a * (t₂ - t₀) ^ 2) :
    θ ≤ c - a * (t - t₀) ^ 2 := by
  have hsq : (t - t₀) ^ 2 ≤ max ((t₁ - t₀) ^ 2) ((t₂ - t₀) ^ 2) := by
    have habs : |t - t₀| ≤ max |t₁ - t₀| |t₂ - t₀| := by
      rw [abs_le]
      constructor
      · have hleft : -(max |t₁ - t₀| |t₂ - t₀|) ≤ -|t₁ - t₀| :=
          neg_le_neg (le_max_left _ _)
        have h1abs : -|t₁ - t₀| ≤ t₁ - t₀ := neg_abs_le (t₁ - t₀)
        linarith
      · exact le_trans (by linarith : t - t₀ ≤ t₂ - t₀)
          (le_trans (le_abs_self (t₂ - t₀)) (le_max_right _ _))
    have h0 : 0 ≤ |t - t₀| := abs_nonneg _
    have hpow : |t - t₀| ^ 2 ≤ (max |t₁ - t₀| |t₂ - t₀|) ^ 2 :=
      pow_le_pow_left₀ h0 habs 2
    rw [sq_abs] at hpow
    rcases max_choice |t₁ - t₀| |t₂ - t₀| with hmax | hmax
    · rw [hmax, sq_abs] at hpow
      exact le_trans hpow (le_max_left _ _)
    · rw [hmax, sq_abs] at hpow
      exact le_trans hpow (le_max_right _ _)
  rcases max_choice ((t₁ - t₀) ^ 2) ((t₂ - t₀) ^ 2) with hm | hm
  · rw [hm] at hsq
    have hmul : a * (t - t₀) ^ 2 ≤ a * (t₁ - t₀) ^ 2 := mul_le_mul_of_nonneg_left hsq ha
    linarith
  · rw [hm] at hsq
    have hmul : a * (t - t₀) ^ 2 ≤ a * (t₂ - t₀) ^ 2 := mul_le_mul_of_nonneg_left hsq ha
    linarith

/-- Anti-vacuity witness for 3-crossing folded-ridge detection: five alternating high-trough
observations `(false, true), (true, false), (false, true), (true, false), (false, true)` reach
exact peak count `3` (`peaks == 3` in `repeated_planar_folds`). -/
theorem foldScan_three_crossings_witness :
    (foldScan
      [(false, true), (true, false), (false, true), (true, false), (false, true)]
      (0, false)).1 = 3 := by
  decide

end Cascade.RandomizedWalnuts
