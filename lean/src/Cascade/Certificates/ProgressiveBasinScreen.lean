import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Progressive Basin Screening & Unimodal Warmup Allocation

Formalizes the mathematical guarantees behind two-stage progressive basin
screening (`numenomics-cascade/src/cascade/v06/basin_explorers.rs`) and unimodal
warmup restoration (`numenomics-cascade/src/cascade/v06/adaptive_walnuts.rs`):

1. **Non-discovery probability & Good-Turing bound honesty:**
   - For any unseen basin with per-start discovery probability `p ∈ [0, 1]`,
     the miss probability `(1 - p) ^ k` is antitone in the realized explorer
     count `k`. Reporting at the realized count `k_actual` satisfies the exact
     non-discovery inequality `(1 - p) ^ k_actual ≤ α` without overclaiming
     `k_full` confidence when only `k_screen` explorers ran.
   - The Good-Turing upper bound `(s + 1) / (k + 1)` is antitone in `k`, so
     plugging in `k_full` when only `k_screen < k_full` ran strictly understates
     the bound.
   - Under any finite basin-hitting distribution `q` (`0 ≤ q b`, `∑ b, q b = 1`)
     and any `k ≥ 2`, the joint probability that all `k` independent Stage-A
     dispersed starts land in the same basin AND an independent next start lands
     in a different basin is bounded above by `1 / (k + 1) = goodTuringBound 0 k`.

2. **Monotone escalation safety:**
   - Whenever Phase-0 scout already found at least 2 converged surviving modes
     (`nConvUnpruned ≥ 2`) OR Stage-A screening leaves at least 2 surviving
     basins (`stageASurviving ≥ 2`), the screen escalates unconditionally to
     the full explorer fleet (`k_actual = k_full`), preserving identical
     multimodal coverage to baseline.
   - Early stop (`k_actual = k_screen`) occurs if and only if
     `nConvUnpruned ≤ 1 ∧ stageASurviving ≤ 1`.
   - Unconditionally, the realized non-discovery probability `(1 - p) ^ k_actual`
     is at most `(1 - p) ^ k_screen` and equals `(1 - p) ^ k_full` whenever
     escalated.

3. **Warmup allocation monotonicity:**
   - Extra multimodal warmup (`wMulti ≥ wStd`) is allocated if and only if
     basin exploration ran and either failed to decide or left at least 2
     surviving basins (`nSurviving ≥ 2`).
   - Whenever exploration decided on at most 1 surviving basin, standard
     unimodal warmup (`wStd`) and smooth early-warmup exit eligibility are
     restored while preserving extra warmup for multimodal runs.
-/

namespace Cascade.Certificates.ProgressiveBasinScreen

open scoped BigOperators

/-! ## 1. Non-discovery probability and Good-Turing honesty -/

/-- Exact probability that `k` independent dispersed starts all miss an unseen
basin whose per-start discovery probability is `p`. -/
def missProb (p : ℝ) (k : ℕ) : ℝ :=
  (1 - p) ^ k

/-- Good-Turing upper bound `(singletons + 1) / (k + 1)` reported after `k`
independent dispersed starts. -/
noncomputable def goodTuringBound (singletons k : ℕ) : ℝ :=
  ((singletons : ℝ) + 1) / ((k : ℝ) + 1)

theorem missProb_nonneg {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ missProb p k := by
  unfold missProb
  exact pow_nonneg (sub_nonneg.mpr hp1) k

theorem missProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    missProb p k ≤ 1 := by
  unfold missProb
  exact pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)

/-- More independent explorers monotonically reduce miss probability. -/
theorem missProb_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    missProb p k₂ ≤ missProb p k₁ := by
  unfold missProb
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) hk

/-- For any non-degenerate unseen basin (`0 < p < 1`), reporting the miss
probability at `k_full` when only `k_screen < k_full` explorers ran strictly
understates the true miss probability. -/
theorem missProb_strict_overclaim {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    missProb p k₂ < missProb p k₁ := by
  unfold missProb
  exact pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hp1) (by linarith) hk

/-- Exact non-discovery certificate at the realized explorer count `k_actual`:
if `(1 - p) ^ k_actual ≤ α`, then the exact bound holds at `k_actual` and at
every larger explorer count `k_full ≥ k_actual`. -/
theorem missProb_cert_honest {p α : ℝ} {k_actual : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hcert : missProb p k_actual ≤ α) :
    (1 - p) ^ k_actual ≤ α ∧
      ∀ k_full, k_actual ≤ k_full → missProb p k_full ≤ α := by
  exact ⟨hcert, fun k_full hk => (missProb_antitone hp0 hp1 hk).trans hcert⟩

/-- Good-Turing bound lies in `(0, 1]` whenever `singletons ≤ k`. -/
theorem goodTuringBound_mem_Ioc {s k : ℕ} (hsk : s ≤ k) :
    0 < goodTuringBound s k ∧ goodTuringBound s k ≤ 1 := by
  unfold goodTuringBound
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
  exact_mod_cast Nat.add_le_add_right hsk 1

/-- Good-Turing bound is antitone in the realized explorer count `k`: evaluating
at `k_actual = k_screen ≤ k_full` never understates the unseen-basin risk. -/
theorem goodTuringBound_antitone (s : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    goodTuringBound s k₂ ≤ goodTuringBound s k₁ := by
  unfold goodTuringBound
  have hnum : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact div_le_div_of_nonneg_left hnum hk1 hle

/-- Plugging `k_full` into Good-Turing when only `k_screen < k_full` explorers
actually ran strictly understates the reported upper bound. -/
theorem goodTuringBound_strict_overclaim (s : ℕ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    goodTuringBound s k₂ < goodTuringBound s k₁ := by
  unfold goodTuringBound
  have hnum : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hlt : (k₁ : ℝ) + 1 < (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hk 1
  exact div_lt_div_of_pos_left hnum hk1 hlt

/-- Elementary inequality: for any `x ∈ [0, 1]` and `k : ℕ`,
`(k + 1) * x ^ k * (1 - x) ≤ 1`. -/
theorem bernoulli_screen_term_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1) * x ^ k * (1 - x) ≤ 1 := by
  have hsum : ((k : ℝ) + 1) * x ^ k ≤ ∑ j ∈ Finset.range (k + 1), x ^ j := by
    calc
      ((k : ℝ) + 1) * x ^ k
          = ∑ _j ∈ Finset.range (k + 1), x ^ k := by
              simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ j ∈ Finset.range (k + 1), x ^ j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact pow_le_pow_of_le_one hx0 hx1 hjle
  have hgeom : (∑ j ∈ Finset.range (k + 1), x ^ j) * (1 - x) = 1 - x ^ (k + 1) := by
    have h := geom_sum_mul_neg x (k + 1)
    linarith
  have h1 : ((k : ℝ) + 1) * x ^ k * (1 - x) ≤ 1 - x ^ (k + 1) := by
    calc
      ((k : ℝ) + 1) * x ^ k * (1 - x)
          ≤ (∑ j ∈ Finset.range (k + 1), x ^ j) * (1 - x) :=
            mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hx1)
      _ = 1 - x ^ (k + 1) := hgeom
  have hpow : 0 ≤ x ^ (k + 1) := pow_nonneg hx0 (k + 1)
  linarith

/-- For any finite basin-hitting distribution `q` (`0 ≤ q b`, `∑ b, q b = 1`)
and any Stage-A explorer count `k ≥ 2`, the joint probability that all `k`
independent Stage-A dispersed starts land in the same basin AND an independent
next start lands in a different basin is at most `goodTuringBound 0 k = 1 / (k + 1)`.

The hypothesis `2 ≤ k` is tight: for `k = 1` a lone start is itself a
singleton (`goodTuringBound 1 1 = 1`), and for uniform `q` on 3 basins
`∑ b, q b * (1 - q b) = 2/3 > 1/2 = goodTuringBound 0 1`. -/
theorem stageA_unanimous_miss_le_goodTuring {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ b, (q b) ^ k * (1 - q b) ≤ goodTuringBound 0 k := by
  unfold goodTuringBound
  simp only [Nat.cast_zero, zero_add]
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hden, Finset.sum_mul]
  -- Map `(b, i, c)` with `c ≠ b` to the `(k + 1)`-tuple equal to `b` everywhere except `i ↦ c`.
  let f : ι × Fin (k + 1) × ι → (Fin (k + 1) → ι) :=
    fun p => Function.update (fun _ => p.1) p.2.1 p.2.2
  let dom : Finset (ι × Fin (k + 1) × ι) :=
    Finset.univ.filter fun p => p.2.2 ≠ p.1
  have hinj : Set.InjOn f dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hne1 : p₁.2.2 ≠ p₁.1 := (Finset.mem_filter.mp hp₁).2
    have hne2 : p₂.2.2 ≠ p₂.1 := (Finset.mem_filter.mp hp₂).2
    -- Since `k + 1 ≥ 3`, there is a third index `j` distinct from `p₁.2.1` and `p₂.2.1`.
    have hex : ∃ j : Fin (k + 1), j ≠ p₁.2.1 ∧ j ≠ p₂.2.1 := by
      have hcard : ({p₁.2.1, p₂.2.1} : Finset (Fin (k + 1))).card <
          (Finset.univ : Finset (Fin (k + 1))).card := by
        calc
          ({p₁.2.1, p₂.2.1} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
          _ < k + 1 := by omega
          _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    obtain ⟨j, hj1, hj2⟩ := hex
    have hb : p₁.1 = p₂.1 := by
      have h1 : f p₁ j = p₁.1 := Function.update_of_ne hj1 _ _
      have h2 : f p₂ j = p₂.1 := Function.update_of_ne hj2 _ _
      rw [← h1, heq, h2]
    have hi : p₁.2.1 = p₂.2.1 := by
      by_contra hne_i
      have h1 : f p₁ p₁.2.1 = p₁.2.2 := Function.update_self _ _ _
      have h2 : f p₂ p₁.2.1 = p₂.1 := Function.update_of_ne hne_i _ _
      exact hne1 (by rw [← h1, heq, h2, hb])
    have hc : p₁.2.2 = p₂.2.2 := by
      have h1 : f p₁ p₁.2.1 = p₁.2.2 := Function.update_self _ _ _
      have h2 : f p₂ p₁.2.1 = p₂.2.2 := by rw [hi]; exact Function.update_self _ _ _
      rw [← h1, heq, h2]
    rcases p₁ with ⟨b₁, i₁, c₁⟩
    rcases p₂ with ⟨b₂, i₂, c₂⟩
    simp only at hb hi hc
    subst hb; subst hi; subst hc; rfl
  -- Weight of each tuple in the image.
  have hprod : ∀ p : ι × Fin (k + 1) × ι,
      ∏ j : Fin (k + 1), q (f p j) = (q p.1) ^ k * q p.2.2 := by
    intro p
    rw [← Finset.mul_prod_erase Finset.univ (fun j => q (f p j)) (Finset.mem_univ p.2.1)]
    have hself : f p p.2.1 = p.2.2 := Function.update_self _ _ _
    have herase : ∏ j ∈ Finset.univ.erase p.2.1, q (f p j) = (q p.1) ^ k := by
      calc
        ∏ j ∈ Finset.univ.erase p.2.1, q (f p j)
            = ∏ _j ∈ Finset.univ.erase p.2.1, q p.1 := by
                refine Finset.prod_congr rfl fun j hj => ?_
                simp only [f, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        _ = (q p.1) ^ (Finset.univ.erase p.2.1).card := Finset.prod_const _
        _ = (q p.1) ^ k := by simp
    rw [hself, herase, mul_comm]
  -- Evaluate the sum over `dom` and bound it by the full product sum `= 1`.
  have hdom_eq :
      ∑ p ∈ dom, ∏ j : Fin (k + 1), q (f p j) =
        ∑ b : ι, (q b) ^ k * (1 - q b) * ((k : ℝ) + 1) := by
    have h1 : ∑ p ∈ dom, ∏ j : Fin (k + 1), q (f p j) =
        ∑ b : ι, ∑ i : Fin (k + 1), ∑ c ∈ Finset.univ.erase b, (q b) ^ k * q c := by
      trans ∑ p : ι × Fin (k + 1) × ι, if p.2.2 ≠ p.1 then (q p.1) ^ k * q p.2.2 else 0
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp [hprod]
      · simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext c
        simp [Finset.mem_erase]
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcb : ∑ c ∈ Finset.univ.erase b, q c = 1 - q b := by
      have hadd := Finset.add_sum_erase Finset.univ q (Finset.mem_univ b)
      linarith
    simp only [← Finset.mul_sum, hcb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hle_all :
      ∑ p ∈ dom, ∏ j : Fin (k + 1), q (f p j) ≤
        ∑ w : Fin (k + 1) → ι, ∏ j : Fin (k + 1), q (w j) := by
    rw [← Finset.sum_image (f := fun w : Fin (k + 1) → ι => ∏ j, q (w j))
      (fun p₁ hp₁ p₂ hp₂ heq => hinj hp₁ hp₂ heq)]
    exact Finset.sum_le_univ_sum_of_nonneg fun w => Finset.prod_nonneg fun j _ => hq0 (w j)
  have hall : ∑ w : Fin (k + 1) → ι, ∏ j : Fin (k + 1), q (w j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (k + 1)) (b : ι) => q b)]
    simp [hsum]
  linarith

/-! ## 2. Monotone escalation safety -/

/-- Whether the progressive basin screen escalates to the full explorer fleet.
Escalates unconditionally whenever Phase-0 scout already found `≥ 2` converged
unpruned modes OR Stage-A screening leaves `≥ 2` surviving basins. -/
def escalatesToFull (nConvUnpruned stageASurviving : ℕ) : Bool :=
  decide (2 ≤ nConvUnpruned ∨ 2 ≤ stageASurviving)

/-- Realized number of independent dispersed explorers run by the two-stage
screen, given Stage-A count `k_screen` and full count `k_full`. -/
def realizedDispersed (k_screen k_full nConvUnpruned stageASurviving : ℕ) : ℕ :=
  if escalatesToFull nConvUnpruned stageASurviving then k_full else k_screen

theorem escalatesToFull_eq_true_iff (nConvUnpruned stageASurviving : ℕ) :
    escalatesToFull nConvUnpruned stageASurviving = true ↔
      2 ≤ nConvUnpruned ∨ 2 ≤ stageASurviving := by
  simp [escalatesToFull]

/-- If Phase-0 scout already found `≥ 2` converged surviving modes, the screen
escalates unconditionally to the full explorer fleet (`k_full`). -/
theorem realizedDispersed_eq_full_of_scout (k_screen k_full nConvUnpruned stageASurviving : ℕ)
    (h : 2 ≤ nConvUnpruned) :
    realizedDispersed k_screen k_full nConvUnpruned stageASurviving = k_full := by
  simp [realizedDispersed, escalatesToFull, h]

/-- If Stage-A screening leaves `≥ 2` surviving basins, the screen escalates
unconditionally to the full explorer fleet (`k_full`). -/
theorem realizedDispersed_eq_full_of_stageA (k_screen k_full nConvUnpruned stageASurviving : ℕ)
    (h : 2 ≤ stageASurviving) :
    realizedDispersed k_screen k_full nConvUnpruned stageASurviving = k_full := by
  simp [realizedDispersed, escalatesToFull, h]

/-- Early stop occurs if and only if both scout and Stage A leave at most one
surviving mode. -/
theorem earlyStop_iff (nConvUnpruned stageASurviving : ℕ) :
    escalatesToFull nConvUnpruned stageASurviving = false ↔
      nConvUnpruned ≤ 1 ∧ stageASurviving ≤ 1 := by
  simp only [escalatesToFull, decide_eq_false_iff_not, not_or, not_le]
  omega

/-- Monotonicity of escalation: more scouted modes or more Stage-A surviving
basins can only preserve or trigger escalation to `k_full`. -/
theorem realizedDispersed_mono {k_screen k_full : ℕ} (hk : k_screen ≤ k_full)
    {c₁ c₂ s₁ s₂ : ℕ} (hc : c₁ ≤ c₂) (hs : s₁ ≤ s₂) :
    realizedDispersed k_screen k_full c₁ s₁ ≤ realizedDispersed k_screen k_full c₂ s₂ := by
  unfold realizedDispersed escalatesToFull
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    simp only [decide_eq_true_eq] at h1
    simp only [decide_eq_true_eq, not_or, not_le] at h2
    omega
  · exact hk
  · exact le_rfl

/-- Realized explorer count always lies in `[k_screen, k_full]`. -/
theorem realizedDispersed_bounds {k_screen k_full : ℕ} (hk : k_screen ≤ k_full)
    (c s : ℕ) :
    k_screen ≤ realizedDispersed k_screen k_full c s ∧
      realizedDispersed k_screen k_full c s ≤ k_full := by
  unfold realizedDispersed
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- Unconditionally, the non-discovery probability of the two-stage screen is at
most `(1 - p) ^ k_screen`, and equals `(1 - p) ^ k_full` whenever escalated. -/
theorem twoStage_missProb_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k_screen k_full : ℕ} (hk : k_screen ≤ k_full) (c s : ℕ) :
    missProb p k_full ≤ missProb p (realizedDispersed k_screen k_full c s) ∧
      missProb p (realizedDispersed k_screen k_full c s) ≤ missProb p k_screen := by
  have hb := realizedDispersed_bounds hk c s
  exact ⟨missProb_antitone hp0 hp1 hb.2, missProb_antitone hp0 hp1 hb.1⟩

/-! ## 3. Warmup allocation monotonicity -/

/-- Whether adaptive warmup allocates the extra multimodal warmup budget and
suppresses smooth early-warmup exit. -/
def multiBasinWarmup (explorerRan decided : Bool) (nSurviving : ℕ) : Bool :=
  explorerRan && (!decided || decide (2 ≤ nSurviving))

/-- Uncapped warmup transitions selected from standard unimodal warmup `wStd`
and extra multimodal warmup `wMulti`. -/
def warmupSteps (wStd wMulti : ℕ) (explorerRan decided : Bool) (nSurviving : ℕ) : ℕ :=
  if multiBasinWarmup explorerRan decided nSurviving then wMulti else wStd

/-- Smooth early-warmup exit eligibility when all other smoothness conditions
(`otherGates`) hold. -/
def earlyExitEligible (otherGates explorerRan decided : Bool) (nSurviving : ℕ) : Bool :=
  otherGates && !multiBasinWarmup explorerRan decided nSurviving

/-- Warmup allocation is monotone in the number of surviving basins whenever
`wStd ≤ wMulti`. -/
theorem warmupSteps_mono {wStd wMulti : ℕ} (hw : wStd ≤ wMulti)
    (explorerRan decided : Bool) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    warmupSteps wStd wMulti explorerRan decided b₁ ≤
      warmupSteps wStd wMulti explorerRan decided b₂ := by
  unfold warmupSteps multiBasinWarmup
  cases explorerRan <;> cases decided <;> simp only [Bool.false_and, Bool.true_and,
    Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      simp only [decide_eq_true_eq] at h1 h2
      omega
    · exact hw
    · exact le_rfl

/-- When basin exploration decides cleanly on at most 1 surviving basin,
standard unimodal warmup (`wStd`) is preserved with zero inflation. -/
theorem warmupSteps_unimodal_decided (wStd wMulti : ℕ) (explorerRan : Bool)
    {nSurviving : ℕ} (h : nSurviving ≤ 1) :
    warmupSteps wStd wMulti explorerRan true nSurviving = wStd := by
  have hnot : ¬ (2 ≤ nSurviving) := by omega
  cases explorerRan <;> simp [warmupSteps, multiBasinWarmup, hnot]

/-- When basin exploration ran and left at least 2 surviving basins, extra
multimodal warmup (`wMulti`) is unconditionally preserved. -/
theorem warmupSteps_multimodal (wStd wMulti : ℕ) (decided : Bool)
    {nSurviving : ℕ} (h : 2 ≤ nSurviving) :
    warmupSteps wStd wMulti true decided nSurviving = wMulti := by
  cases decided <;> simp [warmupSteps, multiBasinWarmup, h]

/-- Smooth early-warmup exit is restored when exploration decides on at most 1
surviving basin, and stays disabled whenever `≥ 2` surviving basins remain. -/
theorem earlyExitEligible_iff_unimodal (otherGates : Bool) {nSurviving : ℕ} :
    (nSurviving ≤ 1 →
      earlyExitEligible otherGates true true nSurviving = otherGates) ∧
    (2 ≤ nSurviving →
      earlyExitEligible otherGates true true nSurviving = false) := by
  constructor
  · intro h
    have hnot : ¬ (2 ≤ nSurviving) := by omega
    simp [earlyExitEligible, multiBasinWarmup, hnot]
  · intro h
    simp [earlyExitEligible, multiBasinWarmup, h]

/-- Three-tier uncapped warmup allocation matching `adaptive_walnuts.rs`:
- `wMulti` (`768`) when exploration ran and either did not decide or left `≥ 2` surviving basins,
- `wExplored` (`512`) when exploration decided cleanly on `≤ 1` surviving basin (pre-equilibrated),
- `wStd` (`640`) for cold unimodal starts with no basin exploration. -/
def warmupSteps3 (wExplored wStd wMulti : ℕ) (explorerRan decided : Bool) (nSurviving : ℕ) : ℕ :=
  if multiBasinWarmup explorerRan decided nSurviving then wMulti
  else if explorerRan && decided then wExplored
  else wStd

theorem warmupSteps3_mono {wExplored wStd wMulti : ℕ} (he : wExplored ≤ wMulti)
    (explorerRan decided : Bool) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    warmupSteps3 wExplored wStd wMulti explorerRan decided b₁ ≤
      warmupSteps3 wExplored wStd wMulti explorerRan decided b₂ := by
  unfold warmupSteps3 multiBasinWarmup
  cases explorerRan <;> cases decided <;> simp only [Bool.false_and, Bool.true_and,
    Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      simp only [decide_eq_true_eq] at h1 h2
      omega
    · exact he
    · exact le_rfl

theorem warmupSteps3_unimodal_decided (wExplored wStd wMulti : ℕ)
    {nSurviving : ℕ} (h : nSurviving ≤ 1) :
    warmupSteps3 wExplored wStd wMulti true true nSurviving = wExplored := by
  have hnot : ¬ (2 ≤ nSurviving) := by omega
  simp [warmupSteps3, multiBasinWarmup, hnot]

theorem warmupSteps3_multimodal (wExplored wStd wMulti : ℕ) (decided : Bool)
    {nSurviving : ℕ} (h : 2 ≤ nSurviving) :
    warmupSteps3 wExplored wStd wMulti true decided nSurviving = wMulti := by
  cases decided <;> simp [warmupSteps3, multiBasinWarmup, h]

theorem warmupSteps3_cold (wExplored wStd wMulti : ℕ) (decided : Bool) (nSurviving : ℕ) :
    warmupSteps3 wExplored wStd wMulti false decided nSurviving = wStd := by
  simp [warmupSteps3, multiBasinWarmup]

end Cascade.Certificates.ProgressiveBasinScreen
