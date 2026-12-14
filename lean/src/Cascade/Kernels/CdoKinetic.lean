import Cascade.Specs.EnginePhase2Spec

/-!
# CDO-Kinetic: sweep invariance, budgeted prefix, lifted ordinal moves and Suwa–Todo
(`numenomics-vnext/src/tce/cdo.rs`)

Proves the frozen `CascadeVNext.Spec2` statements of section 5.

* **Kernels.** A sweep `K_x^{1/2} ∘ K_ord ∘ K_cat ∘ K_x^{1/2}` of invariant Markov kernels is
  invariant, and so is any frozen schedule of such sweeps. The budgeted production loop runs
  a prefix of the schedule whose length is a function of the reserved costs only.
* **Lifted ordinal move.** With `a = π(z)`, `b = π(z + m)`, the flow `a · min(1, b / a)` is
  `min(a, b)`, which gives skew detailed balance and global balance of the lifted kernel.
* **Suwa–Todo.** The Rust closure `flow(i, j)` is the overlap length of the source interval
  `[S_i, S_{i+1}]` with the target interval `[S_j - w_0, S_{j+1} - w_0]` (for `j = 0`:
  `[S_n - w_0, S_n]`). Both families tile `[0, S_n]`, so rows and columns telescope to the
  weights, for every ordering of nonnegative weights.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Cdo

/-! ## Kernels -/

/-- The identity kernel leaves every measure invariant. -/
lemma invariant_id {X : Type} [MeasurableSpace X] (μ : Measure X) :
    (Kernel.id : Kernel X X).Invariant μ := by
  unfold Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp [Kernel.id_apply, Measure.dirac_apply' _ hs, lintegral_indicator_one hs]

/-- A fold of invariant Markov kernels onto an invariant accumulator is invariant. -/
lemma foldl_invariant {X : Type} [MeasurableSpace X] (μ : Measure X) :
    ∀ (l : List (Kernel X X)), (∀ K ∈ l, IsMarkovKernel K ∧ K.Invariant μ) →
      ∀ acc : Kernel X X, acc.Invariant μ →
        (l.foldl (fun acc K => K ∘ₖ acc) acc).Invariant μ := by
  intro l
  induction l with
  | nil => intro _ acc h; exact h
  | cons K rest ih =>
    intro hl acc hacc
    obtain ⟨hK1, hK2⟩ := hl K (List.mem_cons.2 (Or.inl rfl))
    have := hK1
    exact ih (fun K' hK' => hl K' (List.mem_cons.2 (Or.inr hK'))) _ (hK2.comp hacc)

/-! ## Lifted ordinal move -/

/-- `a · min(1, b / a) = min(a, b)` for `a, b ≥ 0` (real division by `0` is `0`). -/
lemma mul_min_one_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [zero_mul, min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ b h.ne']

/-! ## Suwa–Todo as interval overlaps -/

lemma pre_succ (ws : ℕ → ℝ) (i : ℕ) : pre ws (i + 1) = pre ws i + ws i := by
  unfold pre
  exact Finset.sum_range_succ _ _

lemma pre_zero (ws : ℕ → ℝ) : pre ws 0 = 0 := by
  simp [pre]

lemma pre_one (ws : ℕ → ℝ) : pre ws 1 = ws 0 := by
  simp [pre]

lemma pre_mono {ws : ℕ → ℝ} (hw : ∀ k, 0 ≤ ws k) {i j : ℕ} (hij : i ≤ j) :
    pre ws i ≤ pre ws j := by
  unfold pre
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun k _ _ => hw k)

lemma pre_nonneg {ws : ℕ → ℝ} (hw : ∀ k, 0 ≤ ws k) (i : ℕ) : 0 ≤ pre ws i := by
  simpa [pre_zero] using pre_mono hw (Nat.zero_le i)

/-- Left end of the target interval of column `j`. -/
def loT (n : ℕ) (ws : ℕ → ℝ) (j : ℕ) : ℝ := (if j = 0 then pre ws n else pre ws j) - ws 0

/-- `clampTo a b t` is `t` clamped to `[a, b]`. -/
def clampTo (a b t : ℝ) : ℝ := max a (min b t)

/-- The four-way minimum of the Rust closure is `min hi - max lo`. -/
lemma min4 (p x z y L : ℝ) :
    min (min (min (p + x - L + y) (x + z - (p + x - L + y))) x) z
      = min (p + x) (L - y + z) - max p (L - y) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- `flow(i, j)` is the overlap length of `[S_i, S_{i+1}]` and `[loT j, loT j + w_j]`. -/
lemma flow_eq (n : ℕ) (ws : ℕ → ℝ) (i j : ℕ) :
    flow n ws i j
      = max (min (pre ws (i + 1)) (loT n ws j + ws j) - max (pre ws i) (loT n ws j)) 0 := by
  unfold flow loT
  rw [pre_succ ws i, min4]

/-- Overlap of `[a, b]` and `[c, d]`, measured by clamping into `[a, b]`. -/
lemma overlap_clamp_left {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max (min b d - max a c) 0 = clampTo a b d - clampTo a b c := by
  unfold clampTo
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Overlap of `[a, b]` and `[c, d]`, measured by clamping into `[c, d]`. -/
lemma overlap_clamp_right {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max (min b d - max a c) 0 = clampTo c d b - clampTo c d a := by
  unfold clampTo
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma clampTo_of_le {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) : clampTo a b t = a := by
  unfold clampTo
  rw [min_eq_right (ht.trans hab), max_eq_left ht]

lemma clampTo_of_ge {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) : clampTo a b t = b := by
  unfold clampTo
  rw [min_eq_left ht, max_eq_right hab]

/-- The target interval of every column lies in `[0, S_n]`. -/
lemma loT_bounds {n : ℕ} {ws : ℕ → ℝ} (hw : ∀ k, 0 ≤ ws k) {j : ℕ} (hj : j < n) :
    0 ≤ loT n ws j ∧ loT n ws j + ws j ≤ pre ws n := by
  have h1 : ws 0 ≤ pre ws n := by
    rw [← pre_one ws]
    exact pre_mono hw (by omega)
  unfold loT
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [↓reduceIte]
    constructor <;> linarith
  · simp only [hj0.ne', ↓reduceIte]
    have h2 : ws 0 ≤ pre ws j := by
      rw [← pre_one ws]
      exact pre_mono hw hj0
    have h3 : pre ws (j + 1) ≤ pre ws n := pre_mono hw hj
    have h4 := pre_succ ws j
    have h5 := hw 0
    constructor <;> linarith

theorem row_sum {n : ℕ} {ws : ℕ → ℝ} (hw : ∀ k, 0 ≤ ws k) {i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, flow n ws i j = ws i := by
  have hI : pre ws i ≤ pre ws (i + 1) := pre_mono hw (Nat.le_succ i)
  have key : ∀ j, flow n ws i j
      = clampTo (pre ws i) (pre ws (i + 1)) (loT n ws j + ws j)
        - clampTo (pre ws i) (pre ws (i + 1)) (loT n ws j) := fun j => by
    rw [flow_eq, overlap_clamp_left hI (by linarith [hw j])]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hstep : ∀ k ∈ Finset.range n', flow (n' + 1) ws i (k + 1)
      = clampTo (pre ws i) (pre ws (i + 1)) (pre ws (k + 1 + 1) - ws 0)
        - clampTo (pre ws i) (pre ws (i + 1)) (pre ws (k + 1) - ws 0) := fun k _ => by
    rw [key]
    unfold loT
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [pre_succ ws (k + 1)]
    ring_nf
  have htel : ∑ k ∈ Finset.range n',
      (clampTo (pre ws i) (pre ws (i + 1)) (pre ws (k + 1 + 1) - ws 0)
        - clampTo (pre ws i) (pre ws (i + 1)) (pre ws (k + 1) - ws 0))
      = clampTo (pre ws i) (pre ws (i + 1)) (pre ws (n' + 1) - ws 0)
        - clampTo (pre ws i) (pre ws (i + 1)) (pre ws (0 + 1) - ws 0) :=
    Finset.sum_range_sub (fun k => clampTo (pre ws i) (pre ws (i + 1)) (pre ws (k + 1) - ws 0)) n'
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hstep, htel, key 0]
  have hn : pre ws (i + 1) ≤ pre ws (n' + 1) := pre_mono hw hi
  have hlo : clampTo (pre ws i) (pre ws (i + 1)) 0 = pre ws i :=
    clampTo_of_le hI (pre_nonneg hw i)
  have hhi : clampTo (pre ws i) (pre ws (i + 1)) (pre ws (n' + 1)) = pre ws (i + 1) :=
    clampTo_of_ge hI hn
  unfold loT
  simp only [↓reduceIte, zero_add, pre_one, sub_self, sub_add_cancel, hlo, hhi]
  rw [pre_succ ws i]
  ring

theorem col_sum {n : ℕ} {ws : ℕ → ℝ} (hw : ∀ k, 0 ≤ ws k) {j : ℕ} (hj : j < n) :
    ∑ i ∈ Finset.range n, flow n ws i j = ws j := by
  obtain ⟨hL, hH⟩ := loT_bounds hw hj
  have hT : loT n ws j ≤ loT n ws j + ws j := by linarith [hw j]
  have key : ∀ i ∈ Finset.range n, flow n ws i j
      = clampTo (loT n ws j) (loT n ws j + ws j) (pre ws (i + 1))
        - clampTo (loT n ws j) (loT n ws j + ws j) (pre ws i) := fun i _ => by
    rw [flow_eq, overlap_clamp_right (pre_mono hw (Nat.le_succ i)) hT]
  have htel : ∑ i ∈ Finset.range n,
      (clampTo (loT n ws j) (loT n ws j + ws j) (pre ws (i + 1))
        - clampTo (loT n ws j) (loT n ws j + ws j) (pre ws i))
      = clampTo (loT n ws j) (loT n ws j + ws j) (pre ws n)
        - clampTo (loT n ws j) (loT n ws j + ws j) (pre ws 0) :=
    Finset.sum_range_sub (fun i => clampTo (loT n ws j) (loT n ws j + ws j) (pre ws i)) n
  rw [Finset.sum_congr rfl key, htel, pre_zero, clampTo_of_ge hT hH, clampTo_of_le hT hL]
  ring

end Cdo

open Cdo

/-! ## Kernels -/

theorem cdo_sweep_invariant : Spec2.cdo_sweep_invariant := by
  intro X _ μ Kx1 Kord Kcat Kx2 _ _ _ _ h1 h2 h3 h4
  exact h4.comp (h3.comp (h2.comp h1))

theorem cdo_production_invariant : Spec2.cdo_production_invariant := by
  intro X _ μ sweeps hs
  exact Cdo.foldl_invariant μ sweeps hs _ (Cdo.invariant_id μ)

theorem cdo_budget_prefix : Spec2.cdo_budget_prefix := by
  intro σ cap reserved sweeps s
  induction sweeps generalizing reserved s with
  | nil => simp [Cdo.budgetedRun, Cdo.sweepsDone]
  | cons p rest ih =>
    obtain ⟨c, f⟩ := p
    by_cases h : reserved + c > cap
    · simp [Cdo.budgetedRun, Cdo.sweepsDone, h]
    · simp [Cdo.budgetedRun, Cdo.sweepsDone, h, ih]

/-! ## Lifted ordinal move -/

theorem lifted_ordinal_acc_range : Spec2.lifted_ordinal_acc_range := by
  intro pi z m hpi
  exact ⟨le_min zero_le_one (div_nonneg (hpi _) (hpi _)), min_le_left _ _⟩

theorem lifted_ordinal_skew_balance : Spec2.lifted_ordinal_skew_balance := by
  intro pi z m hpi
  unfold Cdo.liftAcc
  rw [add_neg_cancel_right, Cdo.mul_min_one_div (hpi _) (hpi _),
    Cdo.mul_min_one_div (hpi _) (hpi _), min_comm]

theorem lifted_ordinal_global_balance : Spec2.lifted_ordinal_global_balance := by
  intro pi z m hpi
  unfold Cdo.liftAcc
  rw [sub_add_cancel, ← sub_eq_add_neg, mul_sub, mul_one, Cdo.mul_min_one_div (hpi _) (hpi _),
    Cdo.mul_min_one_div (hpi _) (hpi _), min_comm]
  ring

/-! ## Suwa–Todo -/

theorem suwa_todo_row_sum : Spec2.suwa_todo_row_sum := by
  intro n ws i hw hi
  exact Cdo.row_sum hw hi

theorem suwa_todo_col_sum : Spec2.suwa_todo_col_sum := by
  intro n ws j hw hj
  exact Cdo.col_sum hw hj

theorem suwa_todo_global_balance : Spec2.suwa_todo_global_balance := by
  intro n ws hw hpos
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [← Finset.sum_div, Cdo.row_sum hw hi, div_self (hpos i hi).ne']
  · have h : ∀ i ∈ Finset.range n, ws i * (Cdo.flow n ws i j / ws i) = Cdo.flow n ws i j :=
      fun i hi => mul_div_cancel₀ _ (hpos i (Finset.mem_range.1 hi)).ne'
    rw [Finset.sum_congr rfl h, Cdo.col_sum hw hj]

theorem suwa_todo_rejection_free : Spec2.suwa_todo_rejection_free := by
  intro n ws hw hmax
  refine ⟨fun i hi1 hin => ?_, fun hn => ?_⟩
  · have hi0 : i ≠ 0 := by omega
    rw [Cdo.flow_eq]
    unfold loT
    simp only [hi0, ↓reduceIte]
    apply max_eq_right
    have h1 := min_le_right (pre ws (i + 1)) (pre ws i - ws 0 + ws i)
    have h2 := le_max_left (pre ws i) (pre ws i - ws 0)
    have h3 := hmax i hin
    linarith
  · have h1 : ws 0 ≤ pre ws n := by
      rw [← pre_one ws]
      exact pre_mono hw hn
    rw [Cdo.flow_eq]
    unfold loT
    simp only [↓reduceIte, zero_add, pre_one, pre_zero, sub_add_cancel]
    rw [min_eq_left h1, max_eq_right (sub_nonneg.2 h1)]
    congr 1
    ring

theorem suwa_todo_perm_balance : Spec2.suwa_todo_perm_balance := by
  intro n w σ hw b
  set ws : ℕ → ℝ := fun k => if h : k < n then w (σ ⟨k, h⟩) else 0 with hws
  have hnn : ∀ k, 0 ≤ ws k := by
    intro k
    simp only [hws]
    split_ifs
    · exact hw _
    · exact le_rfl
  rw [← Equiv.sum_comp σ]
  simp only [Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => Cdo.flow n ws i (σ.symm b).val) n,
    Cdo.col_sum hnn (σ.symm b).isLt]
  simp [hws]

end CascadeVNext
