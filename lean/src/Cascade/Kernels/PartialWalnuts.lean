import Cascade.Kernels.NutsOrbit
import Cascade.Kernels.AdaptiveWalnutsV06
import Cascade.Kernels.LabelledMH

/-!
Each trial returns the momentum-flipped endpoint and its finite error, or fails.
On failure the remaining stick is assigned to rejection. The zero used in the
auxiliary capped law consumes the stick, and the failed label is then removed.
Only the completed endpoint map needs to preserve volume. No reversibility of
the failure pattern at *other* levels is assumed.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Cascade.PartialWalnuts
open Kernels.AdaptiveWalnutsV06 RandomizedWalnuts LabelledMH

variable {X : Type*} {K : ℕ}

abbrev Trials (X : Type*) := ℕ → X → Option (X × ℝ)

def endpoint (t : Trials X) (k : ℕ) (x : X) := ((t k x).map Prod.fst).getD x

def errors (t : Trials X) (x : X) (k : ℕ) := ((t k x).map Prod.snd).getD 0

def mass (K : ℕ) (δ : ℝ) (t : Trials X) (k : ℕ) (x : X) :=
  if (t k x).isSome then softLevelProb K δ (errors t x) k else 0

def failed (K : ℕ) (δ : ℝ) (t : Trials X) (k : ℕ) (x : X) :=
  if (t k x).isSome then 0 else softLevelProb K δ (errors t x) k

variable (δ : ℝ) (t : Trials X)

theorem mass_nonneg (K k : ℕ) (x : X) : 0 ≤ mass K δ t k x := by
  unfold mass
  split
  · exact softLevelProb_nonneg _ _ _ _
  · exact le_rfl

theorem mass_split (K : ℕ) (x : X) :
    (∑ k : Fin (K+1), mass K δ t k x) + (∑ k : Fin (K+1), failed K δ t k x) = 1 := by
  rw [← Finset.sum_add_distrib, ← softLevelProb_sum_eq_one K δ (errors t x),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold mass failed
  split <;> simp

theorem failure_cut {x : X} {j k : ℕ} (hj : j ≤ k) (hk : k ≤ K) (h : t j x = none) :
    mass K δ t k x = 0 := by
  rcases hj.eq_or_lt with rfl | hlt
  · simp [mass, h]
  · have he : errors t x j = 0 := by simp [errors, h]
    simp [mass, softLevelProb_zero_error_cut (hlt.trans_le hk) hlt δ _ he]

/-- Mixing a terminating forward rule with a skipping reverse rule breaks balance.
Level zero fixes false and fails at true. Level one swaps the states, so each
successful trial satisfies `Law.inverse`. At equal energies the skipped factor
gives forward flux one half, but the reverse experiment terminates at level zero. -/
theorem asymmetric_skip_witness :
    let u : Trials Bool := fun k x =>
      if k = 0 then (if x then none else some (false, 1)) else some (!x, 1)
    let skip := ∏ j ∈ (Finset.range 1).filter (fun j => (u j true).isSome),
      pCont 1 (errors u true j)
    (∀ k ≤ 1, ∀ x y e, u k x = some (y,e) → ∃ e', u k y = some (x,e')) ∧
      mass 1 1 u 1 false = 1 / 2 ∧ skip = 1 ∧ mass 1 1 u 1 true = 0 ∧
      min (mass 1 1 u 1 false) skip > mass 1 1 u 1 true := by
  intro u skip
  constructor
  · intro k hk x y e
    interval_cases k <;> cases x <;> cases y <;> simp [u]
  · norm_num [u, skip, mass, softLevelProb_cap, errors, pCont, pAcc, Finset.range_one,
      Finset.filter_singleton]

section Macro
variable [MeasurableSpace X] {μ : Measure X}

/-- A successful fixed-level macro must invert at that same level. Volume preservation
is for the extension by identity on the failure set. -/
structure Law (μ : Measure X) (K : ℕ) (δ : ℝ) (t : Trials X) where
  inverse : ∀ k ≤ K, ∀ x y e, t k x = some (y,e) → ∃ e', t k y = some (x,e')
  mp : ∀ k ≤ K, MeasurePreserving (endpoint t k) μ μ
  meas : ∀ k ≤ K, Measurable (mass K δ t k)

variable {δ t} (law : Law μ K δ t) (H : X → ℝ) (hm : Measurable H)

include law in
theorem endpoint_involutive (k : ℕ) (hk : k ≤ K) : Function.Involutive (endpoint t k) := by
  intro x
  cases h : t k x with
  | none => simp [endpoint, h]
  | some z =>
    obtain ⟨e, he⟩ := law.inverse k hk x z.1 z.2 h
    simp [endpoint, h, he]

def kernel (law : Law μ K δ t) (H : X → ℝ) (hm : Measurable H) :
    LabelledMH.Plan μ Unit (Fin (K+1)) where
  ρ _ x := Real.exp (-H x)
  T _ _ k := endpoint t k
  q _ _ k := mass K δ t k
  density _ _ := (Real.exp_pos _).le
  meas _ := hm.neg.exp
  mp _ _ k := law.mp k (Nat.le_of_lt_succ k.isLt)
  rev _ _ k := endpoint_involutive law k (Nat.le_of_lt_succ k.isLt)
  prob _ _ k x := mass_nonneg δ t K k x
  measQ _ _ k := law.meas k (Nat.le_of_lt_succ k.isLt)
  bound _ x := by
    rw [Fintype.sum_unique]
    refine le_trans (le_add_of_nonneg_right ?_) (mass_split δ t K x).le
    apply Finset.sum_nonneg
    intro k _
    unfold failed
    split
    · exact le_rfl
    · exact softLevelProb_nonneg _ _ _ _

/-- No renormalization over surviving levels. The diagonal includes all
failure probability and any further rejection at a successful label. -/
theorem failure_le_stay (x : X) :
    ∑ k : Fin (K+1), failed K δ t k x ≤ (kernel law H hm).stay () x := by
  unfold Plan.stay
  conv_rhs => rw [Fintype.sum_unique]
  rw [le_sub_iff_add_le, add_comm]
  exact (add_le_add_left (Finset.sum_le_sum fun k _ => min_le_left _ _) _).trans
    (mass_split δ t K x).le

theorem reject_either (k : Fin (K+1)) (x : X) {j : ℕ} (hj : j ≤ k.val)
    (h : t j x = none ∨ t j (endpoint t k x) = none) :
    (kernel law H hm).move () () k x = 0 := by
  apply le_antisymm _ ((kernel law H hm).move_nonneg _ _ _ _)
  rcases h with hf | hr
  · exact (min_le_left _ _).trans_eq (failure_cut δ t hj (Nat.le_of_lt_succ k.isLt) hf)
  · apply (min_le_right _ _).trans_eq
    change Real.exp _ * mass K δ t k (endpoint t k x) / Real.exp _ = 0
    rw [failure_cut δ t hj (Nat.le_of_lt_succ k.isLt) hr, mul_zero, zero_div]

theorem detailed_balance (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (f x * (kernel law H hm).step (fun _ => g) () x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (g x * (kernel law H hm).step (fun _ => f) () x) ∂μ := by
  simpa [expect, kernel] using (kernel law H hm).detailed_balance
    (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)

theorem invariant (g : X → ℝ≥0∞) (hg : Measurable g) :
    let π := μ.withDensity fun x => ENNReal.ofReal (Real.exp (-H x))
    (∫⁻ x, (kernel law H hm).step (fun _ => g) () x ∂π) = ∫⁻ x, g x ∂π := by
  intro π
  unfold π
  have hd : Measurable (fun x => ENNReal.ofReal (Real.exp (-H x))) := hm.neg.exp.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd
      ((kernel law H hm).step_meas (g := fun _ => g) (fun _ => hg) ()),
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  simpa [expect, kernel] using (kernel law H hm).invariant (fun _ => g) (fun _ => hg)

end Macro

variable {δ t}

/-! ## Labelled tree intervals

The two edge masses refer to the same fixed label from opposite roots.
An interval may be crossed only if both orientations have positive support.
The resulting weights retain their original magnitudes on that support.
-/

def supported (p q : ℝ) := if 0 < p ∧ 0 < q then p else 0

def edge (K : ℕ) (δ : ℝ) (t : Trials X) (k : ℕ) (x y : X) :=
  supported (mass K δ t k x) (mass K δ t k y)

theorem edge_ratio {k : ℕ} (hk : k ≤ K) {x y : X}
    (hf : 0 < mass K δ t k x) (hr : 0 < mass K δ t k y)
    (hs : k < K → pAcc δ (errors t y k) = pAcc δ (errors t x k)) :
    edge K δ t k y x / edge K δ t k x y =
      Real.exp (∑ j ∈ Finset.range k, logRatio δ (errors t x j) (errors t y j)) := by
  unfold edge supported
  rw [ite_eq_left ⟨hr, hf⟩, ite_eq_left ⟨hf, hr⟩]
  unfold mass at hf hr ⊢
  split at hf <;> simp_all only [↓reduceIte, lt_self_iff_false]
  split at hr <;> simp_all only [↓reduceIte, lt_self_iff_false]
  exact softLevelProb_ratio_eq_exp_logRatio_sum hk hf hr hs

variable (K δ t) (level : ℕ → ℕ) (x y : ℕ → X)

def path (a b r : ℕ) :=
  intervalRootedProb (fun i => edge K δ t (level i) (x i) (y i))
    (fun i => edge K δ t (level i) (y i) (x i)) a b r

theorem path_pos_iff (a b r : ℕ) :
    0 < path K δ t level x y a b r ↔
      ∀ i ∈ Finset.Ico a b, 0 < mass K δ t (level i) (x i) ∧
        0 < mass K δ t (level i) (y i) := by
  unfold path intervalRootedProb edge supported
  constructor
  · intro hp i hi
    by_contra hn
    have hn' := mt And.symm hn
    exact hp.ne' (Finset.prod_eq_zero hi (by simp [hn, hn']))
  · intro h
    apply Finset.prod_pos
    intro i hi
    obtain ⟨hf, hr⟩ := h i hi
    split <;> simp [hf, hr]

theorem path_failure {a b i j : ℕ} (hi : i ∈ Finset.Ico a b)
    (hj : j ≤ level i) (hk : level i ≤ K)
    (hf : t j (x i) = none ∨ t j (y i) = none) (r : ℕ) :
    path K δ t level x y a b r = 0 := by
  unfold path intervalRootedProb
  apply Finset.prod_eq_zero hi
  rcases hf with h | h <;> simp [edge, supported, failure_cut δ t hj hk h]

theorem reroot {a b i : ℕ} (hai : a ≤ i) (hib : i < b)
    (hp : 0 < path K δ t level x y a b i) (hk : level i ≤ K)
    (hs : level i < K → pAcc δ (errors t (y i) (level i)) =
      pAcc δ (errors t (x i) (level i))) :
    path K δ t level x y a b (i+1) =
      path K δ t level x y a b i * Real.exp (∑ j ∈ Finset.range (level i),
        logRatio δ (errors t (x i) j) (errors t (y i) j)) := by
  obtain ⟨hf, hr⟩ := (path_pos_iff K δ t level x y a b i).mp hp i
    (Finset.mem_Ico.mpr ⟨hai,hib⟩)
  have he : 0 < edge K δ t (level i) (x i) (y i) := by simp [edge, supported, hf, hr]
  rw [← edge_ratio hk hf hr hs, ← mul_div_assoc, eq_div_iff he.ne']
  exact intervalRootedProb_step _ _ hai hib

/-- Biased progressive selection at a valid merge, with the same labelled
interval and exchanged left and right subtree totals on rerooting. -/
theorem merge_balance (energy : ℕ → ℝ) (a b s i : ℕ) {old new : ℝ}
    (ho : 0 < old) (hn : 0 < new) :
    let w := fun r => Real.exp (-energy r) * path K δ t level x y a b r
    w s * (min 1 (new / old) * (w i / new)) =
    w i * (min 1 (old / new) * (w s / old)) :=
  biasedProgressive_labelled_flux_sym energy _ _ a b s i ho hn

/-- Cross-merge identity for arbitrary positive subtree totals. -/
theorem cross_balance (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    u * (min 1 (b / a) * (v / b)) = v * (min 1 (a / b) * (u / a)) := by
  have he : a * min 1 (b / a) = b * min 1 (a / b) := by
    rw [mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ hb.le, mul_one, mul_one,
      mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', min_comm]
  field_simp
  linear_combination u * v * he

/-- Within one half the same stay factor multiplies both directions.
Across halves the exchanged subtree totals give the reverse probability. -/
theorem doubling_balance {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (w : Fin (2 ^ D) → ℝ) (hw : ∀ i, 0 < w i)
    (i j : Fin (2 ^ D)) :
    w i * nutsDoublingKernel valid bridge D orb w i j =
      w j * nutsDoublingKernel valid bridge D orb w j i := by
  induction D with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ D ih =>
    let l := fun k : Fin (2 ^ D) => (⟨k.val, by omega⟩ : Fin (2 ^ (D+1)))
    let r := fun k : Fin (2 ^ D) => (⟨2 ^ D + k.val, by omega⟩ : Fin (2 ^ (D+1)))
    have pos (f : Fin (2 ^ D) → Fin (2 ^ (D+1))) : 0 < ∑ k, w (f k) :=
      Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty
    by_cases hi : i.val < 2 ^ D <;> by_cases hj : j.val < 2 ^ D <;>
      simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte]
    · have h := ih (orb ∘ l) (w ∘ l) (fun _ => hw _) ⟨i.val,hi⟩ ⟨j.val,hj⟩
      simp only [Function.comp_def, l] at h
      split
      · rw [mul_left_comm, h, mul_left_comm]
      · exact h
    · split
      · simp only [Nat.add_sub_of_le (le_of_not_gt hj)]
        exact cross_balance (w i) (w j) (pos l) (pos r)
      · simp
    · split
      · simp only [Nat.add_sub_of_le (le_of_not_gt hi)]
        exact cross_balance (w i) (w j) (pos r) (pos l)
      · simp
    · have h := ih (orb ∘ r) (w ∘ r) (fun _ => hw _) ⟨i.val - 2 ^ D,by omega⟩
        ⟨j.val - 2 ^ D,by omega⟩
      simp only [Function.comp_def, r, Nat.add_sub_of_le (le_of_not_gt hi),
        Nat.add_sub_of_le (le_of_not_gt hj)] at h
      split
      · rw [mul_left_comm, h, mul_left_comm]
      · exact h

/-- On a supported fixed labelled tree, one positive root suffices for all
roots. Both the stochastic rows and detailed balance hold at every depth.
Validity and bridge tests must use the same ordered subtrees for every root. -/
theorem tree_balance {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (energy : Fin (2 ^ D) → ℝ)
    (root : Fin (2 ^ D)) (hp : 0 < path K δ t level x y 0 (2 ^ D - 1) root) :
    let w := fun i : Fin (2 ^ D) => Real.exp (-energy i) * path K δ t level x y 0 (2 ^ D - 1) i
    let P := nutsDoublingKernel valid bridge D orb w
    (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
    (∀ i j, w i * P i j = w j * P j i) ∧ (∀ j, ∑ i, w i * P i j = w j) := by
  intro w P
  have hw (i) : 0 < w i := mul_pos (Real.exp_pos _)
    ((path_pos_iff K δ t level x y _ _ _).mpr ((path_pos_iff K δ t level x y _ _ _).mp hp))
  obtain ⟨hn,hs,hπ⟩ := NutsOrbit.biasedProgressiveBoltzmannInvariant valid bridge D orb w hw
  exact ⟨hn, hs, doubling_balance valid bridge D orb w hw, hπ⟩

end Cascade.PartialWalnuts
