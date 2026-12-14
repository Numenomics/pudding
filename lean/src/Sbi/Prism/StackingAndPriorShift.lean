module

public import Sbi.Prism.ChartMixtureFlow
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # P4–P5. Held-out stacking, changing the prior, and retaining chart modes. -/

@[expose] public section
noncomputable section
namespace Prism.Stacking
open Real Prism.Flow

variable {M n : ℕ}

def Simplex (w : Fin M → ℝ) : Prop := (∀ m, 0 < w m) ∧ ∑ m, w m = 1

def resp (w q : Fin M → ℝ) (m : Fin M) := w m * q m / mix w q

def update (w : Fin M → ℝ) (q : Fin n → Fin M → ℝ) (m : Fin M) :=
  (∑ i, resp w (q i) m) / n

def score (w : Fin M → ℝ) (q : Fin n → Fin M → ℝ) :=
  (∑ i, log (mix w (q i))) / n

variable {w v p : Fin M → ℝ} {q : Fin n → Fin M → ℝ}

theorem mix_pos (hw : Simplex w) (hp : ∀ m, 0 < p m) :
    0 < mix w p :=
  mix_positive (fun m => (hw.1 m).le) hw.2 hp

theorem resp_simplex (hw : Simplex w) (hp : ∀ m, 0 < p m) :
    Simplex (resp w p) := by
  have h := mix_pos hw hp
  refine ⟨fun m => div_pos (mul_pos (hw.1 m) (hp m)) h, ?_⟩
  unfold resp
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem update_simplex [NeZero n] (hw : Simplex w)
    (hq : ∀ i m, 0 < q i m) : Simplex (update w q) := by
  have hr := fun i => resp_simplex hw (hq i)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨fun m => div_pos (Finset.sum_pos (fun i _ => (hr i).1 m)
    Finset.univ_nonempty) hn, ?_⟩
  unfold update
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [fun i => (hr i).2, hn.ne']

/-- Finite Gibbs inequality, in log-difference form. -/
theorem gibbs (hw : Simplex w) (hv : Simplex v) :
    0 ≤ ∑ m, w m * (log (w m) - log (v m)) := by
  calc
    0 = ∑ m, (w m - v m) := by rw [Finset.sum_sub_distrib, hw.2, hv.2, sub_self]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun m _ => ?_
      have h := log_le_sub_one_of_pos (div_pos (hv.1 m) (hw.1 m))
      rw [log_div (hv.1 m).ne' (hw.1 m).ne'] at h
      have hh := mul_le_mul_of_nonneg_left h (hw.1 m).le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hw.1 m).ne'] at hh
      linarith

/-- The gap in this single-row minorization is KL(old responsibilities ∥ new). -/
theorem row_bound (hw : Simplex w) (hv : Simplex v) (hp : ∀ m, 0 < p m) :
    (∑ m, resp w p m * (log (v m) - log (w m))) ≤ log (mix v p) - log (mix w p) := by
  have hr := resp_simplex hw hp
  have h := gibbs hr (resp_simplex hv hp)
  have he (m : Fin M) : log (resp w p m) - log (resp v p m) =
      (log (mix v p) - log (mix w p)) - (log (v m) - log (w m)) := by
    unfold resp
    rw [log_div (mul_pos (hw.1 m) (hp m)).ne' (mix_pos hw hp).ne',
      log_div (mul_pos (hv.1 m) (hp m)).ne' (mix_pos hv hp).ne',
      log_mul (hw.1 m).ne' (hp m).ne', log_mul (hv.1 m).ne' (hp m).ne']
    ring
  simp only [he, mul_sub (resp w p _) (log (mix v p) - _), Finset.sum_sub_distrib,
    ← Finset.sum_mul, hr.2, one_mul] at h
  exact sub_nonneg.mp h

theorem em_monotone [NeZero n] (hw : Simplex w) (hq : ∀ i m, 0 < q i m) :
    score w q ≤ score (update w q) q := by
  have hv := update_simplex hw hq
  apply sub_nonneg.mp
  unfold score
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine le_trans (gibbs hv hw) ?_
  calc
    _ = (∑ i, ∑ m, resp w (q i) m * (log (update w q m) - log (w m))) / n := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, ← div_mul_eq_mul_div]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => row_bound hw hv (hq i)) (by positivity)

/-- A positive two-component fit can strictly improve selection score while losing on
a different observation. -/
theorem selection_counterexample :
    ∃ (w : Fin 2 → ℝ) (q : Fin 1 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      Simplex w ∧ (∀ i m, 0 < q i m) ∧ (∀ m, 0 < p m) ∧
      score w q < score (update w q) q ∧ mix (update w q) p < mix w p := by
  refine ⟨fun _ => 1/2, fun _ m => if m = 0 then 3 else 1,
    fun m => if m = 0 then 1 else 3, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Simplex, Fin.sum_univ_two]
  · intro i m; dsimp; split <;> norm_num
  · intro m; dsimp; split <;> norm_num
  · simp only [score, Fin.sum_univ_one, Nat.cast_one, div_one]
    apply Real.log_lt_log <;> norm_num [update, resp, mix, Fin.sum_univ_one, Fin.sum_univ_two]
  · norm_num [update, resp, mix, Fin.sum_univ_one, Fin.sum_univ_two]

def posterior (L prior Z : ℝ) := L * prior / Z

/-- Pointwise at fixed data. The support implication also handles zero new mass. -/
theorem prior_shift {L old new Z₀ Z₁ : ℝ} (hs : new ≠ 0 → 0 < old)
    (hz : 0 < Z₀) (hz' : 0 < Z₁) :
    posterior L old Z₀ * (new / old) = (Z₁ / Z₀) * posterior L new Z₁ := by
  by_cases hn : new = 0
  · simp [hn, posterior]
  · have := hs hn
    unfold posterior
    field_simp

theorem prior_witness :
    posterior 2 3 4 * (5 / 3) = (6 / 4) * posterior 2 5 6 :=
  prior_shift (fun _ => by norm_num) (by norm_num) (by norm_num)

/-- A reweighted zero cannot recover newly supported mass, for any finite multiplier. -/
theorem support_gap (c : ℝ) : posterior 1 0 1 * c ≠ posterior 1 1 1 := by
  norm_num [posterior]

def defensive (lam t : ℝ) (w p : Fin M → ℝ) := (1 - lam) * mix w p + lam * t

theorem bridge_bounds {lam t target : ℝ} (hl : lam ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < t) (hπ : 0 ≤ target) (hw : ∀ k, 0 ≤ w k) (hp : ∀ k, 0 ≤ p k) :
    target / defensive lam t w p ≤ lam⁻¹ * (target / t) ∧
    ∀ k, (1 - lam) * w k * p k ≤ defensive lam t w p := by
  have hf := fun k => mul_nonneg (hw k) (hp k)
  have hm : 0 ≤ mix w p := Finset.sum_nonneg fun k _ => hf k
  have hc := (sub_pos.mpr hl.2).le
  have ht' := mul_pos hl.1 ht
  unfold defensive
  constructor
  · rw [← div_eq_inv_mul, div_div, mul_comm t lam]
    exact div_le_div_of_nonneg_left hπ ht' (le_add_of_nonneg_left (mul_nonneg hc hm))
  · intro k
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
      (fun i _ => hf i) (Finset.mem_univ k)) hc).trans (le_add_of_nonneg_right ht'.le)

theorem bridge_witness :
    1 / defensive (1/4) 1 (fun _ : Fin 2 => 1/2) (fun _ => 2) ≤ (1/4 : ℝ)⁻¹ * (1/1) ∧
    ∀ _ : Fin 2, (1 - 1/4) * (1/2) * 2 ≤
      defensive (1/4) 1 (fun _ : Fin 2 => 1/2) (fun _ => 2) :=
  bridge_bounds (by constructor <;> norm_num) one_pos zero_le_one
    (fun _ => by norm_num) (fun _ => by norm_num)

/-- Values at the second site of two mirrored distributions on two sites.
Keeping just the first component loses the second component's lower bound. -/
theorem collapse_counterexample :
    let w := fun _ : Fin 2 => (1/2 : ℝ)
    let p := fun i : Fin 2 => if i = 0 then (1/100 : ℝ) else 99/100
    let floor := (1 - 1/4) * w 1 * p 1
    (1 - 1/4) * p 0 + (1/4) * (1/2) < floor ∧
    floor ≤ defensive (1/4) (1/2) w p := by
  norm_num [defensive, mix, Fin.sum_univ_two]

/-- Convex defensive-floor mixture into `{w ∈ Δ | w p₀ ≥ δ}`. -/
def enforceFloor (p₀ : Fin M) (δ : ℝ) (w : Fin M → ℝ) (m : Fin M) : ℝ :=
  (1 - δ) * w m + if m = p₀ then δ else 0

theorem enforceFloor_simplex (p₀ : Fin M) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hw : Simplex w) :
    Simplex (enforceFloor p₀ δ w) ∧ δ ≤ enforceFloor p₀ δ w p₀ := by
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ.2
  refine ⟨⟨fun m => ?_, ?_⟩, ?_⟩
  · unfold enforceFloor
    have hmul : 0 < (1 - δ) * w m := mul_pos h1 (hw.1 m)
    split_ifs
    · linarith [hδ.1]
    · linarith [hmul]
  · unfold enforceFloor
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · unfold enforceFloor
    simp only [ite_true]
    have hmul : 0 ≤ (1 - δ) * w p₀ := mul_nonneg h1.le (hw.1 p₀).le
    linarith

/-- Quadratic mixture Energy Score objective `aᵀ w - (1/2) wᵀ D w`. -/
def energyQuad (a : Fin M → ℝ) (D : Fin M → Fin M → ℝ) (w : Fin M → ℝ) : ℝ :=
  (∑ m, w m * a m) - (1 / 2 : ℝ) * ∑ m, ∑ m', w m * w m' * D m m'

/-- Empirical Energy Score of a finite mixture factors identically into `energyQuad`. -/
theorem mixture_energyScore_expansion {K : ℕ}
    (w : Fin M → ℝ) (r : Fin K → ℝ)
    (distTruth : Fin M → Fin K → ℝ)
    (distPair : Fin M → Fin K → Fin M → Fin K → ℝ) :
    (∑ m, ∑ k, (w m * r k) * distTruth m k) -
      (1 / 2 : ℝ) * (∑ m, ∑ k, ∑ m', ∑ k', (w m * r k) * (w m' * r k') * distPair m k m' k') =
    energyQuad
      (fun m => ∑ k, r k * distTruth m k)
      (fun m m' => ∑ k, ∑ k', r k * r k' * distPair m k m' k')
      w := by
  unfold energyQuad
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => by ring

/-- Incremental log-weight update across one SMC tempering step `β₀ → β₁`. -/
def temperedIncrement (β₀ β₁ logP logR : ℝ) : ℝ := (β₁ - β₀) * (logP - logR)

/-- SMC tempered log-importance increments telescope to the exact target-to-proposal log ratio. -/
theorem tempered_telescope (T : ℕ) (β : ℕ → ℝ) (logP logR : ℝ)
    (h0 : β 0 = 0) (hT : β T = 1) :
    (∑ t ∈ Finset.range T, temperedIncrement (β t) (β (t + 1)) logP logR) = logP - logR := by
  unfold temperedIncrement
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun t => β t) T, hT, h0, sub_zero, one_mul]

/-- Metropolis-Hastings transition kernel density from `x` to `y`. -/
def mhKernel {α : Type*} (tgt : α → ℝ) (q : α → α → ℝ) (x y : α) : ℝ :=
  q x y * min 1 ((tgt y * q y x) / (tgt x * q x y))

/-- Exact detailed balance for any positive target `tgt` and proposal kernel `q`. -/
theorem mh_detailed_balance {α : Type*} (tgt : α → ℝ) (q : α → α → ℝ) (x y : α)
    (htx : 0 < tgt x) (hty : 0 < tgt y) (hqxy : 0 < q x y) (hqyx : 0 < q y x) :
    tgt x * mhKernel tgt q x y = tgt y * mhKernel tgt q y x := by
  unfold mhKernel
  have hdx : 0 < tgt x * q x y := mul_pos htx hqxy
  have hdy : 0 < tgt y * q y x := mul_pos hty hqyx
  rcases le_total (tgt y * q y x) (tgt x * q x y) with hle | hge
  · have hr1 : (tgt y * q y x) / (tgt x * q x y) ≤ 1 := (div_le_one hdx).mpr hle
    have hr2 : 1 ≤ (tgt x * q x y) / (tgt y * q y x) := (one_le_div hdy).mpr hle
    rw [min_eq_right hr1, min_eq_left hr2, mul_one]
    field_simp [htx.ne', hqxy.ne']
  · have hr1 : 1 ≤ (tgt y * q y x) / (tgt x * q x y) := (one_le_div hdx).mpr hge
    have hr2 : (tgt x * q x y) / (tgt y * q y x) ≤ 1 := (div_le_one hdy).mpr hge
    rw [min_eq_left hr1, min_eq_right hr2, mul_one]
    field_simp [hty.ne', hqyx.ne']

end Prism.Stacking
