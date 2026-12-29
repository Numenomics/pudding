import Cascade.Kernels.LabelledMH
import Cascade.Bridges.MultiChartTailBridge
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Determinant

/-!
The midpoint is frozen for the whole transition. A chart pair may have its
own midpoint, shared by both orientations. The tempered joint density includes
the chart weight once. Excluding the source chart changes the normalizing
constant of the proposal even at inverse temperature one.
-/
noncomputable section
open MeasureTheory Real
open scoped ENNReal

namespace Cascade.FrozenReflection
open LabelledMH

variable {d B : ℕ}

def reflect (c x : Vec d) := (2 : ℝ) • c - x

theorem involutive (c : Vec d) : Function.Involutive (reflect c) := by
  intro x
  simp [reflect]

theorem unit_jacobian (c x : Vec d) :
    |LinearMap.det (fderiv ℝ (reflect c) x).toLinearMap| = 1 := by
  have hd : HasFDerivAt (reflect c) (-(ContinuousLinearMap.id ℝ (Vec d))) x :=
    (hasFDerivAt_id x).const_sub ((2 : ℝ) • c)
  rw [hd.fderiv]
  change |LinearMap.det (-(LinearMap.id : Vec d →ₗ[ℝ] Vec d))| = 1
  rw [← neg_one_smul ℝ (LinearMap.id : Vec d →ₗ[ℝ] Vec d), LinearMap.det_smul,
    LinearMap.det_id, mul_one, abs_pow]
  simp

theorem preserves_volume (c : Vec d) : MeasurePreserving (reflect c) volume volume :=
  volume.measurePreserving_sub_left ((2 : ℝ) • c)

def single (c : Vec d) (ρ : Vec d → ℝ) (hp : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ) :
    LabelledMH.Plan (volume : Measure (Vec d)) Unit Unit where
  ρ _ := ρ
  T _ _ _ := reflect c
  q _ _ _ _ := 1
  density _ := hp
  meas _ := hm
  mp _ _ _ := preserves_volume c
  rev _ _ _ := involutive c
  prob _ _ _ _ := zero_le_one
  measQ _ _ _ := measurable_const
  bound _ _ := by simp

variable (c : Vec d) (ρ : Vec d → ℝ) (hp : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)

theorem acceptance (x : Vec d) :
    (single c ρ hp hm).move () () () x = min 1 (ρ (reflect c x) / ρ x) := by
  simp [Plan.move, single]

theorem detailed_balance (f g : Vec d → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (ρ x) * (f x * (single c ρ hp hm).step (fun _ => g) () x)) =
    ∫⁻ x, ENNReal.ofReal (ρ x) * (g x * (single c ρ hp hm).step (fun _ => f) () x) := by
  simpa [expect, single] using (single c ρ hp hm).detailed_balance
    (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)

theorem invariant (g : Vec d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (ρ x) * (single c ρ hp hm).step (fun _ => g) () x) =
    ∫⁻ x, ENNReal.ofReal (ρ x) * g x := by
  simpa [expect, single] using (single c ρ hp hm).invariant (fun _ => g) (fun _ => hg)

structure Charts (B d : ℕ) where
  two : 2 ≤ B
  r : Fin B → ℝ
  pos : ∀ i, 0 < r i
  center : Fin B → Fin B → Vec d
  symm : ∀ i j, center i j = center j i
  logp : Vec d → ℝ
  harm : Fin B → Vec d → ℝ
  measP : Measurable logp
  measH : ∀ i, Measurable (harm i)

namespace Charts

variable (s : Charts B d) (β : ℝ)

def remaining (i : Fin B) := (∑ j, s.r j) - s.r i

theorem remaining_pos (i : Fin B) : 0 < s.remaining i := by
  have hB := s.two
  have : Nontrivial (Fin B) := Fin.nontrivial_iff_two_le.mpr hB
  obtain ⟨j,hj⟩ := exists_ne i
  unfold remaining
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  exact Finset.sum_pos (fun k _ => s.pos k) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩

def proposal (i j : Fin B) := if j = i then 0 else s.r j / s.remaining i

theorem proposal_sum (i : Fin B) : ∑ j, s.proposal i j = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, s.r j = s.remaining i :=
    eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  have hz : s.proposal i i = 0 := by simp [proposal]
  rw [hz, add_zero, Finset.sum_congr (s₁ := Finset.univ.erase i) (f := s.proposal i) rfl (g := fun j => s.r j / s.remaining i)
    (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1), ← Finset.sum_div, he,
    div_self (s.remaining_pos i).ne']

def score (i : Fin B) (x : Vec d) := β * s.logp x + (1 - β) * s.harm i x

def density (i : Fin B) (x : Vec d) := s.r i * exp (s.score β i x)

/-- At the cold endpoint, forgetting the chart gives the original target
up to a fixed normalizing constant. -/
theorem cold_marginal (x : Vec d) :
    ∑ i, s.density 1 i x = (∑ i, s.r i) * exp (s.logp x) := by
  simp [density, score, Finset.sum_mul]

def jump : LabelledMH.Plan (volume : Measure (Vec d)) (Fin B) Unit where
  ρ := s.density β
  T i j _ := reflect (s.center i j)
  q i j _ _ := s.proposal i j
  density i x := mul_nonneg (s.pos i).le (exp_pos _).le
  meas i := by
    have := s.measP
    have := s.measH i
    unfold density score
    fun_prop
  mp i j _ := preserves_volume _
  rev i j _ x := by rw [s.symm j i]; exact involutive _ _
  prob i j _ _ := by
    unfold proposal
    split
    · exact le_rfl
    · exact (div_pos (s.pos j) (s.remaining_pos i)).le
  measQ _ _ _ := measurable_const
  bound i _ := by simp [s.proposal_sum]

def logRatio (i j : Fin B) (x y : Vec d) :=
  β * (s.logp y - s.logp x) + (1 - β) * (s.harm j y - s.harm i x) +
    log (s.remaining i) - log (s.remaining j)

theorem jump_acceptance (i j : Fin B) (hne : j ≠ i) (x : Vec d) :
    let y := reflect (s.center i j) x
    (s.jump β).move i j () x = s.proposal i j * min 1 (exp (s.logRatio β i j x y)) := by
  intro y
  have hi := s.remaining_pos i
  have hj := s.remaining_pos j
  have hr := s.pos i
  have hq : 0 ≤ s.proposal i j := (s.jump β).prob i j () x
  change min (s.proposal i j) (s.density β j y * s.proposal j i / s.density β i x) = _
  rw [mul_min_of_nonneg _ _ hq, mul_one]
  congr 1
  have he : s.logRatio β i j x y =
      s.score β j y - s.score β i x + log (s.remaining i) - log (s.remaining j) := by
    unfold logRatio score
    ring
  rw [he, exp_sub, exp_add, exp_sub, exp_log hi, exp_log hj]
  simp only [density, proposal, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
  field_simp

theorem tempered_balance (f g : Fin B → Vec d → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    expect volume (s.density β) (fun i x => f i x * (s.jump β).step g i x) =
    expect volume (s.density β) (fun i x => g i x * (s.jump β).step f i x) :=
  (s.jump β).detailed_balance f g hf hg

theorem tempered_invariant (g : Fin B → Vec d → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect volume (s.density β) ((s.jump β).step g) = expect volume (s.density β) g :=
  (s.jump β).invariant g hg

end Charts

/-! A within-chart transition keeps the chart index. Only invariance for
the corresponding density slice is needed, even for a nonreversible transition. -/

variable {I L : Type*} [Fintype I] [Fintype L]
  (p : LabelledMH.Plan (volume : Measure (Vec d)) I L)
  (W : I → (Vec d → ℝ≥0∞) → Vec d → ℝ≥0∞)

def WithinInvariant : Prop :=
  ∀ i g, Measurable g →
    (∫⁻ x, ENNReal.ofReal (p.ρ i x) * W i g x) = ∫⁻ x, ENNReal.ofReal (p.ρ i x) * g x

theorem compose_invariant (hw : WithinInvariant p W)
    (g : I → Vec d → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect volume p.ρ (fun i => W i (p.step g i)) = expect volume p.ρ g := by
  refine Eq.trans ?_ (p.invariant g hg)
  exact Finset.sum_congr rfl fun i _ => hw i _ (p.step_meas hg i)

/-- Choose the jump with fixed probability λ and otherwise stay in this
chart for one within-chart transition. This covers both single and jump. -/
theorem mixture_invariant (hw : WithinInvariant p W) {w : ℝ} (hw' : w ∈ Set.Icc (0 : ℝ) 1)
    (g : I → Vec d → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect volume p.ρ (fun i x =>
      ENNReal.ofReal w * p.step g i x + ENNReal.ofReal (1-w) * W i (g i) x) =
    expect volume p.ρ g := by
  have hc : ENNReal.ofReal w + ENNReal.ofReal (1-w) = 1 := by
    rw [← ENNReal.ofReal_add hw'.1 (sub_nonneg.mpr hw'.2), add_sub_cancel, ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal w * expect volume p.ρ (p.step g) +
        ENNReal.ofReal (1-w) * expect volume p.ρ g := by
      unfold expect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : Measurable (fun x => ENNReal.ofReal (p.ρ i x) * p.step g i x) :=
        (p.meas i).ennreal_ofReal.mul (p.step_meas hg i)
      have hm' : Measurable (fun x => ENNReal.ofReal w * (ENNReal.ofReal (p.ρ i x) * p.step g i x)) :=
        measurable_const.mul hm
      simp only [mul_add, mul_left_comm (ENNReal.ofReal (p.ρ i _)) (ENNReal.ofReal w),
        mul_left_comm (ENNReal.ofReal (p.ρ i _)) (ENNReal.ofReal (1-w))]
      rw [lintegral_add_left hm', lintegral_const_mul _ hm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hw i _ (hg i)]
    _ = _ := by rw [p.invariant g hg, ← add_mul, hc, one_mul]

/-- Frozen parameters of bridge chart 0. Its weight contributes to the target
but is excluded from the mode proposal normalizers. -/
structure Bridge (d : ℕ) where
  r : ℝ
  pos : 0 < r
  harm : Vec d → ℝ
  meas : Measurable harm

namespace Charts

variable (s : Charts B d) (β : ℝ) (b : Bridge d)

def bridgedDensity : Option (Fin B) → Vec d → ℝ
  | none => fun x => b.r * exp (β * s.logp x + (1 - β) * b.harm x)
  | some i => s.density β i

/-- In the reflection branch, `none` (chart 0) proposes only itself.
`some i` (chart i+1) uses the frozen mode proposal and pair midpoint. -/
def bridged : LabelledMH.Plan (volume : Measure (Vec d)) (Option (Fin B)) Unit where
  ρ := s.bridgedDensity β b
  T i j k := match i, j with
    | some a, some a' => (s.jump β).T a a' k
    | _, _ => id
  q i j k x := match i, j with
    | none, none => 1
    | some a, some a' => (s.jump β).q a a' k x
    | _, _ => 0
  density := by
    rintro (_ | i) x
    · exact mul_nonneg b.pos.le (exp_pos _).le
    · exact (s.jump β).density i x
  meas := by
    rintro (_ | i)
    · have := s.measP
      have := b.meas
      simp only [bridgedDensity]
      fun_prop
    · exact (s.jump β).meas i
  mp := by
    rintro (_ | i) (_ | j) k <;> first | exact MeasurePreserving.id _ | exact (s.jump β).mp i j k
  rev := by
    rintro (_ | i) (_ | j) k x <;> first | rfl | exact (s.jump β).rev i j k x
  prob := by
    rintro (_ | i) (_ | j) k x <;> first | exact zero_le_one | exact le_rfl | exact (s.jump β).prob i j k x
  measQ := by rintro (_ | i) (_ | j) k <;> exact measurable_const
  bound := by rintro (_ | i) x <;> simp [jump, s.proposal_sum]

theorem bridged_step_none (g : Option (Fin B) → Vec d → ℝ≥0∞) (x : Vec d) :
    (s.bridged β b).step g none x = g none x := by
  simp [Plan.step, Plan.stay, Plan.move, bridged, bridgedDensity, b.pos.ne']

theorem bridged_step_some (g : Option (Fin B) → Vec d → ℝ≥0∞) (i : Fin B) (x : Vec d) :
    (s.bridged β b).step g (some i) x = (s.jump β).step (fun j => g (some j)) i x := by
  simp [Plan.step, Plan.stay, Plan.move, bridged, bridgedDensity, jump]

theorem bridged_cold_marginal (x : Vec d) :
    ∑ i, s.bridgedDensity 1 b i x = (b.r + ∑ i, s.r i) * exp (s.logp x) := by
  simp [bridgedDensity, s.cold_marginal, add_mul]

theorem bridged_invariant (g : Option (Fin B) → Vec d → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect volume (s.bridgedDensity β b) ((s.bridged β b).step g) =
      expect volume (s.bridgedDensity β b) g :=
  (s.bridged β b).invariant g hg

theorem bridged_mixture_invariant
    (W : Option (Fin B) → (Vec d → ℝ≥0∞) → Vec d → ℝ≥0∞)
    (hw : WithinInvariant (s.bridged β b) W) {w : ℝ} (hw' : w ∈ Set.Icc (0 : ℝ) 1)
    (g : Option (Fin B) → Vec d → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect volume (s.bridgedDensity β b) (fun i x =>
      ENNReal.ofReal w * (s.bridged β b).step g i x + ENNReal.ofReal (1-w) * W i (g i) x) =
    expect volume (s.bridgedDensity β b) g :=
  mixture_invariant (s.bridged β b) W hw hw' g hg

end Charts
end Cascade.FrozenReflection
