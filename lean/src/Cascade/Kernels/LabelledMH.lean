import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!
A finite chart index and an auxiliary label. The reverse transition swaps
charts and retains the label. Unused proposal mass stays at the current state.
All identities use nonnegative test functions, without requiring a normalizer.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Cascade.LabelledMH

variable {X I L : Type*} [MeasurableSpace X] [Fintype I] [Fintype L] {μ : Measure X}

structure Plan (μ : Measure X) (I L : Type*) [Fintype I] [Fintype L] where
  ρ : I → X → ℝ
  T : I → I → L → X → X
  q : I → I → L → X → ℝ
  density : ∀ i x, 0 ≤ ρ i x
  meas : ∀ i, Measurable (ρ i)
  mp : ∀ i j k, MeasurePreserving (T i j k) μ μ
  rev : ∀ i j k x, T j i k (T i j k x) = x
  prob : ∀ i j k x, 0 ≤ q i j k x
  measQ : ∀ i j k, Measurable (q i j k)
  bound : ∀ i x, ∑ j, ∑ k, q i j k x ≤ 1

/-- Integration against counting measure on charts and base measure on coordinates. -/
def expect (μ : Measure X) (ρ : I → X → ℝ) (g : I → X → ℝ≥0∞) :=
  ∑ i, ∫⁻ x, ENNReal.ofReal (ρ i x) * g i x ∂μ

namespace Plan
variable (p : Plan μ I L)

/-- Accepted mass, including selection. Division at zero density gives zero. -/
def move (i j : I) (k : L) (x : X) :=
  min (p.q i j k x) (p.ρ j (p.T i j k x) * p.q j i k (p.T i j k x) / p.ρ i x)

def stay (i : I) (x : X) := 1 - ∑ j, ∑ k, p.move i j k x

def step (g : I → X → ℝ≥0∞) (i : I) (x : X) :=
  ENNReal.ofReal (p.stay i x) * g i x +
    ∑ j, ∑ k, ENNReal.ofReal (p.move i j k x) * g j (p.T i j k x)

theorem move_nonneg (i j : I) (k : L) (x : X) : 0 ≤ p.move i j k x :=
  le_min (p.prob _ _ _ _) (div_nonneg (mul_nonneg (p.density _ _) (p.prob _ _ _ _))
    (p.density _ _))

theorem stay_nonneg (i : I) (x : X) : 0 ≤ p.stay i x :=
  sub_nonneg.mpr (le_trans (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => min_le_left _ _) (p.bound i x))

theorem step_one (i : I) (x : X) : p.step (fun _ _ => 1) i x = 1 := by
  have hn (j : I) := Finset.sum_nonneg (s := Finset.univ) fun k _ => p.move_nonneg i j k x
  simp only [step, mul_one]
  rw [← show ENNReal.ofReal (∑ j, ∑ k, p.move i j k x) =
      ∑ j, ∑ k, ENNReal.ofReal (p.move i j k x) from by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
        exact Finset.sum_congr rfl fun j _ =>
          ENNReal.ofReal_sum_of_nonneg (fun k _ => p.move_nonneg i j k x),
      ← ENNReal.ofReal_add (p.stay_nonneg i x) (Finset.sum_nonneg fun j _ => hn j)]
  simp [stay]

theorem move_meas (i j : I) (k : L) : Measurable (p.move i j k) :=
  (p.measQ i j k).min ((((p.meas j).mul (p.measQ j i k)).comp
    (p.mp i j k).measurable).div (p.meas i))

theorem step_meas {g : I → X → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (i : I) :
    Measurable (p.step g i) := by
  have := p.move_meas
  have hm := fun i j k => (p.mp i j k).measurable
  unfold step stay
  fun_prop

theorem flux (i j : I) (k : L) (x : X) :
    p.ρ i x * p.move i j k x =
      min (p.ρ i x * p.q i j k x) (p.ρ j (p.T i j k x) * p.q j i k (p.T i j k x)) := by
  unfold move
  rcases (p.density i x).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, min_eq_left (mul_nonneg (p.density _ _) (p.prob _ _ _ _))]
  · rw [mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne']

theorem edge_balance (i j : I) (k : L) (f g : X → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (p.ρ i x) * (f x *
      (ENNReal.ofReal (p.move i j k x) * g (p.T i j k x))) ∂μ =
    ∫⁻ y, ENNReal.ofReal (p.ρ j y) * (g y *
      (ENNReal.ofReal (p.move j i k y) * f (p.T j i k y))) ∂μ := by
  let F := fun y => ENNReal.ofReal (p.ρ j y) * (g y *
    (ENNReal.ofReal (p.move j i k y) * f (p.T j i k y)))
  have hF : Measurable F := (p.meas j).ennreal_ofReal.mul (hg.mul
    ((p.move_meas j i k).ennreal_ofReal.mul (hf.comp (p.mp j i k).measurable)))
  have h : ∫⁻ x, F (p.T i j k x) ∂μ = ∫⁻ y, F y ∂μ := by
    rw [← lintegral_map hF (p.mp i j k).measurable, (p.mp i j k).map_eq]
  refine Eq.trans ?_ h
  refine lintegral_congr fun x => ?_
  have he : ENNReal.ofReal (p.ρ i x) * ENNReal.ofReal (p.move i j k x) =
      ENNReal.ofReal (p.ρ j (p.T i j k x)) * ENNReal.ofReal (p.move j i k (p.T i j k x)) := by
    rw [← ENNReal.ofReal_mul (p.density _ _), ← ENNReal.ofReal_mul (p.density _ _),
      p.flux, p.flux, p.rev, min_comm]
  unfold F
  rw [p.rev, mul_left_comm (f x), ← mul_assoc, he]
  ac_rfl

theorem expand (f g : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) :
    expect μ p.ρ (fun i x => f i x * p.step g i x) =
      (∑ i, ∫⁻ x, ENNReal.ofReal (p.ρ i x) * (f i x *
        (ENNReal.ofReal (p.stay i x) * g i x)) ∂μ) +
      ∑ i, ∑ j, ∑ k, ∫⁻ x, ENNReal.ofReal (p.ρ i x) * (f i x *
        (ENNReal.ofReal (p.move i j k x) * g j (p.T i j k x))) ∂μ := by
  unfold expect step
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm (j : I) (k : L) : Measurable fun x => ENNReal.ofReal (p.ρ i x) * (f i x *
      (ENNReal.ofReal (p.move i j k x) * g j (p.T i j k x))) :=
    (p.meas i).ennreal_ofReal.mul ((hf i).mul
      ((p.move_meas i j k).ennreal_ofReal.mul ((hg j).comp (p.mp i j k).measurable)))
  simp only [mul_add, Finset.mul_sum]
  have hs (j : I) := Finset.measurable_fun_sum Finset.univ fun k _ => hm j k
  rw [lintegral_add_right _ (Finset.measurable_fun_sum Finset.univ fun j _ => hs j),
    lintegral_finsetSum _ (fun j _ => hs j)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    lintegral_finsetSum _ (fun k _ => hm j k))

theorem detailed_balance (f g : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) :
    expect μ p.ρ (fun i x => f i x * p.step g i x) =
    expect μ p.ρ (fun i x => g i x * p.step f i x) := by
  rw [p.expand f g hf hg, p.expand g f hg hf]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => lintegral_congr fun x => ?_
    ac_rfl
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => p.edge_balance i j k _ _ (hf i) (hg j)

theorem invariant (g : I → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    expect μ p.ρ (p.step g) = expect μ p.ρ g := by
  simpa only [one_mul, p.step_one, mul_one] using
    p.detailed_balance (fun _ _ => 1) g (fun _ => measurable_const) hg

end Plan
end Cascade.LabelledMH
