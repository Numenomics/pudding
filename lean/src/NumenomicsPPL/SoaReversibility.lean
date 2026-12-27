import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Position-Only Force Leapfrog Reversibility & 23-Bit Midpoint Open-Uniform Bounds

Formalizes the mathematical soundness invariants for `Numenomics/numenomics#185`
(`crates/numenomics-gpu/src/vnext_soa.rs`):

* **Velocity-Verlet with any deterministic position-only force `F : (Fin d → ℝ) → (Fin d → ℝ)`:**
  * `leapfrogStep_reversible` — exact time-reversibility `R (Φ (R (Φ (q, p)))) = (q, p)` for
    *every* deterministic position-only force function `F`, including particle-local mixed-precision
    maps (`ForcePrecisionMode::Auto` evaluated per particle at each knot `q`).
  * `leapfrogRollout_reversible` — induction to any `L`-step rollout `Φ^L`.
  * `stateDependentGate_breaks_reversibility` — explicit counterexample showing why selecting
    between two different forces `F₁, F₂` based on the *initial* state `q₀` violates
    reversibility (and detailed balance) whenever a trajectory crosses the precision boundary.
  * `kickShear_measurePreserving`, `driftShear_measurePreserving`,
    `leapfrogStep_measurePreserving`, `leapfrogRollout_measurePreserving` — exact Lebesgue
    volume preservation of any position-only-force leapfrog rollout.
* **23-bit midpoint open-interval uniform (`u32_to_open_uniform`):**
  * `midpointUniform23_pos`, `midpointUniform23_lt_one`, `midpointUniform23_le_max` —
    for every `w : ℕ`, `k = (w % 2^32) / 2^9 < 2^23`, the midpoint `((k : ℝ) + 1/2) / 2^23`
    equals `(2 * k + 1) / 2^24` with odd numerator `2 * k + 1 ≤ 2^24 - 1`, so it lies strictly
    in `(0, 1)` AND fits in the 24-bit IEEE-754 binary32 significand without rounding to `1.0f32`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NumenomicsPPL

/-! ## Velocity-Verlet with Arbitrary Position-Only Force -/

/-- Momentum negation involution `R(q, p) = (q, -p)`. -/
def momFlip {d : ℕ} (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, -s.2)

@[simp]
theorem momFlip_involutive {d : ℕ} (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (momFlip s) = s := by
  rcases s with ⟨q, p⟩
  simp [momFlip]

/-- Momentum kick shear `(q, p) ↦ (q, p + h • F q)`. -/
def kickShear {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (h : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, fun i => s.2 i + h * F s.1 i)

/-- Position drift shear `(q, p) ↦ (q + ε • (M⁻¹ ⊙ p), p)`. -/
def driftShear {d : ℕ} (invMass : Fin d → ℝ) (eps : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => s.1 i + eps * invMass i * s.2 i, s.2)

/-- Single velocity-Verlet leapfrog step with arbitrary deterministic position-only force `F`. -/
def leapfrogStep {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (invMass : Fin d → ℝ) (eps : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  kickShear F (eps / 2) (driftShear invMass eps (kickShear F (eps / 2) s))

/-- `L`-step leapfrog rollout `Φ^L`. -/
def leapfrogRollout {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (invMass : Fin d → ℝ) (eps : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => leapfrogStep F invMass eps (leapfrogRollout F invMass eps L s)

/-- Exact time-reversibility of one velocity-Verlet step for ANY deterministic position-only
force `F : (Fin d → ℝ) → (Fin d → ℝ)` (zero differentiability or continuity assumptions needed!). -/
theorem leapfrogStep_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (invMass : Fin d → ℝ)
    (eps : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (leapfrogStep F invMass eps (momFlip (leapfrogStep F invMass eps s))) = s := by
  rcases s with ⟨q, p⟩
  ext i
  · simp only [momFlip, leapfrogStep, kickShear, driftShear, Pi.neg_apply]
    ring
  · simp only [momFlip, leapfrogStep, kickShear, driftShear, Pi.neg_apply]
    have hq :
        (fun j =>
          (q j + eps * invMass j * (p j + eps / 2 * F q j)) +
            eps * invMass j *
              (-(p j + eps / 2 * F q j +
                  eps / 2 * F (fun k => q k + eps * invMass k * (p k + eps / 2 * F q k)) j) +
                eps / 2 * F (fun k => q k + eps * invMass k * (p k + eps / 2 * F q k)) j)) = q := by
      funext j
      ring
    rw [hq]
    ring

/-- Exact time-reversibility of an `L`-step leapfrog rollout `R ∘ Φ^L ∘ R ∘ Φ^L = id`. -/
theorem leapfrogRollout_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (invMass : Fin d → ℝ)
    (eps : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      momFlip (leapfrogRollout F invMass eps L (momFlip (leapfrogRollout F invMass eps L s))) = s
  | 0, s => by simp [leapfrogRollout]
  | L + 1, s => by
    have hcomm :
        ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
          leapfrogRollout F invMass eps (k + 1) x =
            leapfrogRollout F invMass eps k (leapfrogStep F invMass eps x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        change leapfrogStep F invMass eps (leapfrogRollout F invMass eps (k + 1) x) = _
        rw [ih x]
        rfl
    change momFlip (leapfrogRollout F invMass eps (L + 1)
      (momFlip (leapfrogStep F invMass eps (leapfrogRollout F invMass eps L s)))) = s
    rw [hcomm L]
    have hstep := leapfrogStep_reversible F invMass eps (leapfrogRollout F invMass eps L s)
    have hinner :
        leapfrogStep F invMass eps (momFlip (leapfrogStep F invMass eps (leapfrogRollout F invMass eps L s))) =
          momFlip (leapfrogRollout F invMass eps L s) := by
      calc
        leapfrogStep F invMass eps (momFlip (leapfrogStep F invMass eps (leapfrogRollout F invMass eps L s)))
            = momFlip (momFlip (leapfrogStep F invMass eps
                (momFlip (leapfrogStep F invMass eps (leapfrogRollout F invMass eps L s))))) :=
              (momFlip_involutive _).symm
        _ = momFlip (leapfrogRollout F invMass eps L s) := by rw [hstep]
    rw [hinner]
    exact leapfrogRollout_reversible F invMass eps L s

/-- Counterexample: a state-dependent precision gate that selects between two forces `F₁` and `F₂`
using the *initial* position `q₀` (as the buggy `ForcePrecisionMode::Auto` did) breaks
reversibility `R ∘ Φ_gate ∘ R ∘ Φ_gate = id` across the gate boundary `q = 0`. -/
theorem stateDependentGate_breaks_reversibility :
    let F₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ => 0
    let F₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ => 2
    let invM : Fin 1 → ℝ := fun _ => 1
    let gateStep : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun s =>
      if s.1 0 ≤ 0 then leapfrogStep F₁ invM 1 s else leapfrogStep F₂ invM 1 s
    let s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => 0, fun _ => 1)
    momFlip (gateStep (momFlip (gateStep s₀))) ≠ s₀ := by
  intro F₁ F₂ invM gateStep s₀ h
  have h1 : gateStep s₀ = (fun _ => 1, fun _ => 1) := by
    ext i
    · simp [gateStep, s₀, leapfrogStep, kickShear, driftShear, F₁, invM]
    · simp [gateStep, s₀, leapfrogStep, kickShear, driftShear, F₁, invM]
  have h2 : momFlip (gateStep s₀) = (fun _ => 1, fun _ => -1) := by
    rw [h1]
    ext i <;> simp [momFlip]
  rw [h2] at h
  have h3 : gateStep (fun _ => 1, fun _ => -1) = (fun _ => 1, fun _ => 1) := by
    have hpos : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    ext i
    · simp [gateStep, hpos, leapfrogStep, kickShear, driftShear, F₂, invM]
    · simp [gateStep, hpos, leapfrogStep, kickShear, driftShear, F₂, invM]
  rw [h3] at h
  have hq := congrArg (fun x => x.1 0) h
  norm_num [momFlip, s₀] at hq

/-! ## Exact Lebesgue Volume Preservation of Position-Only Leapfrog -/

/-- Any measurable kick shear `(q, p) ↦ (q, p + h • F q)` preserves Lebesgue measure on
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem kickShear_measurePreserving {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (hF : Measurable F) (h : ℝ) :
    MeasurePreserving (kickShear F h)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  have hmeas : Measurable (kickShear F h) :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_snd).add
          (measurable_const.mul ((measurable_pi_apply i).comp (hF.comp measurable_fst))))
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.prod_apply hs]
  refine lintegral_congr fun q => ?_
  have hpre : Prod.mk q ⁻¹' (kickShear F h ⁻¹' s) =
      (fun p : Fin d → ℝ => p + fun i => h * F q i) ⁻¹' (Prod.mk q ⁻¹' s) := by
    ext p
    rfl
  rw [hpre]
  exact (measurePreserving_add_right volume (fun i => h * F q i)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- Any drift shear `(q, p) ↦ (q + ε • (M⁻¹ ⊙ p), p)` preserves Lebesgue measure on
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem driftShear_measurePreserving {d : ℕ} (invMass : Fin d → ℝ) (eps : ℝ) :
    MeasurePreserving (driftShear invMass eps)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  have hmeas : Measurable (driftShear invMass eps) :=
    (measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_const (a := eps * invMass i)).mul
          ((measurable_pi_apply i).comp measurable_snd))).prodMk
      measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun p => ?_
  have hpre : (fun q => (q, p)) ⁻¹' (driftShear invMass eps ⁻¹' s) =
      (fun q : Fin d → ℝ => q + fun i => eps * invMass i * p i) ⁻¹' ((fun q => (q, p)) ⁻¹' s) := by
    ext q
    rfl
  rw [hpre]
  exact (measurePreserving_add_right volume (fun i => eps * invMass i * p i)).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- A single velocity-Verlet step with any measurable position-only force `F` preserves
Lebesgue measure. -/
theorem leapfrogStep_measurePreserving {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (hF : Measurable F) (invMass : Fin d → ℝ) (eps : ℝ) :
    MeasurePreserving (leapfrogStep F invMass eps)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  exact ((kickShear_measurePreserving F hF (eps / 2)).comp
    (driftShear_measurePreserving invMass eps)).comp
    (kickShear_measurePreserving F hF (eps / 2))

/-- An `L`-step velocity-Verlet rollout with any measurable position-only force `F` preserves
Lebesgue measure. -/
theorem leapfrogRollout_measurePreserving {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (hF : Measurable F) (invMass : Fin d → ℝ) (eps : ℝ) :
    ∀ L : ℕ,
      MeasurePreserving (leapfrogRollout F invMass eps L)
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
  | 0 => MeasurePreserving.id _
  | L + 1 =>
    (leapfrogStep_measurePreserving F hF invMass eps).comp
      (leapfrogRollout_measurePreserving F hF invMass eps L)

/-! ## 23-Bit Midpoint Open-Interval Uniform (`u32_to_open_uniform`) -/

/-- Exact real value of the 23-bit midpoint uniform map `((w >> 9) + 0.5) * 2^{-23}`. -/
def midpointUniform23 (w : ℕ) : ℝ :=
  (((w % 2 ^ 32) / 2 ^ 9 : ℕ) + (1 / 2 : ℝ)) / (2 ^ 23 : ℝ)

theorem midpointUniform23_index_lt (w : ℕ) : (w % 2 ^ 32) / 2 ^ 9 < 2 ^ 23 := by
  have hmod : w % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt w (by norm_num)
  omega

/-- Exact dyadic numerator representation `(2 k + 1) / 2^24` with `2 k + 1 ≤ 2^24 - 1`,
showing exact IEEE-754 binary32 representability (24-bit significand, zero rounding to `1.0f32`). -/
theorem midpointUniform23_eq_dyadic24 (w : ℕ) :
    midpointUniform23 w = (2 * (((w % 2 ^ 32) / 2 ^ 9 : ℕ) : ℝ) + 1) / (2 ^ 24 : ℝ) ∧
      2 * ((w % 2 ^ 32) / 2 ^ 9) + 1 ≤ 2 ^ 24 - 1 := by
  have hk := midpointUniform23_index_lt w
  constructor
  · unfold midpointUniform23
    ring
  · omega

theorem midpointUniform23_pos (w : ℕ) : 0 < midpointUniform23 w := by
  unfold midpointUniform23
  positivity

theorem midpointUniform23_le_max (w : ℕ) :
    midpointUniform23 w ≤ 1 - 1 / (2 ^ 24 : ℝ) := by
  have ⟨heq, hnum⟩ := midpointUniform23_eq_dyadic24 w
  rw [heq]
  have hnum_r : (2 * (((w % 2 ^ 32) / 2 ^ 9 : ℕ) : ℝ) + 1) ≤ (2 ^ 24 : ℝ) - 1 := by
    have : ((2 * ((w % 2 ^ 32) / 2 ^ 9) + 1 : ℕ) : ℝ) ≤ ((2 ^ 24 - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnum
    push_cast at this
    linarith
  have hden : (0 : ℝ) < (2 ^ 24 : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  linarith

theorem midpointUniform23_lt_one (w : ℕ) : midpointUniform23 w < 1 := by
  have hle := midpointUniform23_le_max w
  have hgap : (0 : ℝ) < 1 / (2 ^ 24 : ℝ) := by positivity
  linarith

end NumenomicsPPL
