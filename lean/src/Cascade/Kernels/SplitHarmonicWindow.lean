import Cascade.Specs.Milestone2Spec
import Cascade.Specs.Milestone3Spec
import Cascade.Transforms.Pullback

/-!
# Track M2 — Frozen DPLR Split-Harmonic Flow & Antithetic Windowed Orbit Selection

Formalizes the mathematical foundations for Track M2:

1. **Exact 1D & multi-mode harmonic oscillator symplectic flow** (`harmonicStep_energy_invariant`,
   `harmonicStep_add`, `harmonicStep_inv`, `harmonicStep_time_reversible`, `harmonicMat_det`,
   `harmonicStepLin_det`, `splitHarmonicStep_reversible`, `splitHarmonicStep_iterate_reversible`,
   and the `Vec d` lift `harmonicStepVec_energy_invariant`, `splitHarmonicStepVec_reversible`):
   unconditional energy conservation for all `h : ℝ`, exact unit Jacobian determinant, and exact
   time-reversibility of symmetric residual-kick splitting `kick(h/2) ∘ harmonic(h) ∘ kick(h/2)`.
2. **Antithetic windowed orbit transition matrix & variance dominance** (`antitheticKernel_nonneg`,
   `antitheticKernel_row_sum`, `antitheticKernel_detailed_balance`, `antitheticKernel_quadForm_eq`,
   `antitheticKernel_variance_dominance`, `antitheticKernel_lag1_cov_nonpos`):
   Cauchy–Schwarz positivity, stochasticity, reversibility, and exact Loewner / lag-1 variance
   reduction over i.i.d. Boltzmann selection.
3. **Fixed-origin `j = 0` window counterexample & random-origin restoration**
   (`fixedOriginWindow2_violates_detailed_balance`, `fixedOriginWindow2_concrete_counterexample`,
   `randomOriginWindow2_detailed_balance`):
   proves that fixed-origin `L = 2` Boltzmann window selection violates detailed balance whenever
   `H(z₁) ≠ H(z₀)` and `Phi(z₁) ≠ z₀`, while random origin `J ~ Unif{0, 1}` restores exact
   Boltzmann detailed balance.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace Cascade.SplitHarmonicWindow

open Cascade

/-! ## Section 1: Exact 1D & Multi-Mode Harmonic Oscillator Symplectic Flow -/

/-- Exact 1D harmonic oscillator flow of frequency `ω` and step `h`:
`(q, p) ↦ (cos(ω h) q + (sin(ω h)/ω) p, -ω sin(ω h) q + cos(ω h) p)`. -/
def harmonicStep (ω h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (ω * h) * qp.1 + (Real.sin (ω * h) / ω) * qp.2,
    -ω * Real.sin (ω * h) * qp.1 + Real.cos (ω * h) * qp.2)

/-- Harmonic oscillator Hamiltonian `H_ω(q, p) = ½ p² + ½ ω² q²`. -/
def harmonicEnergy (ω : ℝ) (qp : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * qp.2 ^ 2 + (1 / 2 : ℝ) * ω ^ 2 * qp.1 ^ 2

/-- 1D momentum reflection `(q, p) ↦ (q, -p)`. -/
def momFlip1D (qp : ℝ × ℝ) : ℝ × ℝ := (qp.1, -qp.2)

/-- Exact energy conservation of `harmonicStep` for ALL step sizes `h : ℝ` (unconditional stability). -/
theorem harmonicStep_energy_invariant {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    harmonicEnergy ω (harmonicStep ω h qp) = harmonicEnergy ω qp := by
  rcases qp with ⟨q, p⟩
  simp only [harmonicEnergy, harmonicStep]
  have hfact :
      (1 / 2 : ℝ) * (-ω * Real.sin (ω * h) * q + Real.cos (ω * h) * p) ^ 2 +
        (1 / 2 : ℝ) * ω ^ 2 * (Real.cos (ω * h) * q + Real.sin (ω * h) / ω * p) ^ 2 =
      (Real.sin (ω * h) ^ 2 + Real.cos (ω * h) ^ 2) *
        ((1 / 2 : ℝ) * p ^ 2 + (1 / 2 : ℝ) * ω ^ 2 * q ^ 2) := by
    field_simp [hω]
    ring
  rw [hfact, Real.sin_sq_add_cos_sq, one_mul]

/-- Identity step `h = 0` of `harmonicStep`. -/
theorem harmonicStep_zero (ω : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω 0 qp = qp := by
  rcases qp with ⟨q, p⟩
  simp [harmonicStep]

/-- Exact one-parameter group law `harmonicStep ω h₂ ∘ harmonicStep ω h₁ = harmonicStep ω (h₁ + h₂)`. -/
theorem harmonicStep_add {ω : ℝ} (hω : ω ≠ 0) (h₁ h₂ : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω h₂ (harmonicStep ω h₁ qp) = harmonicStep ω (h₁ + h₂) qp := by
  rcases qp with ⟨q, p⟩
  refine Prod.ext ?_ ?_
  · simp only [harmonicStep]
    rw [show ω * (h₁ + h₂) = ω * h₁ + ω * h₂ by ring, Real.cos_add, Real.sin_add]
    field_simp [hω]
    ring
  · simp only [harmonicStep]
    rw [show ω * (h₁ + h₂) = ω * h₁ + ω * h₂ by ring, Real.cos_add, Real.sin_add]
    field_simp [hω]
    ring

/-- Exact group inverse `harmonicStep ω (-h) (harmonicStep ω h qp) = qp`. -/
theorem harmonicStep_inv {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω (-h) (harmonicStep ω h qp) = qp := by
  rw [harmonicStep_add hω h (-h), add_neg_cancel, harmonicStep_zero]

/-- Momentum-flip conjugation: `R ∘ H_ω(h) ∘ R = H_ω(-h)`. -/
theorem harmonicStep_momFlip_conj (ω h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (harmonicStep ω h (momFlip1D qp)) = harmonicStep ω (-h) qp := by
  rcases qp with ⟨q, p⟩
  refine Prod.ext ?_ ?_ <;>
    simp [momFlip1D, harmonicStep, mul_neg, Real.cos_neg, Real.sin_neg] <;> ring

/-- Time-reversibility of `harmonicStep`: `(R ∘ H_ω(h))² = id`. -/
theorem harmonicStep_time_reversible {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (harmonicStep ω h (momFlip1D (harmonicStep ω h qp))) = qp := by
  rw [harmonicStep_momFlip_conj, harmonicStep_inv hω]

/-- Exact `2 × 2` Jacobian matrix of `harmonicStep ω h`. -/
def harmonicMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (ω * h), Real.sin (ω * h) / ω;
    -ω * Real.sin (ω * h), Real.cos (ω * h)]

/-- Exact unit Jacobian determinant `det(harmonicMat ω h) = cos²(ω h) + sin²(ω h) = 1`. -/
theorem harmonicMat_det {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) :
    (harmonicMat ω h).det = 1 := by
  simp only [harmonicMat, Matrix.det_fin_two_of]
  have hsc := Real.sin_sq_add_cos_sq (ω * h)
  field_simp [hω]
  linarith

/-- Continuous linear map corresponding to `harmonicStep ω h`. -/
def harmonicStepLin (ω h : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Real.cos (ω * h) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((Real.sin (ω * h) / ω) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (((-ω * Real.sin (ω * h)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Real.cos (ω * h) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem harmonicStep_eq_lin (ω h : ℝ) : harmonicStep ω h = harmonicStepLin ω h := by
  funext ⟨q, p⟩
  simp [harmonicStep, harmonicStepLin]

theorem harmonicStep_hasFDerivAt (ω h : ℝ) (qp : ℝ × ℝ) :
    HasFDerivAt (harmonicStep ω h) (harmonicStepLin ω h) qp := by
  rw [harmonicStep_eq_lin]
  exact (harmonicStepLin ω h).hasFDerivAt

private def fin2ProdEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (v 0, v 1)
  invFun qp := ![qp.1, qp.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv qp := rfl

private lemma fin2ProdEquiv_apply (v : Fin 2 → ℝ) : fin2ProdEquiv v = (v 0, v 1) := rfl
private lemma fin2ProdEquiv_symm_apply (qp : ℝ × ℝ) : fin2ProdEquiv.symm qp = ![qp.1, qp.2] := rfl

/-- The Fréchet derivative of `harmonicStep ω h` has exact determinant `1`. -/
theorem harmonicStepLin_det {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) :
    (harmonicStepLin ω h).det = 1 := by
  let b := (Pi.basisFun ℝ (Fin 2)).map fin2ProdEquiv
  have hmat : LinearMap.toMatrix b b (harmonicStepLin ω h).toLinearMap = harmonicMat ω h := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, fin2ProdEquiv_apply, fin2ProdEquiv_symm_apply, harmonicStepLin, harmonicMat,
        LinearMap.toMatrix_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat]
  exact harmonicMat_det hω h

/-- 1D residual momentum kick `(q, p) ↦ (q, p + h g(q))`. -/
def resKick1D (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (qp.1, qp.2 + h * g qp.1)

/-- Symmetric split-harmonic integrator step: `kick(h/2) ∘ harmonicStep(h) ∘ kick(h/2)`. -/
def splitHarmonicStep (g : ℝ → ℝ) (ω h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  resKick1D g (h / 2) (harmonicStep ω h (resKick1D g (h / 2) qp))

theorem resKick1D_momFlip_conj (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (resKick1D g h (momFlip1D qp)) = resKick1D g (-h) qp := by
  rcases qp with ⟨q, p⟩
  simp [momFlip1D, resKick1D]
  ring

theorem resKick1D_inv (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    resKick1D g (-h) (resKick1D g h qp) = qp := by
  rcases qp with ⟨q, p⟩
  simp [resKick1D]

theorem resKick1D_reversible (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (resKick1D g h (momFlip1D (resKick1D g h qp))) = qp := by
  rw [resKick1D_momFlip_conj, resKick1D_inv]

theorem splitHarmonicStep_momFlip_conj (g : ℝ → ℝ) (ω h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (splitHarmonicStep g ω h (momFlip1D qp)) = splitHarmonicStep g ω (-h) qp := by
  have hmom2 : ∀ x : ℝ × ℝ, momFlip1D (momFlip1D x) = x := by
    rintro ⟨q, p⟩; simp [momFlip1D]
  unfold splitHarmonicStep
  calc
    momFlip1D (resKick1D g (h / 2) (harmonicStep ω h (resKick1D g (h / 2) (momFlip1D qp))))
      = momFlip1D (resKick1D g (h / 2)
          (momFlip1D (momFlip1D (harmonicStep ω h
            (momFlip1D (momFlip1D (resKick1D g (h / 2) (momFlip1D qp)))))))) := by
          rw [hmom2, hmom2]
    _ = resKick1D g (-(h / 2)) (harmonicStep ω (-h) (resKick1D g (-(h / 2)) qp)) := by
          rw [resKick1D_momFlip_conj, harmonicStep_momFlip_conj, resKick1D_momFlip_conj]
    _ = resKick1D g (-h / 2) (harmonicStep ω (-h) (resKick1D g (-h / 2) qp)) := by
          rw [neg_div]

theorem splitHarmonicStep_inv {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    splitHarmonicStep g ω (-h) (splitHarmonicStep g ω h qp) = qp := by
  unfold splitHarmonicStep
  have hneg : -h / 2 = -(h / 2) := neg_div 2 h
  rw [hneg, resKick1D_inv, harmonicStep_inv hω, resKick1D_inv]

/-- Exact time-reversibility of `kick(h/2) ∘ harmonicStep(h) ∘ kick(h/2)` for ANY residual
force `g : ℝ → ℝ`. -/
theorem splitHarmonicStep_reversible {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (splitHarmonicStep g ω h (momFlip1D (splitHarmonicStep g ω h qp))) = qp := by
  rw [splitHarmonicStep_momFlip_conj, splitHarmonicStep_inv hω]

/-- Exact time-reversibility of `n`-step split-harmonic trajectories. -/
theorem splitHarmonicStep_iterate_reversible {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ)
    (n : ℕ) (qp : ℝ × ℝ) :
    momFlip1D ((splitHarmonicStep g ω h)^[n] (momFlip1D ((splitHarmonicStep g ω h)^[n] qp))) =
      qp := by
  induction n generalizing qp with
  | zero =>
    rcases qp with ⟨q, p⟩
    simp [momFlip1D]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hflip : ∀ x : ℝ × ℝ, momFlip1D (momFlip1D x) = x := by
      rintro ⟨q, p⟩; simp [momFlip1D]
    have hconj :
        splitHarmonicStep g ω h (momFlip1D (splitHarmonicStep g ω h ((splitHarmonicStep g ω h)^[k] qp))) =
          momFlip1D ((splitHarmonicStep g ω h)^[k] qp) := by
      have hstep := splitHarmonicStep_reversible hω g h ((splitHarmonicStep g ω h)^[k] qp)
      have := congrArg momFlip1D hstep
      simpa only [hflip] using this
    rw [hconj]
    exact ih qp

/-- Coordinatewise `d`-dimensional harmonic oscillator flow in frozen eigenmodes `ω : Vec d`. -/
def harmonicStepVec {d : ℕ} (ω : Vec d) (h : ℝ) (qp : Vec d × Vec d) : Vec d × Vec d :=
  (fun i => (harmonicStep (ω i) h (qp.1 i, qp.2 i)).1,
    fun i => (harmonicStep (ω i) h (qp.1 i, qp.2 i)).2)

/-- Total `d`-dimensional harmonic energy `∑ i, H_{ω_i}(q_i, p_i)`. -/
def harmonicEnergyVec {d : ℕ} (ω : Vec d) (qp : Vec d × Vec d) : ℝ :=
  ∑ i : Fin d, harmonicEnergy (ω i) (qp.1 i, qp.2 i)

/-- `d`-dimensional split-harmonic step `kickMap(h/2) ∘ harmonicStepVec(h) ∘ kickMap(h/2)`. -/
def splitHarmonicStepVec {d : ℕ} (g : Vec d → Vec d) (ω : Vec d) (h : ℝ)
    (qp : Vec d × Vec d) : Vec d × Vec d :=
  kickMap g (fun _ => 1) (h / 2)
    (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2) qp))

theorem harmonicStepVec_energy_invariant {d : ℕ} (ω : Vec d) (hω : ∀ i, ω i ≠ 0)
    (h : ℝ) (qp : Vec d × Vec d) :
    harmonicEnergyVec ω (harmonicStepVec ω h qp) = harmonicEnergyVec ω qp := by
  simp only [harmonicEnergyVec, harmonicStepVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Prod.mk.eta] using harmonicStep_energy_invariant (hω i) h (qp.1 i, qp.2 i)

theorem splitHarmonicStepVec_reversible {d : ℕ} (g : Vec d → Vec d) (ω : Vec d)
    (hω : ∀ i, ω i ≠ 0) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (splitHarmonicStepVec g ω h (momFlip (splitHarmonicStepVec g ω h qp))) = qp := by
  have hkick_conj : ∀ (t : ℝ) (x : Vec d × Vec d),
      momFlip (kickMap g (fun _ => 1) t (momFlip x)) = kickMap g (fun _ => 1) (-t) x := by
    intro t ⟨q, p⟩
    refine Prod.ext rfl ?_
    funext i
    simp [momFlip, kickMap]
    ring
  have hkick_inv : ∀ (t : ℝ) (x : Vec d × Vec d),
      kickMap g (fun _ => 1) (-t) (kickMap g (fun _ => 1) t x) = x := by
    intro t ⟨q, p⟩
    refine Prod.ext rfl ?_
    funext i
    simp [kickMap]
  have hharm_conj : ∀ (t : ℝ) (x : Vec d × Vec d),
      momFlip (harmonicStepVec ω t (momFlip x)) = harmonicStepVec ω (-t) x := by
    intro t ⟨q, p⟩
    refine Prod.ext ?_ ?_
    · funext i
      simpa [momFlip, momFlip1D, harmonicStepVec] using
        congrArg Prod.fst (harmonicStep_momFlip_conj (ω i) t (q i, p i))
    · funext i
      simpa [momFlip, momFlip1D, harmonicStepVec] using
        congrArg Prod.snd (harmonicStep_momFlip_conj (ω i) t (q i, p i))
  have hharm_inv : ∀ (t : ℝ) (x : Vec d × Vec d),
      harmonicStepVec ω (-t) (harmonicStepVec ω t x) = x := by
    intro t ⟨q, p⟩
    refine Prod.ext ?_ ?_ <;> (funext i; have hi := harmonicStep_inv (hω i) t (q i, p i))
    · exact congrArg Prod.fst hi
    · exact congrArg Prod.snd hi
  have hmom2 : ∀ x : Vec d × Vec d, momFlip (momFlip x) = x := by
    rintro ⟨q, p⟩; ext i <;> simp [momFlip]
  unfold splitHarmonicStepVec
  have h1 : momFlip (kickMap g (fun _ => 1) (h / 2)
      (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2)
        (momFlip (kickMap g (fun _ => 1) (h / 2)
          (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2) qp))))))) =
      kickMap g (fun _ => 1) (-(h / 2))
        (harmonicStepVec ω (-h)
          (kickMap g (fun _ => 1) (-(h / 2))
            (kickMap g (fun _ => 1) (h / 2)
              (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2) qp))))) := by
    rw [← hmom2 (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2) _)),
      hkick_conj,
      ← hmom2 (kickMap g (fun _ => 1) (h / 2) (momFlip _)),
      hharm_conj, hkick_conj]
  rw [h1, hkick_inv, hharm_inv, hkick_inv]

/-! ## Section 2: Antithetic Windowed Orbit Transition Matrix & Variance Dominance -/

/-- Antithetic windowed orbit transition matrix:
`P_{ij} = w_j (1 - η ∑_m u_{im} u_{jm})`. -/
def antitheticKernel {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (i j : Fin L) : ℝ :=
  w j * (1 - η * ∑ m : Fin k, u i m * u j m)

/-- Cauchy–Schwarz bound `|∑_m u_{im} u_{jm}| ≤ 1` for features in the unit Euclidean ball. -/
theorem inner_abs_le_one {L k : ℕ} (u : Fin L → Fin k → ℝ)
    (hu_norm : ∀ i, ∑ m : Fin k, (u i m) ^ 2 ≤ 1) (i j : Fin L) :
    |∑ m : Fin k, u i m * u j m| ≤ 1 := by
  have hcs : (∑ m : Fin k, u i m * u j m) ^ 2 ≤
      (∑ m : Fin k, (u i m) ^ 2) * (∑ m : Fin k, (u j m) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) (u j)
  have h1 : 0 ≤ ∑ m : Fin k, (u i m) ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg (u i m)
  have hprod : (∑ m : Fin k, (u i m) ^ 2) * (∑ m : Fin k, (u j m) ^ 2) ≤ 1 := by
    nlinarith [hu_norm i, hu_norm j]
  have hsq : (∑ m : Fin k, u i m * u j m) ^ 2 ≤ 1 := le_trans hcs hprod
  rw [abs_le]
  constructor <;> nlinarith

/-- Non-negativity of `antitheticKernel` for `η ∈ [0, 1]` (in particular `η ∈ [0, 1)`). -/
theorem antitheticKernel_nonneg {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hu_norm : ∀ i, ∑ m : Fin k, (u i m) ^ 2 ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (i j : Fin L) :
    0 ≤ antitheticKernel w u η i j := by
  unfold antitheticKernel
  have hle : ∑ m : Fin k, u i m * u j m ≤ 1 :=
    (le_abs_self _).trans (inner_abs_le_one u hu_norm i j)
  have hfactor : 0 ≤ 1 - η * ∑ m : Fin k, u i m * u j m := by nlinarith
  exact mul_nonneg (hw_nonneg j) hfactor

/-- Row-stochasticity `∑_j P_{ij} = 1` when `∑_j w_j = 1` and features are `w`-centered. -/
theorem antitheticKernel_row_sum {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (hw_sum : ∑ j : Fin L, w j = 1) (hu_zero : ∀ m : Fin k, ∑ j : Fin L, w j * u j m = 0)
    (i : Fin L) :
    ∑ j : Fin L, antitheticKernel w u η i j = 1 := by
  unfold antitheticKernel
  have hsplit : ∀ j : Fin L,
      w j * (1 - η * ∑ m : Fin k, u i m * u j m) =
        w j - η * ∑ m : Fin k, u i m * (w j * u j m) := by
    intro j
    rw [mul_sub, mul_one, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hw_sum, Finset.sum_comm]
  have hzero : ∑ m : Fin k, ∑ j : Fin L, u i m * (w j * u j m) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.mul_sum, hu_zero m, mul_zero]
  rw [hzero, mul_zero, sub_zero]

/-- Exact detailed balance `w_i P_{ij} = w_j P_{ji}` of `antitheticKernel`. -/
theorem antitheticKernel_detailed_balance {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (i j : Fin L) :
    w i * antitheticKernel w u η i j = w j * antitheticKernel w u η j i := by
  unfold antitheticKernel
  have hsym : ∑ m : Fin k, u i m * u j m = ∑ m : Fin k, u j m * u i m :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hsym]
  ring

/-- Exact quadratic-form identity of `antitheticKernel`:
`∑_{i,j} w_i f_i P_{ij} f_j = (∑_i w_i f_i)² - η ∑_m (∑_i w_i f_i u_{im})²`. -/
theorem antitheticKernel_quadForm_eq {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (f : Fin L → ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, w i * f i * antitheticKernel w u η i j * f j =
      (∑ i : Fin L, w i * f i) ^ 2 -
        η * ∑ m : Fin k, (∑ i : Fin L, w i * f i * u i m) ^ 2 := by
  unfold antitheticKernel
  have hterm : ∀ i j : Fin L,
      w i * f i * (w j * (1 - η * ∑ m : Fin k, u i m * u j m)) * f j =
        (w i * f i) * (w j * f j) -
          η * ∑ m : Fin k, (w i * f i * u i m) * (w j * f j * u j m) := by
    intro i j
    calc
      w i * f i * (w j * (1 - η * ∑ m : Fin k, u i m * u j m)) * f j
        = (w i * f i) * (w j * f j) -
            (η * w i * f i * w j * f j) * ∑ m : Fin k, u i m * u j m := by ring
      _ = (w i * f i) * (w j * f j) -
            ∑ m : Fin k, η * ((w i * f i * u i m) * (w j * f j * u j m)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = (w i * f i) * (w j * f j) -
            η * ∑ m : Fin k, (w i * f i * u i m) * (w j * f j * u j m) := by
          rw [← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · rw [sq, Finset.sum_mul]
  · congr 1
    calc
      ∑ i : Fin L, ∑ j : Fin L, ∑ m : Fin k, (w i * f i * u i m) * (w j * f j * u j m)
        = ∑ i : Fin L, ∑ m : Fin k, ∑ j : Fin L, (w i * f i * u i m) * (w j * f j * u j m) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m : Fin k, ∑ i : Fin L, ∑ j : Fin L, (w i * f i * u i m) * (w j * f j * u j m) :=
            Finset.sum_comm
      _ = ∑ m : Fin k, (∑ i : Fin L, w i * f i * u i m) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]

/-- Loewner / quadratic-form variance dominance of `antitheticKernel` over i.i.d. Boltzmann draws:
`⟨f, P f⟩_w ≤ (𝔼_w[f])²` for all observables `f` and `η ≥ 0`. -/
theorem antitheticKernel_variance_dominance {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (hη0 : 0 ≤ η) (f : Fin L → ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, w i * f i * antitheticKernel w u η i j * f j ≤
      (∑ i : Fin L, w i * f i) ^ 2 := by
  rw [antitheticKernel_quadForm_eq]
  have hnn : 0 ≤ η * ∑ m : Fin k, (∑ i : Fin L, w i * f i * u i m) ^ 2 :=
    mul_nonneg hη0 (Finset.sum_nonneg fun m _ => sq_nonneg _)
  linarith

/-- Corollary: the lag-1 autocovariance under `antitheticKernel` is non-positive for every
observable `f` when `∑ w_i = 1` and `η ≥ 0`. -/
theorem antitheticKernel_lag1_cov_nonpos {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (hw_sum : ∑ i : Fin L, w i = 1) (hη0 : 0 ≤ η) (f : Fin L → ℝ) :
    let μf := ∑ i : Fin L, w i * f i
    ∑ i : Fin L, ∑ j : Fin L, w i * (f i - μf) * antitheticKernel w u η i j * (f j - μf) ≤ 0 := by
  intro μf
  have hmean : ∑ i : Fin L, w i * (f i - μf) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  have hdom := antitheticKernel_variance_dominance w u η hη0 (fun i => f i - μf)
  simpa [hmean] using hdom

/-! ## Section 3: Fixed-Origin `j = 0` Window Counterexample & Random-Origin Restoration -/

/-- Fixed-origin `j = 0`, length `L = 2` Boltzmann window transition probability from `z` to `y`
over the window `{z, Phi z}`. -/
def fixedOriginWindow2 {α : Type*} [DecidableEq α] (Phi : α → α) (H : α → ℝ) (z y : α) : ℝ :=
  let w0 := Real.exp (-H z)
  let w1 := Real.exp (-H (Phi z))
  let Z := w0 + w1
  (if y = z then w0 / Z else 0) + (if y = Phi z then w1 / Z else 0)

/-- **Fixed-origin `j = 0` window counterexample (`L = 2`)**:
Whenever `z₁ = Phi z₀` satisfies `H(z₁) ≠ H(z₀)` and `Phi(z₁) ≠ z₀`, fixed-origin Boltzmann
window selection without random origin `J ~ Unif{0, 1}` strictly violates Boltzmann detailed
balance between `z₀` and `z₁`. -/
theorem fixedOriginWindow2_violates_detailed_balance {α : Type*} [DecidableEq α]
    (Phi : α → α) (H : α → ℝ) (z₀ : α)
    (hH : H (Phi z₀) ≠ H z₀) (hPhi : Phi (Phi z₀) ≠ z₀) :
    Real.exp (-H z₀) * fixedOriginWindow2 Phi H z₀ (Phi z₀) ≠
      Real.exp (-H (Phi z₀)) * fixedOriginWindow2 Phi H (Phi z₀) z₀ := by
  have hne : Phi z₀ ≠ z₀ := fun heq => hH (congrArg H heq)
  have hne' : z₀ ≠ Phi z₀ := Ne.symm hne
  have hPhi' : z₀ ≠ Phi (Phi z₀) := Ne.symm hPhi
  have hback : fixedOriginWindow2 Phi H (Phi z₀) z₀ = 0 := by
    simp [fixedOriginWindow2, hne', hPhi']
  have hfwd_pos : 0 < Real.exp (-H z₀) * fixedOriginWindow2 Phi H z₀ (Phi z₀) := by
    simp only [fixedOriginWindow2, hne, ite_false, ite_true, zero_add]
    have hZ : 0 < Real.exp (-H z₀) + Real.exp (-H (Phi z₀)) := by positivity
    positivity
  rw [hback, mul_zero]
  exact ne_of_gt hfwd_pos

/-- Concrete witness on `ℝ × ℝ` showing fixed-origin `L = 2` window selection fails detailed
balance for a bijective translation `Phi(q, p) = (q + 1, p)` and quadratic energy `H(q, p) = q²`. -/
theorem fixedOriginWindow2_concrete_counterexample :
    ∃ (Phi : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ),
      Function.Bijective Phi ∧
      H (Phi z₀) ≠ H z₀ ∧
      Phi (Phi z₀) ≠ z₀ ∧
      Real.exp (-H z₀) * fixedOriginWindow2 Phi H z₀ (Phi z₀) ≠
        Real.exp (-H (Phi z₀)) * fixedOriginWindow2 Phi H (Phi z₀) z₀ := by
  let Phi : ℝ × ℝ → ℝ × ℝ := fun qp => (qp.1 + 1, qp.2)
  let H : ℝ × ℝ → ℝ := fun qp => qp.1 ^ 2
  let z₀ : ℝ × ℝ := (0, 0)
  have hbij : Function.Bijective Phi :=
    Function.bijective_iff_has_inverse.2
      ⟨fun qp => (qp.1 - 1, qp.2),
        fun ⟨q, p⟩ => by simp [Phi],
        fun ⟨q, p⟩ => by simp [Phi]⟩
  have hH : H (Phi z₀) ≠ H z₀ := by norm_num [Phi, H, z₀]
  have hPhi : Phi (Phi z₀) ≠ z₀ := by
    intro h
    have h1 := congrArg Prod.fst h
    norm_num [Phi, z₀] at h1
  exact ⟨Phi, H, z₀, hbij, hH, hPhi,
    fixedOriginWindow2_violates_detailed_balance Phi H z₀ hH hPhi⟩

/-- Random-origin `J ~ Unif{0, 1}`, length `L = 2` Boltzmann window transition probability:
with probability `1/2` selects from `{z, Phi z}` (`J = 0`) and with probability `1/2` selects
from `{PhiInv z, z}` (`J = 1`). -/
def randomOriginWindow2 {α : Type*} [DecidableEq α]
    (Phi PhiInv : α → α) (H : α → ℝ) (z y : α) : ℝ :=
  (1 / 2 : ℝ) * fixedOriginWindow2 Phi H z y +
    (1 / 2 : ℝ) * fixedOriginWindow2 PhiInv H z y

/-- Random-origin `J ~ Unif{0, 1}` restores exact Boltzmann detailed balance for every
invertible map `(Phi, PhiInv)`. -/
theorem randomOriginWindow2_detailed_balance {α : Type*} [DecidableEq α]
    (Phi PhiInv : α → α) (hLeft : ∀ z, PhiInv (Phi z) = z) (hRight : ∀ z, Phi (PhiInv z) = z)
    (H : α → ℝ) (z y : α) :
    Real.exp (-H z) * randomOriginWindow2 Phi PhiInv H z y =
      Real.exp (-H y) * randomOriginWindow2 Phi PhiInv H y z := by
  by_cases hzy : y = z
  · subst hzy; rfl
  · have hyz : z ≠ y := Ne.symm hzy
    have hiff1 : y = Phi z ↔ z = PhiInv y :=
      ⟨fun h => by rw [h, hLeft], fun h => by rw [h, hRight]⟩
    have hiff2 : y = PhiInv z ↔ z = Phi y :=
      ⟨fun h => by rw [h, hRight], fun h => by rw [h, hLeft]⟩
    simp only [randomOriginWindow2, fixedOriginWindow2, hzy, hyz, ite_false, zero_add]
    by_cases h1 : y = Phi z <;> by_cases h2 : y = PhiInv z
    · have h1' : z = PhiInv y := hiff1.mp h1
      have h2' : z = Phi y := hiff2.mp h2
      rw [← h1, ← h2, ← h1', ← h2']
      simp only [ite_true]
      rw [show Real.exp (-H z) + Real.exp (-H y) = Real.exp (-H y) + Real.exp (-H z) from
        add_comm _ _]
      ring
    · have h1' : z = PhiInv y := hiff1.mp h1
      have h2' : ¬ (z = Phi y) := fun hc => h2 (hiff2.mpr hc)
      simp only [h2, h2', ite_false, mul_zero, add_zero, zero_add]
      rw [← h1, ← h1']
      simp only [ite_true]
      rw [show Real.exp (-H z) + Real.exp (-H y) = Real.exp (-H y) + Real.exp (-H z) from
        add_comm _ _]
      ring
    · have h1' : ¬ (z = PhiInv y) := fun hc => h1 (hiff1.mpr hc)
      have h2' : z = Phi y := hiff2.mp h2
      simp only [h1, h1', ite_false, mul_zero, add_zero, zero_add]
      rw [← h2, ← h2']
      simp only [ite_true]
      rw [show Real.exp (-H z) + Real.exp (-H y) = Real.exp (-H y) + Real.exp (-H z) from
        add_comm _ _]
      ring
    · have h1' : ¬ (z = PhiInv y) := fun hc => h1 (hiff1.mpr hc)
      have h2' : ¬ (z = Phi y) := fun hc => h2 (hiff2.mpr hc)
      simp [h1, h2, h1', h2']

end Cascade.SplitHarmonicWindow
