import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.OrderedSoftplus
import NumenomicsPPL.SoaReversibility
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.V010MixtureImhSuwaTodo
import NumenomicsPPL.V010OmelyanSymplectic
import NumenomicsPPL.V011TargetEssStopping

/-!
# `NumenomicsPPL.V011NeuralMcmc` — Neural MCMC Exactness (`H1`, `H5a`, `H4`)

Formalizes exact algebraic, geometric, and measure-theoretic soundness invariants for three
neural-accelerated MCMC kernels (`harlequin#88`):

## Section 1 — `H1`: Marginalized Defensive Mixture MH (`EpistemicBarker1NFE`)
* **Householder-Rotated Preconditioner `L = Q(V) diag(d)` (SPD Covariance `L Lᵀ`):**
  * Single reflection `householderApply`, `householderMat`: exact involution, inner-product
    and norm preservation, symmetry, orthogonality, `det H_v = -1`, and `|det H_v| = 1`
    (for `v ≠ 0`).
  * Finite product `householderProdMat V`, `householderProdApply V`: exact matrix-vector action,
    append homomorphism, transpose equals reverse product, orthogonality `Q(V)ᵀ Q(V) = I`,
    reverse-order inverse, `det Q(V) = (-1)^V.length`, and `|det Q(V)| = 1`.
  * Preconditioner `householderPrecond V d = Q(V) diag(d)` (`∀ j, 0 < d j`): exact inverse
    `L⁻¹ x = d⁻¹ ⊙ Q(V)ᵀ x`, transpose `Lᵀ g = d ⊙ Q(V)ᵀ g`, SPD covariance
    `L Lᵀ = Q(V) diag(d²) Q(V)ᵀ`, and exact `|det L| = ∏ d_j` and `log |det L| = ∑ log d_j`.
* **Barker Local Proposal & Sign-Flip Sampling Law:**
  * 1D Barker density `barker1DPdf s u = 2 φ(u) σ(s u)`: strict positivity, reflection
    symmetry `σ(s u) + σ(-s u) = 1`, exact unit integral `∫ barker1DPdf s u = 1`, exact
    log-density `log 2 - u² / 2 - log(2π) / 2 - softplus(-s u)`, and exact sign-flip sampling
    expectation equivalence.
  * `D`-dimensional Householder-preconditioned Barker local kernel `barkerLocalPdf V d s θ θ'`:
    strict positivity and exact unit normalization `∫ θ', barkerLocalPdf V d s θ θ' = 1`.
* **Marginalized `M`-Member Ensemble + State-Dependent Epistemic Gate `ε(θ) ∈ (0, 1)`:**
  * `epistemicGateWeight`, `ensembleMemberPdf`, `epistemicMixturePdf`, `mhAccept`, `mhKernel`:
    gate bounds, strict positivity, uniform OOD defensive minorization floor
    `ε_min * q_def ≤ q_mix`, general Bochner-integral and finite-state normalization to `1`,
    pointwise detailed balance, measure-theoretic integral detailed balance, full Markov MH
    kernel `π`-stationarity and `SoundRewrite` (valid for arbitrary `M ≥ 1` and arbitrary
    nonlinear state-dependent `ε(θ)`), plus finite-state detailed balance and invariance.
  * Negative control `epistemicMixture_asymmetric_eps_breaks_balance`: explicit 2-state
    counterexample proving that omitting the reverse epistemic factor `ε(θ')` or averaging
    per-component MH acceptances without the state-dependent gate factor strictly breaks
    detailed balance and `π`-invariance.

## Section 2 — `H5a`: Independent Multimodal Multiple-Try MH (`Indep-MTM`, `K`-Try Reuse)
* `imtmWeight`, `imtmPoolSum`, `imtmSelectProb`, `imtmAccept`: exact slot-replacement sum
  `imtmPoolSum w (Function.update y j x) = w x + ∑_{k ≠ j} w(y_k) > 0`, exact
  log-sum-exp log-acceptance identity, selection-probability normalization, and `(0, 1]` bounds.
* **Exact `K`-Try Detailed Balance & `π`-Invariance (Reused Auxiliary Pool):**
  * `imtm_swapped_pool_detailed_balance`: exact pointwise swapped-pool detailed balance for
    every `x, z`, every slot `j : Fin K`, and every auxiliary `(K-1)`-pool `y_{-j}`.
  * Finite-state `imtmFinKernel`: exact detailed balance, row stochasticity, and `π`-invariance.
  * General measure-theoretic `imtmKernel` on any `σ`-finite `(Θ, μ)` with strictly positive
    `π, q` and probability proposal `Q = q · μ` for any `K = m + 1 ≥ 1`:
    `IsMarkovKernel`, integral detailed balance via `measurePreserving_piFinSuccAbove` + Tonelli,
    exact `π`-stationarity, and `SoundRewrite`.
* Exact `K = 1` reduction to standard IMH (`imtmAccept_one_eq_imh`), conditional auxiliary-pool
  acceptance dominance (`imtmAccept_ge_imh_of_le` when `w(y_j) ≤ w(x)`), and explicit 2-state
  `K = 2` negative control (`imtm_wrong_reverse_denom_breaks_balance`) showing `K * w(x)` breaks
  balance and stationarity.

## Section 3 — `H4`: `FreezeGuard` Two-Phase Stationarity & Rotated Householder-HMC Invariance
* **Householder-Rotated HMC Leapfrog (`rotKickStep`, `rotDriftStep`, `rotLeapfrogStep`,
  `rotLeapfrogRollout`, `rotHmcKernel`):**
  * Exact momentum-flip time-reversibility (1-step and `n`-step rollout).
  * Exact Lebesgue phase-space volume preservation (composition of unit-determinant shears).
  * Exact whitened-coordinate conjugacy `Φ_{L,ε}^n(L u, p) = (L u', p')`, canonical symplectic
    2-form preservation in whitened coordinates (`HasFDerivAt` for differentiable `gradU` with
    symmetric Hessian), and `L`-adapted symplectic 2-form preservation in `(q, p)` coordinates
    (for invertible `L`).
  * Exact pointwise and phase-space integral Boltzmann detailed balance, and full rotated-HMC
    Markov kernel (`p ~ N(0, I_D)` refresh + `n`-step rollout + MH accept/reject) `π`-marginal
    invariance and `SoundRewrite`.
* **`FreezeGuard` Two-Phase Stationarity:**
  * Conditional and unconditional `T`-step `π`-invariance, `SoundRewrite`, unbiased Monte Carlo
    expectations (marginal and trajectory sample mean), and concrete specialization to frozen
    Householder-HMC tuples `(V*, d*, ε*, n*)`.
  * Negative control `postFreezeAdaptationLeakage_breaks_stationarity`: explicit 2-state
    counterexample where every frozen kernel `K_θ` leaves `π = (2/3, 1/3)` invariant, yet
    state-dependent post-freeze parameter leakage strictly breaks `π`-stationarity.

## Section 4 — Concrete Non-Vacuity Witnesses (`H1`, `H5a`, `H4`)
* `witness_h1_householder_barker_epistemic_mixture`, `witness_h5a_indep_mtm`, and
  `witness_h4_freezeGuard_rotated_hmc`.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: `H1` — Marginalized Defensive Mixture MH (`EpistemicBarker1NFE`) -/

/-! ### 1.1 Exact `O(rD)` Householder-Rotated SPD Preconditioner `L = Q(V) diag(d)` -/

/-- Matrix-free `O(D)` Householder reflection `H_v(x) = x - (2 ⟨v, x⟩ / ‖v‖²) v`. -/
def householderApply {D : ℕ} (v x : Fin D → ℝ) : Fin D → ℝ :=
  x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v

/-- Matrix representation `H_v = I - (2 / ‖v‖²) v vᵀ` of a Householder reflection. -/
def householderMat {D : ℕ} (v : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

/-- Sequential matrix-free application of a list of Householder reflectors `V = [v₀, ..., v_{r-1}]`:
applies `H_{v₀}`, then `H_{v₁}`, ..., then `H_{v_{r-1}}`. -/
def householderProdApply {D : ℕ} : List (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], x => x
  | v :: vs, x => householderProdApply vs (householderApply v x)

/-- Product matrix `Q(V) = H_{v_{r-1}} ⋯ H_{v₀}` for a finite list of Householder vectors `V`. -/
def householderProdMat {D : ℕ} : List (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ
  | [] => 1
  | v :: vs => householderProdMat vs * householderMat v

/-- Householder-rotated SPD preconditioner factor `L = Q(V) diag(d)`. -/
def householderPrecond {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  householderProdMat V * Matrix.diagonal d

/-- Explicit matrix inverse formula `L⁻¹ = diag(d⁻¹) Q(V)ᵀ`. -/
def householderPrecondInv {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun j => (d j)⁻¹) * (householderProdMat V)ᵀ

private lemma dotProduct_self_pos_of_ne_zero {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨k, hk⟩ : ∃ k : Fin D, v k ≠ 0 := Function.ne_iff.mp hv
  unfold dotProduct
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

theorem householderMat_mulVec {D : ℕ} (v x : Fin D → ℝ) :
    householderMat v *ᵥ x = householderApply v x := by
  rw [householderMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [householderApply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    Matrix.vecMulVec_apply, dotProduct]
  have hsum : (∑ j : Fin D, v i * v j * x j) = v i * ∑ j : Fin D, v j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem householderApply_involutive {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x : Fin D → ℝ) :
    householderApply v (householderApply v x) = x := by
  have hvv : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'
  have hdot : v ⬝ᵥ householderApply v x = -(v ⬝ᵥ x) := by
    unfold householderApply
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    field_simp [hvv]
    ring
  have hstep : householderApply v (householderApply v x) =
      householderApply v x - (2 * (v ⬝ᵥ householderApply v x) / (v ⬝ᵥ v)) • v := rfl
  rw [hstep, hdot]
  ext i
  simp only [householderApply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem householderApply_dotProduct {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x y : Fin D → ℝ) :
    householderApply v x ⬝ᵥ householderApply v y = x ⬝ᵥ y := by
  have hvv : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'
  unfold householderApply
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsym : x ⬝ᵥ v = v ⬝ᵥ x := dotProduct_comm x v
  rw [hsym]
  field_simp [hvv]
  ring

theorem householderApply_norm_sq {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x : Fin D → ℝ) :
    householderApply v x ⬝ᵥ householderApply v x = x ⬝ᵥ x :=
  householderApply_dotProduct hv x x

theorem householderMat_symm {D : ℕ} (v : Fin D → ℝ) :
    (householderMat v)ᵀ = householderMat v := by
  ext i j
  simp [householderMat, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    eq_comm, mul_comm]

theorem householderMat_mul_self {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    householderMat v * householderMat v = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, householderMat_mulVec, householderMat_mulVec,
    householderApply_involutive hv, Matrix.one_mulVec]

theorem householderMat_orthogonal {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    (householderMat v)ᵀ * householderMat v = 1 := by
  rw [householderMat_symm, householderMat_mul_self hv]

theorem householderMat_det {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    (householderMat v).det = -1 := by
  have hvv : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'
  let A : Matrix (Fin D) (Fin 1) ℝ := Matrix.of fun i _ => -(2 / (v ⬝ᵥ v)) * v i
  let B : Matrix (Fin 1) (Fin D) ℝ := Matrix.of fun _ j => v j
  have hAB : householderMat v = 1 + A * B := by
    ext i j
    simp only [householderMat, A, B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, smul_eq_mul]
    ring
  have hBA : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + B * A) 0 0 = -1 := by
    simp only [B, A, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply]
    have hsum : (∑ k : Fin D, v k * (-(2 / (v ⬝ᵥ v)) * v k)) =
        -(2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    field_simp [hvv]
    ring
  rw [hAB, Matrix.det_one_add_mul_comm, Matrix.det_fin_one, hBA]

theorem householderMat_abs_det {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    |(householderMat v).det| = 1 := by
  rw [householderMat_det hv, abs_neg, abs_one]

theorem householderProdMat_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (x : Fin D → ℝ) :
    householderProdMat V *ᵥ x = householderProdApply V x := by
  induction V generalizing x with
  | nil => simp [householderProdMat, householderProdApply]
  | cons v vs ih =>
    simp only [householderProdMat, householderProdApply]
    rw [← Matrix.mulVec_mulVec, householderMat_mulVec, ih]

theorem householderProdMat_append {D : ℕ} (V₁ V₂ : List (Fin D → ℝ)) :
    householderProdMat (V₁ ++ V₂) = householderProdMat V₂ * householderProdMat V₁ := by
  induction V₁ with
  | nil => simp [householderProdMat]
  | cons v vs ih =>
    simp only [List.cons_append, householderProdMat, ih, Matrix.mul_assoc]

theorem householderProdMat_transpose {D : ℕ} (V : List (Fin D → ℝ)) :
    (householderProdMat V)ᵀ = householderProdMat V.reverse := by
  induction V with
  | nil => simp [householderProdMat]
  | cons v vs ih =>
    simp only [householderProdMat, List.reverse_cons, householderProdMat_append,
      Matrix.transpose_mul, ih, householderMat_symm, Matrix.one_mul]

theorem householderProdMat_orthogonal {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    (householderProdMat V)ᵀ * householderProdMat V = 1 := by
  induction V with
  | nil => simp [householderProdMat]
  | cons v vs ih =>
    have hv : v ≠ 0 := hV v (by simp)
    have hvs : ∀ w ∈ vs, w ≠ 0 := fun w hw => hV w (by simp [hw])
    simp only [householderProdMat, Matrix.transpose_mul]
    calc
      (householderMat v)ᵀ * (householderProdMat vs)ᵀ * (householderProdMat vs * householderMat v)
          = (householderMat v)ᵀ * ((householderProdMat vs)ᵀ * householderProdMat vs) *
              householderMat v := by simp only [Matrix.mul_assoc]
      _ = (householderMat v)ᵀ * householderMat v := by rw [ih hvs, Matrix.mul_one]
      _ = 1 := householderMat_orthogonal hv

theorem householderProdApply_reverse_inv {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) (x : Fin D → ℝ) :
    householderProdApply V.reverse (householderProdApply V x) = x := by
  rw [← householderProdMat_mulVec, ← householderProdMat_mulVec, Matrix.mulVec_mulVec,
    ← householderProdMat_transpose, householderProdMat_orthogonal V hV, Matrix.one_mulVec]

theorem householderProdMat_det {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    (householderProdMat V).det = (-1 : ℝ) ^ V.length := by
  induction V with
  | nil => simp [householderProdMat]
  | cons v vs ih =>
    have hv : v ≠ 0 := hV v (by simp)
    have hvs : ∀ w ∈ vs, w ≠ 0 := fun w hw => hV w (by simp [hw])
    simp only [householderProdMat, List.length_cons, Matrix.det_mul,
      ih hvs, householderMat_det hv, pow_succ]

theorem householderProdMat_abs_det {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    |(householderProdMat V).det| = 1 := by
  rw [householderProdMat_det V hV, abs_pow, abs_neg, abs_one, one_pow]

theorem householderPrecond_mul_inv {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    householderPrecond V d * householderPrecondInv V d = 1 ∧
      householderPrecondInv V d * householderPrecond V d = 1 := by
  have hQ : (householderProdMat V)ᵀ * householderProdMat V = 1 :=
    householderProdMat_orthogonal V hV
  have hQQ : householderProdMat V * (householderProdMat V)ᵀ = 1 := mul_eq_one_comm.mp hQ
  have hDD₁ : Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := by
      funext j; exact mul_inv_cancel₀ (hd j).ne'
    rw [h1, Matrix.diagonal_one]
  have hDD₂ : Matrix.diagonal (fun j => (d j)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => (d j)⁻¹ * d j) = fun _ => (1 : ℝ) := by
      funext j; exact inv_mul_cancel₀ (hd j).ne'
    rw [h1, Matrix.diagonal_one]
  constructor
  · unfold householderPrecond householderPrecondInv
    calc
      householderProdMat V * Matrix.diagonal d *
          (Matrix.diagonal (fun j => (d j)⁻¹) * (householderProdMat V)ᵀ)
          = householderProdMat V * (Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹)) *
              (householderProdMat V)ᵀ := by simp only [Matrix.mul_assoc]
      _ = householderProdMat V * (householderProdMat V)ᵀ := by rw [hDD₁, Matrix.mul_one]
      _ = 1 := hQQ
  · unfold householderPrecond householderPrecondInv
    calc
      Matrix.diagonal (fun j => (d j)⁻¹) * (householderProdMat V)ᵀ *
          (householderProdMat V * Matrix.diagonal d)
          = Matrix.diagonal (fun j => (d j)⁻¹) *
              ((householderProdMat V)ᵀ * householderProdMat V) * Matrix.diagonal d := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (d j)⁻¹) * Matrix.diagonal d := by rw [hQ, Matrix.mul_one]
      _ = 1 := hDD₂

theorem householderPrecond_inv_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) (x : Fin D → ℝ) :
    (householderPrecond V d)⁻¹ *ᵥ x =
      fun j => (d j)⁻¹ * householderProdApply V.reverse x j := by
  have hinv : (householderPrecond V d)⁻¹ = householderPrecondInv V d :=
    Matrix.inv_eq_right_inv (householderPrecond_mul_inv V d hV hd).1
  rw [hinv]
  unfold householderPrecondInv
  rw [← Matrix.mulVec_mulVec, householderProdMat_transpose, householderProdMat_mulVec]
  ext j
  simp [Matrix.mulVec_diagonal]

theorem householderPrecond_transpose_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (g : Fin D → ℝ) :
    (householderPrecond V d)ᵀ *ᵥ g =
      fun j => d j * householderProdApply V.reverse g j := by
  unfold householderPrecond
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
    householderProdMat_transpose, householderProdMat_mulVec]
  ext j
  simp [Matrix.mulVec_diagonal]

theorem householderPrecond_cov_eq_and_posDef {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    householderPrecond V d * (householderPrecond V d)ᵀ =
        householderProdMat V * Matrix.diagonal (fun j => (d j) ^ 2) * (householderProdMat V)ᵀ ∧
      (householderPrecond V d * (householderPrecond V d)ᵀ).PosDef := by
  have heq : householderPrecond V d * (householderPrecond V d)ᵀ =
      householderProdMat V * Matrix.diagonal (fun j => (d j) ^ 2) * (householderProdMat V)ᵀ := by
    unfold householderPrecond
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
    have hsq : (fun j => d j * d j) = fun j => (d j) ^ 2 := by funext j; ring
    rw [hsq, ← Matrix.mul_assoc]
  refine ⟨heq, ?_⟩
  rw [heq, Matrix.posDef_iff_dotProduct_mulVec]
  have hQ : (householderProdMat V)ᵀ * householderProdMat V = 1 :=
    householderProdMat_orthogonal V hV
  have hQQ : householderProdMat V * (householderProdMat V)ᵀ = 1 := mul_eq_one_comm.mp hQ
  refine ⟨?_, ?_⟩
  · show (householderProdMat V * Matrix.diagonal (fun j => (d j) ^ 2) * (householderProdMat V)ᵀ)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · intro x hx
    set z := (householderProdMat V)ᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      calc
        x = (1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (householderProdMat V * (householderProdMat V)ᵀ) *ᵥ x := by rw [hQQ]
        _ = householderProdMat V *ᵥ z := by rw [Matrix.mulVec_mulVec]
        _ = householderProdMat V *ᵥ 0 := by rw [hz0]
        _ = 0 := Matrix.mulVec_zero _
    have hquad : star x ⬝ᵥ
        (householderProdMat V * Matrix.diagonal (fun j => (d j) ^ 2) * (householderProdMat V)ᵀ) *ᵥ x =
        ∑ j : Fin D, (d j) ^ 2 * (z j) ^ 2 := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec]
      change z ⬝ᵥ (Matrix.diagonal (fun j => (d j) ^ 2) *ᵥ z) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, z j₀ ≠ 0 := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (pow_pos (hd j₀) 2) (sq_pos_of_ne_zero hj₀)⟩

theorem householderPrecond_abs_det_and_logAbsDet {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    |(householderPrecond V d).det| = (∏ j : Fin D, d j) ∧
      Real.log |(householderPrecond V d).det| = ∑ j : Fin D, Real.log (d j) := by
  have habs : |(householderPrecond V d).det| = ∏ j : Fin D, d j := by
    unfold householderPrecond
    rw [Matrix.det_mul, abs_mul, householderProdMat_abs_det V hV, one_mul, Matrix.det_diagonal,
      abs_of_pos (Finset.prod_pos fun j _ => hd j)]
  refine ⟨habs, ?_⟩
  rw [habs, Real.log_prod fun j _ => (hd j).ne']

/-! ### 1.2 Barker Local Proposal Normalization & Sign-Flip Sampling Law -/

/-- 1D Barker proposal density `q_s^Barker(u) = 2 φ(u) σ(s u)` where `φ = N(0, 1)` and
`σ(t) = (1 + exp(-t))⁻¹`. -/
def barker1DPdf (s u : ℝ) : ℝ :=
  2 * ProbabilityTheory.gaussianPDFReal 0 1 u * sigmoidSp (s * u)

/-- `D`-dimensional Householder-preconditioned Barker local proposal density
`q_loc(θ' | θ) = (∏_j q_{s_j}^Barker((L⁻¹(θ' - θ))_j)) / ∏_j d_j`. -/
def barkerLocalPdf {D : ℕ} (V : List (Fin D → ℝ)) (d s θ θ' : Fin D → ℝ) : ℝ :=
  (∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ (θ' - θ)) j)) /
    (∏ j : Fin D, d j)

theorem barker1DPdf_pos (s u : ℝ) : 0 < barker1DPdf s u := by
  unfold barker1DPdf
  exact mul_pos (mul_pos (by norm_num)
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero))
    (sigmoidSp_pos (s * u))

theorem barker_sigmoid_reflect (s u : ℝ) :
    sigmoidSp (s * u) + sigmoidSp (s * (-u)) = 1 := by
  unfold sigmoidSp
  have h1 : 0 < 1 + Real.exp (-(s * u)) := by linarith [Real.exp_pos (-(s * u))]
  have h2 : 0 < 1 + Real.exp (-(s * (-u))) := by linarith [Real.exp_pos (-(s * (-u)))]
  have hexp : Real.exp (-(s * (-u))) = (Real.exp (-(s * u)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  have hepos : Real.exp (-(s * u)) ≠ 0 := (Real.exp_pos _).ne'
  rw [hexp]
  field_simp [h1.ne', h2.ne', hepos]
  ring

private lemma gaussianPDFReal_std_even (u : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 (-u) = ProbabilityTheory.gaussianPDFReal 0 1 u := by
  simp [ProbabilityTheory.gaussianPDFReal]

private lemma integrable_barker1DPdf (s : ℝ) :
    Integrable (barker1DPdf s) (volume : Measure ℝ) := by
  have hφ_int : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) (volume : Measure ℝ) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hsig_meas : Measurable (fun u : ℝ => sigmoidSp (s * u)) := by
    unfold sigmoidSp
    exact (measurable_const.add (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg)).inv
  refine Integrable.mono' (hφ_int.const_mul 2)
    (((hφ_int.aestronglyMeasurable.const_mul 2).mul hsig_meas.aestronglyMeasurable)) ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (barker1DPdf_pos s u).le]
  unfold barker1DPdf
  have hφ_nn : 0 ≤ 2 * ProbabilityTheory.gaussianPDFReal 0 1 u :=
    mul_nonneg (by norm_num) (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)
  exact mul_le_of_le_one_right hφ_nn (sigmoidSp_lt_one (s * u)).le

theorem barker1DPdf_integral_eq_one (s : ℝ) :
    ∫ u : ℝ, barker1DPdf s u = 1 := by
  have hint := integrable_barker1DPdf s
  have hint_neg : Integrable (fun u : ℝ => barker1DPdf s (-u)) (volume : Measure ℝ) :=
    hint.comp_neg
  have hneg_eq : ∫ u : ℝ, barker1DPdf s (-u) = ∫ u : ℝ, barker1DPdf s u :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (barker1DPdf s)
  have hsum : ∫ u : ℝ, (barker1DPdf s u + barker1DPdf s (-u)) = 2 := by
    have hpt : ∀ u : ℝ, barker1DPdf s u + barker1DPdf s (-u) =
        2 * ProbabilityTheory.gaussianPDFReal 0 1 u := by
      intro u
      unfold barker1DPdf
      rw [gaussianPDFReal_std_even u, ← mul_add, barker_sigmoid_reflect s u, mul_one]
    simp_rw [hpt]
    rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      mul_one]
  rw [integral_add hint hint_neg, hneg_eq] at hsum
  linarith

/-- Exact log-density of 1D Barker matching `_log_q_local_all`:
`log q_s^Barker(u) = log 2 - u² / 2 - (1 / 2) log(2π) - softplus(-s u)`. -/
theorem barker1DPdf_log_eq (s u : ℝ) :
    Real.log (barker1DPdf s u) =
      Real.log 2 - (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) -
        softplus (-(s * u)) := by
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 u :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero
  have hsig_pos : 0 < sigmoidSp (s * u) := sigmoidSp_pos (s * u)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold barker1DPdf
  rw [Real.log_mul (mul_pos (by norm_num) hφ_pos).ne' hsig_pos.ne',
    Real.log_mul (by norm_num) hφ_pos.ne', log_sigmoidSp_eq_neg_softplus_neg]
  have hφ_eq : ProbabilityTheory.gaussianPDFReal 0 1 u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    congr 2; ring
  rw [hφ_eq, Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp]
  ring

/-- **Exact 1D Barker Sign-Flip Sampling Expectation Equivalence:**
Drawing `Z ~ N(0, 1)` and accepting `Z` with probability `σ(s Z)` else flipping to `-Z`
induces the exact 1D Barker law `barker1DPdf s`. -/
theorem barker1D_signFlip_expectation (s : ℝ) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable (fun u : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 u * |h u|)
      (volume : Measure ℝ)) :
    ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 u *
        (sigmoidSp (s * u) * h u + (1 - sigmoidSp (s * u)) * h (-u)) =
      ∫ u : ℝ, h u * barker1DPdf s u := by
  let f1 : ℝ → ℝ := fun u => ProbabilityTheory.gaussianPDFReal 0 1 u * sigmoidSp (s * u) * h u
  have hφ_meas : Measurable (ProbabilityTheory.gaussianPDFReal 0 1) :=
    ProbabilityTheory.measurable_gaussianPDFReal 0 1
  have hsig_meas : Measurable (fun u : ℝ => sigmoidSp (s * u)) := by
    unfold sigmoidSp
    exact (measurable_const.add (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg)).inv
  have hf1_int : Integrable f1 (volume : Measure ℝ) := by
    refine Integrable.mono' hh_int ((hφ_meas.mul hsig_meas).mul hh_meas).aestronglyMeasurable ?_
    filter_upwards with u
    have hφ_nn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u
    have hs_nn := (sigmoidSp_pos (s * u)).le
    have hs_le := (sigmoidSp_lt_one (s * u)).le
    simp only [f1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hs_nn]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hφ_nn hs_le) (abs_nonneg _)
  have hf2_int : Integrable (fun u : ℝ => f1 (-u)) (volume : Measure ℝ) := hf1_int.comp_neg
  have hsplit : ∀ u : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 u *
        (sigmoidSp (s * u) * h u + (1 - sigmoidSp (s * u)) * h (-u)) = f1 u + f1 (-u) := by
    intro u
    have hcompl : 1 - sigmoidSp (s * u) = sigmoidSp (s * (-u)) := by
      linarith [barker_sigmoid_reflect s u]
    simp only [f1, hcompl, gaussianPDFReal_std_even u]
    ring
  have hneg_f1 : ∫ u : ℝ, f1 (-u) = ∫ u : ℝ, f1 u :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding f1
  simp_rw [hsplit]
  rw [integral_add hf1_int hf2_int, hneg_f1, ← integral_add hf1_int hf1_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [f1, barker1DPdf]
  ring

theorem barkerLocalPdf_pos {D : ℕ} (V : List (Fin D → ℝ)) (d s θ θ' : Fin D → ℝ)
    (hd : ∀ j, 0 < d j) :
    0 < barkerLocalPdf V d s θ θ' := by
  unfold barkerLocalPdf
  exact div_pos (Finset.prod_pos fun j _ => barker1DPdf_pos _ _)
    (Finset.prod_pos fun j _ => hd j)

/-- **Exact `D`-Dimensional Householder-Preconditioned Barker Normalization:**
For any nonzero Householder list `V`, strictly positive scales `d > 0`, score vector `s`, and
base point `θ`, `∫ θ', barkerLocalPdf V d s θ θ' = 1`. -/
theorem barkerLocalPdf_integral_eq_one {D : ℕ} (V : List (Fin D → ℝ)) (d s θ : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    ∫ θ' : Fin D → ℝ, barkerLocalPdf V d s θ θ' = 1 := by
  have hdet_abs : |(householderPrecond V d).det| = ∏ j : Fin D, d j :=
    (householderPrecond_abs_det_and_logAbsDet V d hV hd).1
  have hprod_pos : 0 < ∏ j : Fin D, d j := Finset.prod_pos fun j _ => hd j
  have hdet_ne : (householderPrecond V d).det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs; linarith
  have hinv_eq : householderPrecondInv V d * householderPrecond V d = 1 :=
    (householderPrecond_mul_inv V d hV hd).2
  let Llin : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ) := Matrix.mulVecLin (householderPrecond V d)
  have hLdet : LinearMap.det Llin ≠ 0 := by
    dsimp only [Llin]; rwa [Matrix.det_mulVecLin]
  have hmap : Measure.map (fun u : Fin D → ℝ => householderPrecond V d *ᵥ u)
      (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal |(householderPrecond V d).det|⁻¹ • (volume : Measure (Fin D → ℝ)) := by
    have hL_eq : (Llin : (Fin D → ℝ) → (Fin D → ℝ)) = fun u => householderPrecond V d *ᵥ u := rfl
    have h := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hLdet
      (volume : Measure (Fin D → ℝ))
    rw [hL_eq, Matrix.det_mulVecLin, abs_inv] at h
    exact h
  have hL_cont : Continuous (fun u : Fin D → ℝ => householderPrecond V d *ᵥ u) :=
    LinearMap.continuous_of_finiteDimensional Llin
  have hL_inv_cont : Continuous (fun y : Fin D → ℝ => householderPrecondInv V d *ᵥ y) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (householderPrecondInv V d))
  have hL_emb : MeasurableEmbedding (fun u : Fin D → ℝ => householderPrecond V d *ᵥ u) := by
    refine (Homeomorph.mk
      ⟨fun u => householderPrecond V d *ᵥ u, fun y => householderPrecondInv V d *ᵥ y,
        fun u => by
          change householderPrecondInv V d *ᵥ (householderPrecond V d *ᵥ u) = u
          rw [Matrix.mulVec_mulVec, hinv_eq, Matrix.one_mulVec],
        fun y => by
          change householderPrecond V d *ᵥ (householderPrecondInv V d *ᵥ y) = y
          rw [Matrix.mulVec_mulVec, (householderPrecond_mul_inv V d hV hd).1,
            Matrix.one_mulVec]⟩
      hL_cont hL_inv_cont).measurableEmbedding
  have hshift : ∫ θ' : Fin D → ℝ, barkerLocalPdf V d s θ θ' =
      ∫ y : Fin D → ℝ,
        (∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ y) j)) /
          (∏ j : Fin D, d j) := by
    have htr := integral_add_right_eq_self (μ := (volume : Measure (Fin D → ℝ)))
      (fun y : Fin D → ℝ => barkerLocalPdf V d s θ y) θ
    rw [← htr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [barkerLocalPdf]
  rw [hshift, integral_div]
  have hchg := hL_emb.integral_map (μ := (volume : Measure (Fin D → ℝ)))
    (g := fun y : Fin D → ℝ =>
      ∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ y) j))
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
    hdet_abs, smul_eq_mul] at hchg
  have hcomp_simp : (fun u : Fin D → ℝ =>
      ∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ (householderPrecond V d *ᵥ u)) j)) =
      fun u => ∏ j : Fin D, barker1DPdf (s j) (u j) := by
    funext u
    rw [Matrix.mulVec_mulVec, hinv_eq, Matrix.one_mulVec]
  rw [hcomp_simp] at hchg
  have hprod_int : ∫ u : Fin D → ℝ, (∏ j : Fin D, barker1DPdf (s j) (u j)) = 1 := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun j (u : ℝ) => barker1DPdf (s j) u)]
    simp [barker1DPdf_integral_eq_one]
  rw [hprod_int] at hchg
  have hmain : ∫ y : Fin D → ℝ,
      (∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ y) j)) =
      ∏ j : Fin D, d j := by
    have hmul := congrArg (fun t => (∏ j : Fin D, d j) * t) hchg
    rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_one] at hmul
    exact hmul
  rw [hmain, div_self hprod_pos.ne']

/-! ### 1.3 Marginalized `M`-Member Ensemble + Global Mixture + Epistemic Gate `ε(θ) ∈ (0, 1)` -/

/-- State-dependent epistemic fallback gate weight
`ε(θ) = clamp(ε_min + (1 - ε_min) σ(β (u_epi(θ) - τ)), [ε_min, 1 - ε_min])`. -/
def epistemicGateWeight (epsMin β τ uEpi : ℝ) : ℝ :=
  max epsMin (min (1 - epsMin) (epsMin + (1 - epsMin) * sigmoidSp (β * (uEpi - τ))))

/-- Single ensemble member local+global proposal density
`q_m(θ' | θ) = (1 - γ) q_{loc,m}(θ' | θ) + γ q_{glob,m}(θ')`. -/
def ensembleMemberPdf {Θ : Type*} (γ : ℝ)
    (qLoc : Θ → Θ → ℝ) (qGlob : Θ → ℝ) (θ θ' : Θ) : ℝ :=
  (1 - γ) * qLoc θ θ' + γ * qGlob θ'

/-- Marginalized `M`-member ensemble + defensive fallback proposal density
`q_mix(θ' | θ) = (1 - ε(θ)) * ((1 / M) ∑_{m=1}^M q_m(θ' | θ)) + ε(θ) * q_def(θ' | θ)`. -/
def epistemicMixturePdf {Θ : Type*} {M : ℕ}
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ) : ℝ :=
  (1 - eps θ) * ((1 / (M : ℝ)) * ∑ m : Fin M, ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ') +
    eps θ * qDef θ θ'

/-- General state-dependent Metropolis–Hastings acceptance probability
`α(θ → θ') = min(1, (π(θ') q(θ | θ')) / (π(θ) q(θ' | θ)))`. -/
def mhAccept {Θ : Type*} (π : Θ → ℝ) (q : Θ → Θ → ℝ) (θ θ' : Θ) : ℝ :=
  min 1 ((π θ' * q θ' θ) / (π θ * q θ θ'))

/-- General measure-theoretic Metropolis–Hastings Markov kernel on `(Θ, μ)` with target density
`π` and state-dependent proposal transition density `q(θ' | θ) = q θ θ'`. -/
def mhKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q)) :
    Kernel Θ Θ where
  toFun θ :=
    μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) +
      (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ
  measurable' := by
    have hq_rev : Measurable (fun p : Θ × Θ => q p.2 p.1) :=
      hq_meas.comp measurable_swap
    have hα : Measurable (fun p : Θ × Θ => mhAccept π q p.1 p.2) := by
      unfold mhAccept
      exact measurable_const.min
        (((hπ_meas.comp measurable_snd).mul hq_rev).div
          ((hπ_meas.comp measurable_fst).mul hq_meas))
    have hkern : Measurable (fun p : Θ × Θ => ENNReal.ofReal (q p.1 p.2 * mhAccept π q p.1 p.2)) :=
      (hq_meas.mul hα).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h1 : Measurable (fun θ : Θ =>
        (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S) := by
      have hrew : (fun θ : Θ =>
          (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S) =
          fun θ => ∫⁻ θ', S.indicator (fun θ' =>
            ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) θ' ∂μ := by
        funext θ
        rw [withDensity_apply _ hS, ← lintegral_indicator hS]
      rw [hrew]
      have hprod : Measurable (fun p : Θ × Θ =>
          S.indicator (fun θ' => ENNReal.ofReal (q p.1 θ' * mhAccept π q p.1 θ')) p.2) := by
        have hset : MeasurableSet ((Set.univ : Set Θ) ×ˢ S) := MeasurableSet.univ.prod hS
        have heq : (fun p : Θ × Θ =>
            S.indicator (fun θ' => ENNReal.ofReal (q p.1 θ' * mhAccept π q p.1 θ')) p.2) =
            ((Set.univ : Set Θ) ×ˢ S).indicator (fun p : Θ × Θ =>
              ENNReal.ofReal (q p.1 p.2 * mhAccept π q p.1 p.2)) := by
          ext ⟨θ, θ'⟩
          by_cases hmem : θ' ∈ S <;> simp [hmem]
        rw [heq]
        exact hkern.indicator hset
      exact hprod.lintegral_prod_right'
    have hacc_tot : Measurable (fun θ : Θ =>
        ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) :=
      hkern.lintegral_prod_right'
    have h2 : Measurable (fun θ : Θ =>
        ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) := by
      have hrew : (fun θ : Θ =>
          ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) =
          fun θ => (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) *
            S.indicator 1 θ := by
        funext θ
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact (measurable_const.sub hacc_tot).mul (measurable_const.indicator hS)
    have hsum : (fun θ : Θ =>
        (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) +
          (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) =
        fun θ =>
          (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S +
          ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S := by
      funext θ; simp
    rw [hsum]
    exact h1.add h2

/-- Finite-state Metropolis–Hastings transition matrix on `Fin N`. -/
def finMhKernel {N : ℕ} (π : Fin N → ℝ) (q : Fin N → Fin N → ℝ) (θ θ' : Fin N) : ℝ :=
  q θ θ' * mhAccept π q θ θ' +
    if θ' = θ then (1 - ∑ u : Fin N, q θ u * mhAccept π q θ u) else 0

theorem epistemicGateWeight_bounds {epsMin : ℝ} (hpos : 0 < epsMin) (hhalf : epsMin < 1 / 2)
    (β τ uEpi : ℝ) :
    epsMin ≤ epistemicGateWeight epsMin β τ uEpi ∧
      epistemicGateWeight epsMin β τ uEpi ≤ 1 - epsMin ∧
      0 < epistemicGateWeight epsMin β τ uEpi ∧
      epistemicGateWeight epsMin β τ uEpi < 1 := by
  unfold epistemicGateWeight
  have h1 : epsMin ≤ 1 - epsMin := by linarith
  have hlb : epsMin ≤ max epsMin
      (min (1 - epsMin) (epsMin + (1 - epsMin) * sigmoidSp (β * (uEpi - τ)))) := le_max_left _ _
  have hub : max epsMin
      (min (1 - epsMin) (epsMin + (1 - epsMin) * sigmoidSp (β * (uEpi - τ)))) ≤ 1 - epsMin :=
    max_le h1 (min_le_left _ _)
  exact ⟨hlb, hub, lt_of_lt_of_le hpos hlb, lt_of_le_of_lt hub (by linarith)⟩

theorem epistemicMixturePdf_pos {Θ : Type*} {M : ℕ} (hM : 0 < M)
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (heps0 : 0 < eps θ) (heps1 : eps θ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m, 0 ≤ qLoc m θ θ') (hGlob : ∀ m, 0 ≤ qGlob m θ')
    (hDef : 0 < qDef θ θ') :
    0 < epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' := by
  unfold epistemicMixturePdf ensembleMemberPdf
  have hmem_nn : 0 ≤ ∑ m : Fin M, ((1 - γ) * qLoc m θ θ' + γ * qGlob m θ') :=
    Finset.sum_nonneg fun m _ =>
      add_nonneg (mul_nonneg (by linarith) (hLoc m)) (mul_nonneg hγ0 (hGlob m))
  have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hens_nn : 0 ≤ (1 - eps θ) * ((1 / (M : ℝ)) *
      ∑ m : Fin M, ((1 - γ) * qLoc m θ θ' + γ * qGlob m θ')) :=
    mul_nonneg (by linarith) (mul_nonneg hM_nn hmem_nn)
  have hdef_pos : 0 < eps θ * qDef θ θ' := mul_pos heps0 hDef
  linarith

/-- **Uniform Defensive OOD Floor / Minorization (`H1`):**
Whenever `epsMin ≤ eps θ ≤ 1`, `epistemicMixturePdf` uniformly dominates `epsMin * qDef θ θ'`
regardless of how severely all `M` neural ensemble heads collapse out-of-distribution. -/
theorem epistemicMixturePdf_defensive_floor {Θ : Type*} {M : ℕ}
    (eps : Θ → ℝ) (epsMin γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (heps_lb : epsMin ≤ eps θ) (heps_ub : eps θ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m, 0 ≤ qLoc m θ θ') (hGlob : ∀ m, 0 ≤ qGlob m θ')
    (hDef : 0 ≤ qDef θ θ') :
    epsMin * qDef θ θ' ≤ epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' := by
  unfold epistemicMixturePdf ensembleMemberPdf
  have hmem_nn : 0 ≤ ∑ m : Fin M, ((1 - γ) * qLoc m θ θ' + γ * qGlob m θ') :=
    Finset.sum_nonneg fun m _ =>
      add_nonneg (mul_nonneg (by linarith) (hLoc m)) (mul_nonneg hγ0 (hGlob m))
  have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hens_nn : 0 ≤ (1 - eps θ) * ((1 / (M : ℝ)) *
      ∑ m : Fin M, ((1 - γ) * qLoc m θ θ' + γ * qGlob m θ')) :=
    mul_nonneg (by linarith) (mul_nonneg hM_nn hmem_nn)
  have hmul : epsMin * qDef θ θ' ≤ eps θ * qDef θ θ' :=
    mul_le_mul_of_nonneg_right heps_lb hDef
  linarith

theorem epistemicMixturePdf_integral_eq_one {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (μ : Measure Θ) (hM : 0 < M)
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ : Θ)
    (hLoc_int : ∀ m, Integrable (qLoc m θ) μ) (hLoc_one : ∀ m, ∫ θ', qLoc m θ θ' ∂μ = 1)
    (hGlob_int : ∀ m, Integrable (qGlob m) μ) (hGlob_one : ∀ m, ∫ θ', qGlob m θ' ∂μ = 1)
    (hDef_int : Integrable (qDef θ) μ) (hDef_one : ∫ θ', qDef θ θ' ∂μ = 1) :
    ∫ θ', epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' ∂μ = 1 := by
  have hmem_int : ∀ m : Fin M, Integrable (fun θ' => ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ') μ :=
    fun m => ((hLoc_int m).const_mul (1 - γ)).add ((hGlob_int m).const_mul γ)
  have hmem_one : ∀ m : Fin M, ∫ θ', ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ' ∂μ = 1 := by
    intro m
    unfold ensembleMemberPdf
    rw [integral_add ((hLoc_int m).const_mul (1 - γ)) ((hGlob_int m).const_mul γ),
      integral_const_mul, integral_const_mul, hLoc_one m, hGlob_one m]
    ring
  have hsum_int : Integrable (fun θ' =>
      ∑ m : Fin M, ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ') μ :=
    integrable_finsetSum Finset.univ fun m _ => hmem_int m
  have hens_int : Integrable (fun θ' =>
      (1 - eps θ) * ((1 / (M : ℝ)) *
        ∑ m : Fin M, ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ')) μ :=
    (hsum_int.const_mul (1 / (M : ℝ))).const_mul (1 - eps θ)
  unfold epistemicMixturePdf
  rw [integral_add hens_int (hDef_int.const_mul (eps θ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun m _ => hmem_int m)]
  simp_rw [hmem_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hDef_one]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]
  ring

theorem epistemicMixturePdf_fin_sum_eq_one {N M : ℕ} (hM : 0 < M)
    (eps : Fin N → ℝ) (γ : ℝ)
    (qLoc : Fin M → Fin N → Fin N → ℝ) (qGlob : Fin M → Fin N → ℝ) (qDef : Fin N → Fin N → ℝ)
    (θ : Fin N)
    (hLoc_one : ∀ m, ∑ θ' : Fin N, qLoc m θ θ' = 1)
    (hGlob_one : ∀ m, ∑ θ' : Fin N, qGlob m θ' = 1)
    (hDef_one : ∑ θ' : Fin N, qDef θ θ' = 1) :
    ∑ θ' : Fin N, epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' = 1 := by
  unfold epistemicMixturePdf ensembleMemberPdf
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  have hmem : ∀ m : Fin M, ∑ θ' : Fin N, ((1 - γ) * qLoc m θ θ' + γ * qGlob m θ') = 1 := by
    intro m
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hLoc_one m, hGlob_one m]
    ring
  simp_rw [hmem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hDef_one]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]
  ring

private lemma mul_min_one_div_symm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha'.le, mul_one, mul_div_cancel₀ _ ha'.ne']

/-- **Main `H1` Theorem (Pointwise Detailed Balance):**
For ANY `M ≥ 1`, ANY state-dependent epistemic fallback gate `ε : Θ → ℝ` (arbitrary nonlinear
dependence on `θ` or the ensemble), and ANY nonnegative target `π` and mixture components,
the marginalized defensive mixture MH acceptance ratio satisfies exact pointwise detailed
balance. -/
theorem epistemicMixture_mh_detailed_balance {Θ : Type*} {M : ℕ}
    (π : Θ → ℝ) (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (hπθ : 0 ≤ π θ) (hπθ' : 0 ≤ π θ')
    (hepsθ : 0 ≤ eps θ ∧ eps θ ≤ 1) (hepsθ' : 0 ≤ eps θ' ∧ eps θ' ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m x y, 0 ≤ qLoc m x y) (hGlob : ∀ m x, 0 ≤ qGlob m x)
    (hDef : ∀ x y, 0 ≤ qDef x y) :
    let qMix := epistemicMixturePdf eps γ qLoc qGlob qDef
    π θ * qMix θ θ' * mhAccept π qMix θ θ' = π θ' * qMix θ' θ * mhAccept π qMix θ' θ := by
  intro qMix
  have hq1 : 0 ≤ qMix θ θ' := by
    have := epistemicMixturePdf_defensive_floor eps 0 γ qLoc qGlob qDef θ θ'
      hepsθ.1 hepsθ.2 hγ0 hγ1 (fun m => hLoc m θ θ') (fun m => hGlob m θ') (hDef θ θ')
    linarith
  have hq2 : 0 ≤ qMix θ' θ := by
    have := epistemicMixturePdf_defensive_floor eps 0 γ qLoc qGlob qDef θ' θ
      hepsθ'.1 hepsθ'.2 hγ0 hγ1 (fun m => hLoc m θ' θ) (fun m => hGlob m θ) (hDef θ' θ)
    linarith
  unfold mhAccept
  rw [mul_min_one_div_symm (mul_nonneg hπθ hq1) (mul_nonneg hπθ' hq2),
    mul_min_one_div_symm (mul_nonneg hπθ' hq2) (mul_nonneg hπθ hq1), min_comm]

theorem mhKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_norm : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ = 1) :
    IsMarkovKernel (mhKernel μ π hπ_meas q hq_meas) := by
  refine ⟨fun θ => ⟨?_⟩⟩
  change (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) +
    (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) Set.univ = 1
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ θ), mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : (∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) ≤ 1 := by
    calc
      ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ
          ≤ ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ := by
            refine lintegral_mono fun θ' => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_right (hq_nn θ θ') (min_le_left _ _)
      _ = 1 := hq_norm θ
  exact add_tsub_cancel_of_le hle

/-- **General Measure-Theoretic MH Integral Detailed Balance:** -/
theorem mhKernel_integral_detailed_balance {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (f : Θ → Θ → ℝ≥0∞) (hf_meas : Measurable (Function.uncurry f)) :
    ∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * f θ θ' ∂μ ∂μ =
      ∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * f θ' θ ∂μ ∂μ := by
  have hq_rev : Measurable (fun p : Θ × Θ => q p.2 p.1) := hq_meas.comp measurable_swap
  have hα : Measurable (fun p : Θ × Θ => mhAccept π q p.1 p.2) := by
    unfold mhAccept
    exact measurable_const.min
      (((hπ_meas.comp measurable_snd).mul hq_rev).div
        ((hπ_meas.comp measurable_fst).mul hq_meas))
  have hflow_meas : Measurable (fun p : Θ × Θ =>
      ENNReal.ofReal (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)) :=
    (((hπ_meas.comp measurable_fst).mul hq_meas).mul hα).ennreal_ofReal
  have hprod_meas : Measurable (fun p : Θ × Θ =>
      ENNReal.ofReal (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) * f p.1 p.2) :=
    hflow_meas.mul hf_meas
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine lintegral_congr fun θ' => lintegral_congr fun θ => ?_
  have hpt : π θ * q θ θ' * mhAccept π q θ θ' = π θ' * q θ' θ * mhAccept π q θ' θ := by
    unfold mhAccept
    rw [mul_min_one_div_symm (mul_nonneg (hπ_nn θ) (hq_nn θ θ')) (mul_nonneg (hπ_nn θ') (hq_nn θ' θ)),
      mul_min_one_div_symm (mul_nonneg (hπ_nn θ') (hq_nn θ' θ)) (mul_nonneg (hπ_nn θ) (hq_nn θ θ')),
      min_comm]
  rw [hpt]

/-- **Main `H1` Measure-Theoretic `π`-Stationarity & `SoundRewrite`:**
For any `σ`-finite base measure `μ`, measurable `π ≥ 0`, and normalized measurable proposal
`q(θ' | θ) ≥ 0` (instantiated below to `epistemicMixturePdf`), `mhKernel μ π q` leaves
`μ.withDensity (fun θ => ENNReal.ofReal (π θ))` strictly invariant and yields `SoundRewrite`. -/
theorem mhKernel_stationary {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_norm : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ = 1) :
    let πMeas := μ.withDensity (fun θ => ENNReal.ofReal (π θ))
    πMeas.bind (mhKernel μ π hπ_meas q hq_meas) = πMeas := by
  intro πMeas
  ext S hS
  have hπ_ofReal : Measurable (fun θ : Θ => ENNReal.ofReal (π θ)) := hπ_meas.ennreal_ofReal
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul₀ hπ_ofReal.aemeasurable
      ((mhKernel μ π hπ_meas q hq_meas).measurable_coe hS).aemeasurable,
    withDensity_apply _ hS]
  have hq_rev : Measurable (fun p : Θ × Θ => q p.2 p.1) := hq_meas.comp measurable_swap
  have hα : Measurable (fun p : Θ × Θ => mhAccept π q p.1 p.2) := by
    unfold mhAccept
    exact measurable_const.min
      (((hπ_meas.comp measurable_snd).mul hq_rev).div
        ((hπ_meas.comp measurable_fst).mul hq_meas))
  have hacc_meas : Measurable (fun p : Θ × Θ =>
      ENNReal.ofReal (q p.1 p.2 * mhAccept π q p.1 p.2)) :=
    (hq_meas.mul hα).ennreal_ofReal
  have hsplit : ∀ θ : Θ,
      ENNReal.ofReal (π θ) * (mhKernel μ π hπ_meas q hq_meas θ S) =
        (∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * S.indicator 1 θ' ∂μ) +
        ENNReal.ofReal (π θ) *
          (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) * S.indicator 1 θ := by
    intro θ
    change ENNReal.ofReal (π θ) *
      ((μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S +
        ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) = _
    rw [mul_add, withDensity_apply _ hS, ← lintegral_indicator hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, mul_assoc]
    congr 1
    refine lintegral_congr fun θ' => ?_
    by_cases hmem : θ' ∈ S
    · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul (hπ_nn θ), mul_assoc]
    · simp only [Set.indicator_of_notMem hmem, mul_zero]
  change (∫⁻ θ, ENNReal.ofReal (π θ) * (mhKernel μ π hπ_meas q hq_meas θ S) ∂μ) = _
  simp_rw [hsplit]
  have hterm1_meas : Measurable (fun θ : Θ =>
      ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * S.indicator 1 θ' ∂μ) := by
    have h1 : Measurable (fun p : Θ × Θ =>
        ENNReal.ofReal (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) * S.indicator 1 p.2) :=
      ((((hπ_meas.comp measurable_fst).mul hq_meas).mul hα).ennreal_ofReal).mul
        ((measurable_const.indicator hS).comp measurable_snd)
    exact h1.lintegral_prod_right'
  have hterm2_meas : Measurable (fun θ : Θ =>
      ENNReal.ofReal (π θ) *
        (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) * S.indicator 1 θ) :=
    ((hπ_meas.ennreal_ofReal).mul (measurable_const.sub hacc_meas.lintegral_prod_right')).mul
      (measurable_const.indicator hS)
  rw [lintegral_add_left hterm1_meas]
  have hbal := mhKernel_integral_detailed_balance μ π hπ_meas hπ_nn q hq_meas hq_nn
    (fun _ θ' => S.indicator 1 θ') ((measurable_const.indicator hS).comp measurable_snd)
  rw [hbal]
  have hterm1_rew :
      (∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * S.indicator 1 θ ∂μ ∂μ) =
        ∫⁻ θ, ENNReal.ofReal (π θ) *
          (∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) * S.indicator 1 θ ∂μ := by
    refine lintegral_congr fun θ => ?_
    have hpt : ∀ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * S.indicator 1 θ =
        (ENNReal.ofReal (π θ) * S.indicator 1 θ) * ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') := by
      intro θ'
      rw [mul_assoc (π θ), ENNReal.ofReal_mul (hπ_nn θ)]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases h : θ ∈ S <;> simp [h]))]
    ring
  rw [hterm1_rew]
  have hterm1_meas' : Measurable (fun θ : Θ =>
      ENNReal.ofReal (π θ) *
        (∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) * S.indicator 1 θ) :=
    ((hπ_meas.ennreal_ofReal).mul hacc_meas.lintegral_prod_right').mul
      (measurable_const.indicator hS)
  rw [← lintegral_add_left hterm1_meas']
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun θ => ?_
  have hle : (∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) ≤ 1 := by
    calc
      ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ
          ≤ ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ := by
            refine lintegral_mono fun θ' => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_right (hq_nn θ θ') (min_le_left _ _)
      _ = 1 := hq_norm θ
  by_cases hmem : θ ∈ S
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [← mul_add, add_tsub_cancel_of_le hle, mul_one]
  · simp [Set.indicator_of_notMem hmem]

/-- **Main `H1` `SoundRewrite` Theorem for `epistemicMixturePdf`:**
Instantiating `mhKernel` with the marginalized `M`-member defensive mixture `epistemicMixturePdf`
(with arbitrary nonlinear state-dependent `eps : Θ → ℝ`) produces a certified `SoundRewrite`
preserving `πMeas = μ.withDensity (ofReal ∘ π)`. -/
theorem epistemicMixture_mh_soundRewrite {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (μ : Measure Θ) [SigmaFinite μ] (hM : 0 < M)
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (eps : Θ → ℝ) (heps_mem : ∀ θ, 0 ≤ eps θ ∧ eps θ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (qLoc : Fin M → Θ → Θ → ℝ)
    (hLoc_nn : ∀ m θ θ', 0 ≤ qLoc m θ θ')
    (hLoc_int : ∀ m θ, Integrable (qLoc m θ) μ) (hLoc_one : ∀ m θ, ∫ θ', qLoc m θ θ' ∂μ = 1)
    (qGlob : Fin M → Θ → ℝ)
    (hGlob_nn : ∀ m θ', 0 ≤ qGlob m θ')
    (hGlob_int : ∀ m, Integrable (qGlob m) μ) (hGlob_one : ∀ m, ∫ θ', qGlob m θ' ∂μ = 1)
    (qDef : Θ → Θ → ℝ)
    (hDef_nn : ∀ θ θ', 0 ≤ qDef θ θ')
    (hDef_int : ∀ θ, Integrable (qDef θ) μ) (hDef_one : ∀ θ, ∫ θ', qDef θ θ' ∂μ = 1)
    (hqMix_meas : Measurable (Function.uncurry (epistemicMixturePdf eps γ qLoc qGlob qDef))) :
    let πMeas := μ.withDensity (fun θ => ENNReal.ofReal (π θ))
    SoundRewrite πMeas πMeas
      (mhKernel μ π hπ_meas (epistemicMixturePdf eps γ qLoc qGlob qDef) hqMix_meas) := by
  have hq_nn : ∀ θ θ', 0 ≤ epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' := fun θ θ' => by
    have := epistemicMixturePdf_defensive_floor eps 0 γ qLoc qGlob qDef θ θ'
      (heps_mem θ).1 (heps_mem θ).2 hγ0 hγ1
      (fun m => hLoc_nn m θ θ') (fun m => hGlob_nn m θ') (hDef_nn θ θ')
    linarith
  have hq_norm : ∀ θ, ∫⁻ θ', ENNReal.ofReal (epistemicMixturePdf eps γ qLoc qGlob qDef θ θ') ∂μ = 1 := by
    intro θ
    have hmem_int : ∀ m : Fin M, Integrable (fun θ' => ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ') μ :=
      fun m => ((hLoc_int m θ).const_mul (1 - γ)).add ((hGlob_int m).const_mul γ)
    have hmix_int : Integrable (epistemicMixturePdf eps γ qLoc qGlob qDef θ) μ :=
      (((integrable_finsetSum Finset.univ fun m _ => hmem_int m).const_mul (1 / (M : ℝ))).const_mul
        (1 - eps θ)).add ((hDef_int θ).const_mul (eps θ))
    rw [← ofReal_integral_eq_lintegral_ofReal hmix_int (Filter.Eventually.of_forall (hq_nn θ)),
      epistemicMixturePdf_integral_eq_one μ hM eps γ qLoc qGlob qDef θ
        (fun m => hLoc_int m θ) (fun m => hLoc_one m θ) hGlob_int hGlob_one
        (hDef_int θ) (hDef_one θ),
      ENNReal.ofReal_one]
  exact ⟨mhKernel_isMarkov μ π hπ_meas _ hqMix_meas hq_nn hq_norm,
    mhKernel_stationary μ π hπ_meas hπ_nn _ hqMix_meas hq_nn hq_norm⟩

/-- Finite-state `H1` nonnegativity, row stochasticity, detailed balance, and exact
`π`-stationarity on `Fin N`. -/
theorem epistemicMixture_finMhKernel_balance_and_stationary {N M : ℕ} (hM : 0 < M)
    (π : Fin N → ℝ) (eps : Fin N → ℝ) (γ : ℝ)
    (qLoc : Fin M → Fin N → Fin N → ℝ) (qGlob : Fin M → Fin N → ℝ) (qDef : Fin N → Fin N → ℝ)
    (hπ : ∀ θ, 0 ≤ π θ)
    (heps : ∀ θ, 0 ≤ eps θ ∧ eps θ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc_nn : ∀ m θ θ', 0 ≤ qLoc m θ θ') (hGlob_nn : ∀ m θ', 0 ≤ qGlob m θ')
    (hDef_nn : ∀ θ θ', 0 ≤ qDef θ θ')
    (hLoc_one : ∀ m θ, ∑ θ' : Fin N, qLoc m θ θ' = 1)
    (hGlob_one : ∀ m, ∑ θ' : Fin N, qGlob m θ' = 1)
    (hDef_one : ∀ θ, ∑ θ' : Fin N, qDef θ θ' = 1) :
    let qMix := epistemicMixturePdf eps γ qLoc qGlob qDef
    let K := finMhKernel π qMix
    (∀ θ θ', 0 ≤ K θ θ') ∧
    (∀ θ, ∑ θ' : Fin N, K θ θ' = 1) ∧
    (∀ θ θ', π θ * K θ θ' = π θ' * K θ' θ) ∧
    (∀ θ', ∑ θ : Fin N, π θ * K θ θ' = π θ') := by
  intro qMix K
  have hq_nn : ∀ θ θ', 0 ≤ qMix θ θ' := fun θ θ' => by
    have := epistemicMixturePdf_defensive_floor eps 0 γ qLoc qGlob qDef θ θ'
      (heps θ).1 (heps θ).2 hγ0 hγ1
      (fun m => hLoc_nn m θ θ') (fun m => hGlob_nn m θ') (hDef_nn θ θ')
    linarith
  have hq_sum : ∀ θ, ∑ θ' : Fin N, qMix θ θ' = 1 := fun θ =>
    epistemicMixturePdf_fin_sum_eq_one hM eps γ qLoc qGlob qDef θ
      (fun m => hLoc_one m θ) hGlob_one (hDef_one θ)
  have hnn : ∀ θ θ', 0 ≤ K θ θ' := by
    intro θ θ'
    have hacc_nn : ∀ u, 0 ≤ qMix θ u * mhAccept π qMix θ u := fun u => by
      unfold mhAccept
      exact mul_nonneg (hq_nn θ u)
        (le_min zero_le_one (div_nonneg (mul_nonneg (hπ u) (hq_nn u θ))
          (mul_nonneg (hπ θ) (hq_nn θ u))))
    have hacc_le : ∑ u : Fin N, qMix θ u * mhAccept π qMix θ u ≤ 1 := by
      calc
        ∑ u : Fin N, qMix θ u * mhAccept π qMix θ u ≤ ∑ u : Fin N, qMix θ u :=
          Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (hq_nn θ u) (min_le_left _ _)
        _ = 1 := hq_sum θ
    dsimp only [K, finMhKernel]
    split_ifs
    · linarith [hacc_nn θ']
    · linarith [hacc_nn θ']
  have hrow : ∀ θ, ∑ θ' : Fin N, K θ θ' = 1 := by
    intro θ
    simp only [K, finMhKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdb : ∀ θ θ', π θ * K θ θ' = π θ' * K θ' θ := by
    intro θ θ'
    have hacc := epistemicMixture_mh_detailed_balance π eps γ qLoc qGlob qDef θ θ'
      (hπ θ) (hπ θ') (heps θ) (heps θ') hγ0 hγ1 hLoc_nn hGlob_nn hDef_nn
    by_cases h : θ' = θ
    · subst h; rfl
    · have h' : θ ≠ θ' := Ne.symm h
      simp only [K, finMhKernel, h, h', ↓reduceIte, add_zero]
      linarith
  refine ⟨hnn, hrow, hdb, fun θ' => ?_⟩
  calc
    ∑ θ : Fin N, π θ * K θ θ' = ∑ θ : Fin N, π θ' * K θ' θ :=
      Finset.sum_congr rfl fun θ _ => hdb θ θ'
    _ = π θ' * ∑ θ : Fin N, K θ' θ := (Finset.mul_sum ..).symm
    _ = π θ' := by rw [hrow θ', mul_one]

/-- **Negative Control (`H1`) — Omitting Reverse `ε(θ')` or Conditioning on One Sampled Component
Breaks Detailed Balance & `π`-Invariance:**
On a 2-state space (`Fin 2`) with uniform target `π = (1/2, 1/2)` and state-dependent epistemic
gate `ε = (1/4, 3/4)` (`ε(0) ≠ ε(1)`):
1. Using `ε(θ)` in both numerator and denominator of the MH ratio (omitting the reverse
   epistemic weight `ε(θ')`) strictly violates detailed balance and `π`-invariance.
2. Averaging per-component MH acceptance kernels (`qLoc m` or `qDef`) weighted by the
   state-dependent gate `ε(θ)` without accounting for the reverse gate factor `(1 - ε(θ'))`
   and `ε(θ')` strictly violates detailed balance and `π`-invariance. -/
theorem epistemicMixture_asymmetric_eps_breaks_balance :
    let π : Fin 2 → ℝ := fun _ => 1 / 2
    let eps : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let qLoc : Fin 2 → Fin 2 → Fin 2 → ℝ :=
      ![![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]], ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]]
    let qGlob : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    let qDef : Fin 2 → Fin 2 → ℝ := ![![1 / 10, 9 / 10], ![9 / 10, 1 / 10]]
    let qMix := epistemicMixturePdf eps 0 qLoc qGlob qDef
    let qFakeRev (θ θ' : Fin 2) : ℝ :=
      epistemicMixturePdf (fun _ => eps θ) 0 qLoc qGlob qDef θ' θ
    let αBuggyEps (θ θ' : Fin 2) : ℝ := min 1 ((π θ' * qFakeRev θ θ') / (π θ * qMix θ θ'))
    let kBuggyEps (θ θ' : Fin 2) : ℝ :=
      qMix θ θ' * αBuggyEps θ θ' + if θ' = θ then (1 - ∑ u : Fin 2, qMix θ u * αBuggyEps θ u) else 0
    let αBuggySingle (m : Fin 2) (θ θ' : Fin 2) : ℝ :=
      min 1 ((π θ' * qLoc m θ' θ) / (π θ * qLoc m θ θ'))
    let accSingle (θ u : Fin 2) : ℝ :=
      (1 - eps θ) * ((1 / 2 : ℝ) * ∑ m : Fin 2, qLoc m θ u * αBuggySingle m θ u) +
        eps θ * qDef θ u * min 1 ((π u * qDef u θ) / (π θ * qDef θ u))
    let kBuggySingle (θ θ' : Fin 2) : ℝ :=
      accSingle θ θ' + if θ' = θ then (1 - ∑ u : Fin 2, accSingle θ u) else 0
    (π 0 * kBuggyEps 0 1 ≠ π 1 * kBuggyEps 1 0) ∧
    (∑ θ : Fin 2, π θ * kBuggyEps θ 0 ≠ π 0) ∧
    (π 0 * kBuggySingle 0 1 ≠ π 1 * kBuggySingle 1 0) ∧
    (∑ θ : Fin 2, π θ * kBuggySingle θ 0 ≠ π 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [epistemicMixturePdf, ensembleMemberPdf, Fin.sum_univ_two]
    norm_num
  · simp [epistemicMixturePdf, ensembleMemberPdf, Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num

/-! ## Section 2: `H5a` — Independent Multimodal Multiple-Try MH (`Indep-MTM`, `K`-Try Reuse) -/

/-- Importance weight `w(z) = π(z) / q(z)`. -/
def imtmWeight {Θ : Type*} (π q : Θ → ℝ) (z : Θ) : ℝ :=
  π z / q z

/-- Total candidate-pool importance weight `∑_{k : Fin K} w(y_k)`. -/
def imtmPoolSum {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (y : Fin K → Θ) : ℝ :=
  ∑ k : Fin K, w (y k)

/-- Categorical selection probability `p_j(y) = w(y_j) / ∑_k w(y_k)`. -/
def imtmSelectProb {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (y : Fin K → Θ) (j : Fin K) : ℝ :=
  w (y j) / imtmPoolSum w y

/-- Independent MTM reuse acceptance probability
`α_IMTM(x, y, j) = min(1, (∑_k w(y_k)) / (∑_k w(y^{(j ← x)}_k)))`, requiring only `K` oracle
evaluations (`indep_mtm_step_inplace`). -/
def imtmAccept {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K) : ℝ :=
  min 1 (imtmPoolSum w y / imtmPoolSum w (Function.update y j x))

/-- Exact slot-replacement sum identity matching `indep_mtm_step_inplace`:
replacing slot `j` of `y` with `x` yields `w(x) + ∑_{k ≠ j} w(y_k)`. -/
theorem imtm_slot_replacement_sum {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K) :
    imtmPoolSum w (Function.update y j x) =
      w x + ∑ k ∈ Finset.univ.erase j, w (y k) := by
  unfold imtmPoolSum
  rw [← Finset.add_sum_erase Finset.univ (fun k => w (Function.update y j x k)) (Finset.mem_univ j),
    Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem imtm_slot_replacement_pos {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwx : 0 < w x) (hwy : ∀ k ≠ j, 0 ≤ w (y k)) :
    0 < imtmPoolSum w (Function.update y j x) := by
  rw [imtm_slot_replacement_sum]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j, w (y k) :=
    Finset.sum_nonneg fun k hk => hwy k (Finset.ne_of_mem_erase hk)
  linarith

/-- Exact log-sum-exp log-acceptance formula (zero subtraction instability):
`log α_IMTM = min(0, log(∑_k exp(log w(y_k))) - log(∑_k exp(log w(y^{(j ← x)}_k))))`. -/
theorem imtm_log_accept_eq {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hw : ∀ z, 0 < w z) :
    Real.log (imtmAccept w x y j) =
      min 0 (Real.log (∑ k : Fin K, Real.exp (Real.log (w (y k)))) -
        Real.log (∑ k : Fin K, Real.exp (Real.log (w (Function.update y j x k))))) := by
  have hnum_pos : 0 < imtmPoolSum w y := by
    unfold imtmPoolSum
    exact Finset.sum_pos' (fun k _ => (hw _).le) ⟨j, Finset.mem_univ j, hw _⟩
  have hden_pos : 0 < imtmPoolSum w (Function.update y j x) :=
    imtm_slot_replacement_pos w x y j (hw x) (fun k _ => (hw _).le)
  have hexp_y : (∑ k : Fin K, Real.exp (Real.log (w (y k)))) = imtmPoolSum w y := by
    unfold imtmPoolSum
    exact Finset.sum_congr rfl fun k _ => Real.exp_log (hw _)
  have hexp_x : (∑ k : Fin K, Real.exp (Real.log (w (Function.update y j x k)))) =
      imtmPoolSum w (Function.update y j x) := by
    unfold imtmPoolSum
    exact Finset.sum_congr rfl fun k _ => Real.exp_log (hw _)
  rw [hexp_y, hexp_x, ← Real.log_div hnum_pos.ne' hden_pos.ne']
  unfold imtmAccept
  by_cases hle : imtmPoolSum w y / imtmPoolSum w (Function.update y j x) ≤ 1
  · rw [min_eq_right hle, min_eq_right (Real.log_nonpos (div_pos hnum_pos hden_pos).le hle)]
  · push Not at hle
    rw [min_eq_left hle.le, Real.log_one, min_eq_left (Real.log_pos hle).le]

theorem imtm_selectProb_sum_one {Θ : Type*} {K : ℕ} (hK : 0 < K)
    (w : Θ → ℝ) (y : Fin K → Θ) (hw : ∀ k, 0 < w (y k)) :
    ∑ j : Fin K, imtmSelectProb w y j = 1 := by
  unfold imtmSelectProb imtmPoolSum
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ k : Fin K, w (y k) :=
    Finset.sum_pos (fun k _ => hw k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact div_self hpos.ne'

theorem imtm_accept_bounds {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwx : 0 < w x) (hwy : ∀ k, 0 < w (y k)) :
    0 < imtmAccept w x y j ∧ imtmAccept w x y j ≤ 1 := by
  unfold imtmAccept
  have hnum : 0 < imtmPoolSum w y := by
    unfold imtmPoolSum
    exact Finset.sum_pos' (fun k _ => (hwy k).le) ⟨j, Finset.mem_univ j, hwy j⟩
  have hden : 0 < imtmPoolSum w (Function.update y j x) :=
    imtm_slot_replacement_pos w x y j hwx (fun k _ => (hwy k).le)
  exact ⟨lt_min zero_lt_one (div_pos hnum hden), min_le_left _ _⟩

/-- **Main `H5a` Core Identity — Exact Pointwise Swapped-Pool Detailed Balance:**
For EVERY `K ≥ 1`, EVERY `x, z ∈ Θ`, EVERY slot `j : Fin K`, and EVERY auxiliary `(K-1)`-tuple
`y_{-j}` with nonnegative weights, replacing slot `j` by `z` vs `x` yields exact detailed
balance with ONLY `K` oracle evaluations. -/
theorem imtm_swapped_pool_detailed_balance {Θ : Type*} {K : ℕ}
    (π q : Θ → ℝ) (x z : Θ) (y : Fin K → Θ) (j : Fin K)
    (hπx : 0 < π x) (hπz : 0 < π z) (hqx : 0 < q x) (hqz : 0 < q z)
    (hwy : ∀ k ≠ j, 0 ≤ imtmWeight π q (y k)) :
    let w := imtmWeight π q
    let yz := Function.update y j z
    let yx := Function.update y j x
    π x * q z * imtmSelectProb w yz j * imtmAccept w x yz j =
      π z * q x * imtmSelectProb w yx j * imtmAccept w z yx j := by
  intro w yz yx
  set S : ℝ := ∑ k ∈ Finset.univ.erase j, w (y k)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk => hwy k (Finset.ne_of_mem_erase hk)
  have hwx_pos : 0 < w x := div_pos hπx hqx
  have hwz_pos : 0 < w z := div_pos hπz hqz
  have hSz_pos : 0 < w z + S := by linarith
  have hSx_pos : 0 < w x + S := by linarith
  have hsum_yz : imtmPoolSum w yz = w z + S := imtm_slot_replacement_sum w z y j
  have hsum_yx : imtmPoolSum w yx = w x + S := imtm_slot_replacement_sum w x y j
  have hupd_zx : Function.update yz j x = yx := by
    funext k; by_cases hk : k = j <;> simp [yz, yx, hk]
  have hupd_xz : Function.update yx j z = yz := by
    funext k; by_cases hk : k = j <;> simp [yz, yx, hk]
  have hyz_j : yz j = z := Function.update_self j z y
  have hyx_j : yx j = x := Function.update_self j x y
  have hqw_z : q z * w z = π z := mul_div_cancel₀ (π z) hqz.ne'
  have hqw_x : q x * w x = π x := mul_div_cancel₀ (π x) hqx.ne'
  have hlhs : π x * q z * imtmSelectProb w yz j * imtmAccept w x yz j =
      (π x * π z) * min (1 / (w z + S)) (1 / (w x + S)) := by
    unfold imtmSelectProb imtmAccept
    rw [hupd_zx, hsum_yz, hsum_yx, hyz_j]
    have h1 : π x * q z * (w z / (w z + S)) = (π x * π z) * (1 / (w z + S)) := by
      calc
        π x * q z * (w z / (w z + S)) = π x * (q z * w z) * (1 / (w z + S)) := by ring
        _ = (π x * π z) * (1 / (w z + S)) := by rw [hqw_z]
    rw [h1, mul_assoc, mul_min_of_nonneg _ _ (one_div_pos.mpr hSz_pos).le, mul_one]
    congr 2
    field_simp [hSz_pos.ne', hSx_pos.ne']
  have hrhs : π z * q x * imtmSelectProb w yx j * imtmAccept w z yx j =
      (π z * π x) * min (1 / (w x + S)) (1 / (w z + S)) := by
    unfold imtmSelectProb imtmAccept
    rw [hupd_xz, hsum_yx, hsum_yz, hyx_j]
    have h1 : π z * q x * (w x / (w x + S)) = (π z * π x) * (1 / (w x + S)) := by
      calc
        π z * q x * (w x / (w x + S)) = π z * (q x * w x) * (1 / (w x + S)) := by ring
        _ = (π z * π x) * (1 / (w x + S)) := by rw [hqw_x]
    rw [h1, mul_assoc, mul_min_of_nonneg _ _ (one_div_pos.mpr hSx_pos).le, mul_one]
    congr 2
    field_simp [hSx_pos.ne', hSz_pos.ne']
  rw [hlhs, hrhs, mul_comm (π x) (π z), min_comm]

/-- Finite-state `K`-try Independent MTM accepted transition flow from `x` to `z`. -/
def imtmFinAcceptFlow {N K : ℕ} (π q : Fin N → ℝ) (x z : Fin N) : ℝ :=
  ∑ y : Fin K → Fin N, (∏ k : Fin K, q (y k)) *
    ∑ j : Fin K, if y j = z then
      imtmSelectProb (imtmWeight π q) y j * imtmAccept (imtmWeight π q) x y j
    else 0

/-- Finite-state `K`-try Independent MTM Markov transition matrix on `Fin N`. -/
def imtmFinKernel {N K : ℕ} (π q : Fin N → ℝ) (x z : Fin N) : ℝ :=
  imtmFinAcceptFlow (K := K) π q x z +
    if z = x then (1 - ∑ u : Fin N, imtmFinAcceptFlow (K := K) π q x u) else 0

theorem imtmFinAcceptFlow_detailed_balance {N K : ℕ}
    (π q : Fin N → ℝ) (hπ : ∀ u, 0 < π u) (hq : ∀ u, 0 < q u) (x z : Fin N) :
    π x * imtmFinAcceptFlow (K := K) π q x z = π z * imtmFinAcceptFlow (K := K) π q z x := by
  unfold imtmFinAcceptFlow
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun j _ => ?_
  let swapJ : (Fin K → Fin N) → (Fin K → Fin N) := fun y =>
    if y j = z then Function.update y j x
    else if y j = x then Function.update y j z
    else y
  have hswap_inv : ∀ y : Fin K → Fin N, swapJ (swapJ y) = y := by
    intro y
    by_cases hz : y j = z
    · have h1 : swapJ y = Function.update y j x := by simp [swapJ, hz]
      rw [h1]
      by_cases hxz : x = z
      · subst hxz
        funext k; by_cases hk : k = j
        · subst hk; simp [swapJ, hz]
        · simp [swapJ, hk]
      · funext k; by_cases hk : k = j
        · subst hk; simp [swapJ, hxz, hz]
        · simp [swapJ, hxz, hk]
    · by_cases hx : y j = x
      · have hxz : x ≠ z := fun h => hz (hx.trans h)
        have h1 : swapJ y = Function.update y j z := by simp [swapJ, hxz, hx]
        rw [h1]
        funext k; by_cases hk : k = j
        · subst hk; simp [swapJ, hx]
        · simp [swapJ, hk]
      · simp [swapJ, hz, hx]
  refine Fintype.sum_equiv (Equiv.mk swapJ swapJ hswap_inv hswap_inv) _ _ fun y => ?_
  dsimp only [Equiv.coe_fn_mk]
  by_cases hz : y j = z
  · have hswap_y : swapJ y = Function.update y j x := by simp [swapJ, hz]
    have hy_eq : y = Function.update y j z := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hz]
      · simp [Function.update_of_ne hk]
    have hprod_y : (∏ k : Fin K, q (y k)) = q z * ∏ k ∈ Finset.univ.erase j, q (y k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => q (y k)) (Finset.mem_univ j), hz]
    have hprod_sy : (∏ k : Fin K, q (Function.update y j x k)) =
        q x * ∏ k ∈ Finset.univ.erase j, q (y k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => q (Function.update y j x k))
        (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hswap_y]
    simp only [hz, Function.update_self, ↓reduceIte]
    rw [hprod_y, hprod_sy]
    have hbal := imtm_swapped_pool_detailed_balance π q x z y j (hπ x) (hπ z) (hq x) (hq z)
      (fun k _ => (div_pos (hπ _) (hq _)).le)
    rw [← hy_eq] at hbal
    calc
      π x * ((q z * ∏ k ∈ Finset.univ.erase j, q (y k)) *
          (imtmSelectProb (imtmWeight π q) y j * imtmAccept (imtmWeight π q) x y j))
          = (π x * q z * imtmSelectProb (imtmWeight π q) y j * imtmAccept (imtmWeight π q) x y j) *
              ∏ k ∈ Finset.univ.erase j, q (y k) := by ring
      _ = (π z * q x * imtmSelectProb (imtmWeight π q) (Function.update y j x) j *
            imtmAccept (imtmWeight π q) z (Function.update y j x) j) *
              ∏ k ∈ Finset.univ.erase j, q (y k) := by rw [hbal]
      _ = π z * ((q x * ∏ k ∈ Finset.univ.erase j, q (y k)) *
            (imtmSelectProb (imtmWeight π q) (Function.update y j x) j *
              imtmAccept (imtmWeight π q) z (Function.update y j x) j)) := by ring
  · by_cases hx : y j = x
    · have hne : z ≠ x := fun h => hz (hx.trans h.symm)
      have hswap_y : swapJ y = Function.update y j z := by simp [swapJ, hne.symm, hx]
      rw [hswap_y]
      simp [hz, hne]
    · have hswap_y : swapJ y = y := by simp [swapJ, hz, hx]
      rw [hswap_y]
      simp [hz, hx]

/-- **Finite-State `H5a` Theorem — Row Stochasticity, Detailed Balance & Exact `π`-Invariance
for ALL `K ≥ 1`:** -/
theorem imtmFinKernel_balance_and_stationary {N K : ℕ}
    (π q : Fin N → ℝ) (hπ : ∀ u, 0 < π u) (hq : ∀ u, 0 < q u) :
    (∀ x, ∑ z : Fin N, imtmFinKernel (K := K) π q x z = 1) ∧
    (∀ x z, π x * imtmFinKernel (K := K) π q x z = π z * imtmFinKernel (K := K) π q z x) ∧
    (∀ z, ∑ x : Fin N, π x * imtmFinKernel (K := K) π q x z = π z) := by
  have hrow : ∀ x, ∑ z : Fin N, imtmFinKernel (K := K) π q x z = 1 := by
    intro x
    simp only [imtmFinKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdb : ∀ x z, π x * imtmFinKernel (K := K) π q x z = π z * imtmFinKernel (K := K) π q z x := by
    intro x z
    by_cases h : z = x
    · subst h; rfl
    · have h' : x ≠ z := Ne.symm h
      simp only [imtmFinKernel, h, h', ↓reduceIte, add_zero]
      exact imtmFinAcceptFlow_detailed_balance π q hπ hq x z
  refine ⟨hrow, hdb, fun z => ?_⟩
  calc
    ∑ x : Fin N, π x * imtmFinKernel (K := K) π q x z
        = ∑ x : Fin N, π z * imtmFinKernel (K := K) π q z x :=
          Finset.sum_congr rfl fun x _ => hdb x z
    _ = π z * ∑ x : Fin N, imtmFinKernel (K := K) π q z x := (Finset.mul_sum ..).symm
    _ = π z := by rw [hrow z, mul_one]

/-- Measure-theoretic `K`-try (`K = m + 1 ≥ 1`) Independent MTM Markov kernel on any `σ`-finite
measure space `(Θ, μ)` with proposal probability density `q` (`Q = μ.withDensity (ofReal ∘ q)`). -/
def imtmKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    Kernel Θ Θ where
  toFun x :=
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    let accFun (j : Fin (m + 1)) (y : Fin (m + 1) → Θ) : ℝ≥0∞ :=
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)
    let accMeasure : Measure Θ :=
      Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (accFun j)).map (fun y => y j))
    accMeasure + (1 - accMeasure Set.univ) • Measure.dirac x
  measurable' := by
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    have : IsProbabilityMeasure Q := hQ_prob
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    have hw_meas : Measurable w := hπ_meas.div hq_meas
    have hpool_meas : Measurable (fun y : Fin (m + 1) → Θ => imtmPoolSum w y) :=
      Finset.measurable_sum Finset.univ fun k _ => hw_meas.comp (measurable_pi_apply k)
    have hacc_prod : ∀ j : Fin (m + 1),
        Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) := by
      intro j
      have hsel : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmSelectProb w p.2 j) :=
        ((hw_meas.comp (measurable_pi_apply j)).div hpool_meas).comp measurable_snd
      have hupd : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          imtmPoolSum w (Function.update p.2 j p.1)) := by
        have hrew : (fun p : Θ × (Fin (m + 1) → Θ) => imtmPoolSum w (Function.update p.2 j p.1)) =
            fun p => w p.1 + ∑ k ∈ Finset.univ.erase j, w (p.2 k) := by
          funext p; exact imtm_slot_replacement_sum w p.1 p.2 j
        rw [hrew]
        exact (hw_meas.comp measurable_fst).add
          (Finset.measurable_sum _ fun k _ =>
            hw_meas.comp ((measurable_pi_apply k).comp measurable_snd))
      have hacc : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmAccept w p.1 p.2 j) := by
        unfold imtmAccept
        exact measurable_const.min ((hpool_meas.comp measurable_snd).div hupd)
      exact (hsel.mul hacc).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hterm_meas : ∀ j : Fin (m + 1),
        Measurable (fun x : Θ =>
          ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S) := by
      intro j
      have hrew : (fun x : Θ =>
          ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S) =
          fun x => ∫⁻ y, S.indicator 1 (y j) *
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK := by
        funext x
        rw [Measure.map_apply (measurable_pi_apply j) hS,
          withDensity_apply _ ((measurable_pi_apply j) hS),
          ← lintegral_indicator ((measurable_pi_apply j) hS)]
        refine lintegral_congr fun y => ?_
        by_cases hmem : y j ∈ S <;> simp [hmem]
      rw [hrew]
      have hprod : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          S.indicator (1 : Θ → ℝ≥0∞) (p.2 j) *
            ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) :=
        ((measurable_const.indicator hS).comp ((measurable_pi_apply j).comp measurable_snd)).mul
          (hacc_prod j)
      exact hprod.lintegral_prod_right'
    have hacc_S : Measurable (fun x : Θ =>
        (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S) := by
      have hrew : (fun x : Θ =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S) =
          fun x => ∑ j : Fin (m + 1), ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S := by
        funext x
        rw [Measure.sum_apply _ hS, tsum_fintype]
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun j _ => hterm_meas j
    have hacc_univ : Measurable (fun x : Θ =>
        (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) := by
      have hrew : (fun x : Θ =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) =
          fun x => ∑ j : Fin (m + 1), ∫⁻ y,
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK := by
        funext x
        rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun j _ => (hacc_prod j).lintegral_prod_right'
    have hdir : Measurable (fun x : Θ =>
        ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
            Measure.dirac x) S) := by
      have hrew : (fun x : Θ =>
          ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S) =
          fun x => (1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) *
              S.indicator 1 x := by
        funext x
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact (measurable_const.sub hacc_univ).mul (measurable_const.indicator hS)
    have htot : (fun x : Θ =>
        ((Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) +
          (1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S) =
        fun x =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S +
          ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S := by
      funext x; simp
    rw [htot]
    exact hacc_S.add hdir

theorem imtmKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    IsMarkovKernel (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) := by
  let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
  have : IsProbabilityMeasure Q := hQ_prob
  let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
  let w := imtmWeight π q
  have hw_pos : ∀ z, 0 < w z := fun z => div_pos (hπ_pos z) (hq_pos z)
  refine ⟨fun x => ⟨?_⟩⟩
  change ((Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) +
    (1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
      Measure.dirac x) Set.univ = 1
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  have hle : (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ ≤ 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hw_meas : Measurable w := hπ_meas.div hq_meas
    have hpool_meas : Measurable (fun y : Fin (m + 1) → Θ => imtmPoolSum w y) :=
      Finset.measurable_sum Finset.univ fun k _ => hw_meas.comp (measurable_pi_apply k)
    have hmeas_j : ∀ j : Fin (m + 1),
        Measurable (fun y : Fin (m + 1) → Θ =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)) := by
      intro j
      have hsel : Measurable (fun y : Fin (m + 1) → Θ => imtmSelectProb w y j) :=
        (hw_meas.comp (measurable_pi_apply j)).div hpool_meas
      have hupd : Measurable (fun y : Fin (m + 1) → Θ =>
          imtmPoolSum w (Function.update y j x)) := by
        have hrew : (fun y : Fin (m + 1) → Θ => imtmPoolSum w (Function.update y j x)) =
            fun y => w x + ∑ k ∈ Finset.univ.erase j, w (y k) := by
          funext y; exact imtm_slot_replacement_sum w x y j
        rw [hrew]
        exact measurable_const.add
          (Finset.measurable_sum (Finset.univ.erase j) fun k _ =>
            hw_meas.comp (measurable_pi_apply k))
      have hacc : Measurable (fun y : Fin (m + 1) → Θ => imtmAccept w x y j) := by
        unfold imtmAccept
        exact measurable_const.min (hpool_meas.div hupd)
      exact (hsel.mul hacc).ennreal_ofReal
    have hsimp : (∑ j : Fin (m + 1), ((QK.withDensity (fun y =>
        ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) Set.univ) =
        ∑ j : Fin (m + 1), ∫⁻ y, ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK :=
      Finset.sum_congr rfl fun j _ => by
        rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hsimp, ← lintegral_finsetSum Finset.univ (fun j _ => hmeas_j j)]
    calc
      ∫⁻ y, ∑ j : Fin (m + 1), ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK
          ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂QK := by
            refine lintegral_mono fun y => ?_
            have hterm_nn : ∀ j : Fin (m + 1), 0 ≤ imtmSelectProb w y j * imtmAccept w x y j := fun j =>
              mul_nonneg (div_nonneg (hw_pos _).le (Finset.sum_nonneg fun k _ => (hw_pos _).le))
                (imtm_accept_bounds w x y j (hw_pos x) (fun k => hw_pos _)).1.le
            have hsum_le : ∑ j : Fin (m + 1), imtmSelectProb w y j * imtmAccept w x y j ≤ 1 := by
              calc
                ∑ j : Fin (m + 1), imtmSelectProb w y j * imtmAccept w x y j
                    ≤ ∑ j : Fin (m + 1), imtmSelectProb w y j :=
                      Finset.sum_le_sum fun j _ =>
                        mul_le_of_le_one_right
                          (div_nonneg (hw_pos _).le (Finset.sum_nonneg fun k _ => (hw_pos _).le))
                          (min_le_left _ _)
                _ = 1 := imtm_selectProb_sum_one (Nat.succ_pos m) w y (fun k => hw_pos _)
            rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nn j)]
            exact (ENNReal.ofReal_le_ofReal hsum_le).trans (by simp)
      _ = 1 := by simp [IsProbabilityMeasure.measure_univ]
  exact add_tsub_cancel_of_le hle

private lemma imtm_term_measurable_prod {Θ : Type*} [MeasurableSpace Θ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (m : ℕ) (j : Fin (m + 1)) :
    Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
      ENNReal.ofReal (imtmSelectProb (imtmWeight π q) p.2 j *
        imtmAccept (imtmWeight π q) p.1 p.2 j)) := by
  let w := imtmWeight π q
  have hw_meas : Measurable w := hπ_meas.div hq_meas
  have hpool_meas : Measurable (fun y : Fin (m + 1) → Θ => imtmPoolSum w y) :=
    Finset.measurable_sum Finset.univ fun k _ => hw_meas.comp (measurable_pi_apply k)
  have hsel : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmSelectProb w p.2 j) :=
    ((hw_meas.comp (measurable_pi_apply j)).div hpool_meas).comp measurable_snd
  have hupd : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
      imtmPoolSum w (Function.update p.2 j p.1)) := by
    have hrew : (fun p : Θ × (Fin (m + 1) → Θ) => imtmPoolSum w (Function.update p.2 j p.1)) =
        fun p => w p.1 + ∑ k ∈ Finset.univ.erase j, w (p.2 k) := by
      funext p; exact imtm_slot_replacement_sum w p.1 p.2 j
    rw [hrew]
    exact (hw_meas.comp measurable_fst).add
      (Finset.measurable_sum (Finset.univ.erase j) fun k _ =>
        hw_meas.comp ((measurable_pi_apply k).comp measurable_snd))
  have hacc : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmAccept w p.1 p.2 j) := by
    unfold imtmAccept
    exact measurable_const.min ((hpool_meas.comp measurable_snd).div hupd)
  exact (hsel.mul hacc).ennreal_ofReal

private lemma imtm_term_measurable_y {Θ : Type*} [MeasurableSpace Θ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (m : ℕ) (x : Θ) (j : Fin (m + 1)) :
    Measurable (fun y : Fin (m + 1) → Θ =>
      ENNReal.ofReal (imtmSelectProb (imtmWeight π q) y j *
        imtmAccept (imtmWeight π q) x y j)) := by
  let w := imtmWeight π q
  have hw_meas : Measurable w := hπ_meas.div hq_meas
  have hpool_meas : Measurable (fun y : Fin (m + 1) → Θ => imtmPoolSum w y) :=
    Finset.measurable_sum Finset.univ fun k _ => hw_meas.comp (measurable_pi_apply k)
  have hsel : Measurable (fun y : Fin (m + 1) → Θ => imtmSelectProb w y j) :=
    (hw_meas.comp (measurable_pi_apply j)).div hpool_meas
  have hupd : Measurable (fun y : Fin (m + 1) → Θ =>
      imtmPoolSum w (Function.update y j x)) := by
    have hrew : (fun y : Fin (m + 1) → Θ => imtmPoolSum w (Function.update y j x)) =
        fun y => w x + ∑ k ∈ Finset.univ.erase j, w (y k) := by
      funext y; exact imtm_slot_replacement_sum w x y j
    rw [hrew]
    exact measurable_const.add
      (Finset.measurable_sum (Finset.univ.erase j) fun k _ => hw_meas.comp (measurable_pi_apply k))
  have hacc : Measurable (fun y : Fin (m + 1) → Θ => imtmAccept w x y j) := by
    unfold imtmAccept
    exact measurable_const.min (hpool_meas.div hupd)
  exact (hsel.mul hacc).ennreal_ofReal

private lemma imtm_slot_integral_balance {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z))))
    (f : Θ → Θ → ℝ≥0∞) (hf_meas : Measurable (Function.uncurry f))
    (j : Fin (m + 1)) :
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ := by
  intro Q QK w
  have : IsProbabilityMeasure Q := hQ_prob
  let Qm : Measure (Fin m → Θ) := Measure.pi (fun _ : Fin m => Q)
  have : IsProbabilityMeasure Qm := inferInstance
  have : SigmaFinite Qm := inferInstance
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Θ) j
  have hmp_symm : MeasurePreserving e.symm (Q.prod Qm) QK :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => Q) j).symm
  have hins : ∀ (z : Θ) (yRest : Fin m → Θ), (e.symm (z, yRest)) j = z := fun z yRest => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hupd_ins : ∀ (x z : Θ) (yRest : Fin m → Θ),
      Function.update (e.symm (z, yRest)) j x = e.symm (x, yRest) := by
    intro x z yRest
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · intro i
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, j.succAbove_ne i]
  have hq_ofReal : Measurable (fun z : Θ => ENNReal.ofReal (q z)) := hq_meas.ennreal_ofReal
  let gL : Θ → Θ → (Fin m → Θ) → ℝ≥0∞ := fun x z yRest =>
    ENNReal.ofReal (π x * q z *
      imtmSelectProb w (e.symm (z, yRest)) j * imtmAccept w x (e.symm (z, yRest)) j) * f x z
  let gR : Θ → Θ → (Fin m → Θ) → ℝ≥0∞ := fun x z yRest =>
    ENNReal.ofReal (π x * q z *
      imtmSelectProb w (e.symm (z, yRest)) j * imtmAccept w x (e.symm (z, yRest)) j) * f z x
  have hgL_meas : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) => gL p.1.1 p.1.2 p.2) := by
    have h1 : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) => ENNReal.ofReal (π p.1.1 * q p.1.2)) :=
      ((hπ_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hq_meas.comp (measurable_snd.comp measurable_fst))).ennreal_ofReal
    have he_pair : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) => (p.1.2, p.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have he_symm_map : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) => e.symm (p.1.2, p.2)) :=
      e.symm.measurable.comp he_pair
    have he_full : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) => (p.1.1, e.symm (p.1.2, p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk he_symm_map
    have h2 : Measurable (fun p : (Θ × Θ) × (Fin m → Θ) =>
        ENNReal.ofReal (imtmSelectProb (imtmWeight π q) (e.symm (p.1.2, p.2)) j *
          imtmAccept (imtmWeight π q) p.1.1 (e.symm (p.1.2, p.2)) j)) := by
      have hcomp := (imtm_term_measurable_prod π q hπ_meas hq_meas m j).comp he_full
      exact hcomp
    have hrew : (fun p : (Θ × Θ) × (Fin m → Θ) => gL p.1.1 p.1.2 p.2) =
        fun p => ENNReal.ofReal (π p.1.1 * q p.1.2) *
          ENNReal.ofReal (imtmSelectProb (imtmWeight π q) (e.symm (p.1.2, p.2)) j *
            imtmAccept (imtmWeight π q) p.1.1 (e.symm (p.1.2, p.2)) j) * f p.1.1 p.1.2 := by
      funext ⟨⟨x, z⟩, yRest⟩
      dsimp only [gL, w]
      rw [← ENNReal.ofReal_mul (mul_pos (hπ_pos x) (hq_pos z)).le]
      congr 2; ring
    rw [hrew]
    exact (h1.mul h2).mul (hf_meas.comp measurable_fst)
  have hL_rew :
      (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∫⁻ x, ∫⁻ z, ∫⁻ yRest, gL x z yRest ∂Qm ∂μ ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hinner_meas : Measurable (fun p : Θ × (Fin m → Θ) =>
        f x (e.symm p j) * ENNReal.ofReal (imtmSelectProb w (e.symm p) j *
          imtmAccept w x (e.symm p) j)) :=
      (hf_meas.comp ((measurable_const (a := x)).prodMk ((measurable_pi_apply j).comp e.symm.measurable))).mul
        ((imtm_term_measurable_y π q hπ_meas hq_meas m x j).comp e.symm.measurable)
    rw [lintegral_prod _ hinner_meas.aemeasurable]
    dsimp only [Q]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hq_ofReal.aemeasurable
      (hinner_meas.lintegral_prod_right').aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun yRest => ?_
    dsimp only [gL]
    rw [hins z yRest, ← ENNReal.ofReal_mul (hπ_pos x).le,
      mul_comm (f x z), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_pos (hπ_pos x) (hq_pos z)).le]
    have hring : π x * q z * (imtmSelectProb w (e.symm (z, yRest)) j *
        imtmAccept w x (e.symm (z, yRest)) j) =
        π x * q z * imtmSelectProb w (e.symm (z, yRest)) j *
          imtmAccept w x (e.symm (z, yRest)) j := by ring
    rw [hring]
  have hR_rew :
      (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∫⁻ x, ∫⁻ z, ∫⁻ yRest, gR x z yRest ∂Qm ∂μ ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hinner_meas : Measurable (fun p : Θ × (Fin m → Θ) =>
        f (e.symm p j) x * ENNReal.ofReal (imtmSelectProb w (e.symm p) j *
          imtmAccept w x (e.symm p) j)) :=
      (hf_meas.comp (((measurable_pi_apply j).comp e.symm.measurable).prodMk (measurable_const (a := x)))).mul
        ((imtm_term_measurable_y π q hπ_meas hq_meas m x j).comp e.symm.measurable)
    rw [lintegral_prod _ hinner_meas.aemeasurable]
    dsimp only [Q]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hq_ofReal.aemeasurable
      (hinner_meas.lintegral_prod_right').aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun yRest => ?_
    dsimp only [gR]
    rw [hins z yRest, ← ENNReal.ofReal_mul (hπ_pos x).le,
      mul_comm (f z x), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_pos (hπ_pos x) (hq_pos z)).le]
    have hring : π x * q z * (imtmSelectProb w (e.symm (z, yRest)) j *
        imtmAccept w x (e.symm (z, yRest)) j) =
        π x * q z * imtmSelectProb w (e.symm (z, yRest)) j *
          imtmAccept w x (e.symm (z, yRest)) j := by ring
    rw [hring]
  rw [hL_rew, hR_rew, lintegral_lintegral_swap (hgL_meas.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun x => lintegral_congr fun yRest => ?_
  dsimp only [gL, gR]
  have hbal := imtm_swapped_pool_detailed_balance π q x z (e.symm (z, yRest)) j
    (hπ_pos x) (hπ_pos z) (hq_pos x) (hq_pos z)
    (fun k _ => (div_pos (hπ_pos _) (hq_pos _)).le)
  rw [hupd_ins z z yRest, hupd_ins x z yRest] at hbal
  rw [hbal]

/-- **Measure-Theoretic `H5a` Integral Detailed Balance for `K = m + 1 ≥ 1`:**
Lifts `imtm_swapped_pool_detailed_balance` via `measurePreserving_piFinSuccAbove` and Tonelli
over the i.i.d. auxiliary pool `Q^{\otimes m}` on arbitrary `σ`-finite `(Θ, μ)`. -/
theorem imtmKernel_integral_detailed_balance {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z))))
    (f : Θ → Θ → ℝ≥0∞) (hf_meas : Measurable (Function.uncurry f)) :
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ =
      ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ := by
  intro Q QK w
  have : IsProbabilityMeasure Q := hQ_prob
  have : IsProbabilityMeasure QK := inferInstance
  have : SigmaFinite QK := inferInstance
  have hsplit_lhs :
      (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∑ j : Fin (m + 1), ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ := by
    have h1 : ∀ x : Θ,
        ENNReal.ofReal (π x) *
          (∫⁻ y, ∑ j : Fin (m + 1),
            f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
        ∑ j : Fin (m + 1), ENNReal.ofReal (π x) *
          (∫⁻ y, f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) := by
      intro x
      have hm_y : ∀ j : Fin (m + 1), Measurable (fun y : Fin (m + 1) → Θ =>
          f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)) := fun j =>
        (hf_meas.comp ((measurable_const (a := x)).prodMk (measurable_pi_apply j))).mul
          (imtm_term_measurable_y π q hπ_meas hq_meas m x j)
      have hsum_y : (∫⁻ y, ∑ j : Fin (m + 1),
          f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
          ∑ j : Fin (m + 1), ∫⁻ y,
            f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK :=
        lintegral_finsetSum (μ := QK) Finset.univ (fun j _ => hm_y j)
      rw [hsum_y, Finset.mul_sum]
    rw [lintegral_congr h1]
    have hm_x : ∀ j : Fin (m + 1), Measurable (fun x : Θ =>
        ENNReal.ofReal (π x) *
          (∫⁻ y, f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK)) := by
      intro j
      have hprod : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          f p.1 (p.2 j) * ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) :=
        (hf_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).mul
          (imtm_term_measurable_prod π q hπ_meas hq_meas m j)
      exact (hπ_meas.ennreal_ofReal).mul hprod.lintegral_prod_right'
    exact lintegral_finsetSum (μ := μ) Finset.univ (fun j _ => hm_x j)
  have hsplit_rhs :
      (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∑ j : Fin (m + 1), ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ := by
    have h1 : ∀ x : Θ,
        ENNReal.ofReal (π x) *
          (∫⁻ y, ∑ j : Fin (m + 1),
            f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
        ∑ j : Fin (m + 1), ENNReal.ofReal (π x) *
          (∫⁻ y, f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) := by
      intro x
      have hm_y : ∀ j : Fin (m + 1), Measurable (fun y : Fin (m + 1) → Θ =>
          f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)) := by
        intro j
        have hpair : Measurable (fun y : Fin (m + 1) → Θ => (y j, x)) :=
          (measurable_pi_apply j).prodMk measurable_const
        exact (hf_meas.comp hpair).mul (imtm_term_measurable_y π q hπ_meas hq_meas m x j)
      have hsum_y : (∫⁻ y, ∑ j : Fin (m + 1),
          f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
          ∑ j : Fin (m + 1), ∫⁻ y,
            f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK :=
        lintegral_finsetSum (μ := QK) Finset.univ (fun j _ => hm_y j)
      rw [hsum_y, Finset.mul_sum]
    rw [lintegral_congr h1]
    have hm_x : ∀ j : Fin (m + 1), Measurable (fun x : Θ =>
        ENNReal.ofReal (π x) *
          (∫⁻ y, f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK)) := by
      intro j
      have hpi : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have hprod : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          f (p.2 j) p.1 * ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) :=
        (hf_meas.comp (hpi.prodMk measurable_fst)).mul
          (imtm_term_measurable_prod π q hπ_meas hq_meas m j)
      exact (hπ_meas.ennreal_ofReal).mul hprod.lintegral_prod_right'
    exact lintegral_finsetSum (μ := μ) Finset.univ (fun j _ => hm_x j)
  rw [hsplit_lhs, hsplit_rhs]
  exact Finset.sum_congr rfl fun j _ =>
    imtm_slot_integral_balance μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob f hf_meas j

private lemma imtm_kernel_split {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z))))
    (S : Set Θ) (hS : MeasurableSet S) (x : Θ) :
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    let accTot : ℝ≥0∞ :=
      ∫⁻ y, ∑ j : Fin (m + 1), ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK
    accTot ≤ 1 ∧
      ENNReal.ofReal (π x) * (imtmKernel μ π q hπ_meas hq_meas m hQ_prob x S) =
        ENNReal.ofReal (π x) *
          (∫⁻ y, ∑ j : Fin (m + 1),
            S.indicator 1 (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) +
        ENNReal.ofReal (π x) * (1 - accTot) * S.indicator 1 x := by
  intro Q QK w accTot
  have : IsProbabilityMeasure Q := hQ_prob
  have : IsProbabilityMeasure QK := inferInstance
  have hw_pos : ∀ z, 0 < w z := fun z => div_pos (hπ_pos z) (hq_pos z)
  have hle : accTot ≤ 1 := by
    calc
      accTot ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂QK := by
        refine lintegral_mono fun y => ?_
        have hterm_nn : ∀ j : Fin (m + 1), 0 ≤ imtmSelectProb w y j * imtmAccept w x y j := fun j =>
          mul_nonneg (div_nonneg (hw_pos _).le (Finset.sum_nonneg fun k _ => (hw_pos _).le))
            (imtm_accept_bounds w x y j (hw_pos x) (fun k => hw_pos _)).1.le
        have hsum_le : ∑ j : Fin (m + 1), imtmSelectProb w y j * imtmAccept w x y j ≤ 1 := by
          calc
            ∑ j : Fin (m + 1), imtmSelectProb w y j * imtmAccept w x y j
                ≤ ∑ j : Fin (m + 1), imtmSelectProb w y j :=
                  Finset.sum_le_sum fun j _ =>
                    mul_le_of_le_one_right
                      (div_nonneg (hw_pos _).le (Finset.sum_nonneg fun k _ => (hw_pos _).le))
                      (min_le_left _ _)
            _ = 1 := imtm_selectProb_sum_one (Nat.succ_pos m) w y (fun k => hw_pos _)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nn j)]
        exact (ENNReal.ofReal_le_ofReal hsum_le).trans (by simp)
      _ = 1 := by simp [IsProbabilityMeasure.measure_univ]
  refine ⟨hle, ?_⟩
  change ENNReal.ofReal (π x) *
    ((Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
        ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S +
      ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
        ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
        Measure.dirac x) S) = _
  rw [mul_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, mul_assoc]
  have h1 : (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S =
      ∫⁻ y, ∑ j : Fin (m + 1),
        S.indicator 1 (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK := by
    have hm_y : ∀ j : Fin (m + 1), Measurable (fun y : Fin (m + 1) → Θ =>
        S.indicator (1 : Θ → ℝ≥0∞) (y j) *
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)) := fun j =>
      ((measurable_const.indicator hS).comp (measurable_pi_apply j)).mul
        (imtm_term_measurable_y π q hπ_meas hq_meas m x j)
    have hsum_y : (∫⁻ y, ∑ j : Fin (m + 1),
        S.indicator (1 : Θ → ℝ≥0∞) (y j) *
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
        ∑ j : Fin (m + 1), ∫⁻ y,
          S.indicator (1 : Θ → ℝ≥0∞) (y j) *
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK :=
      lintegral_finsetSum (μ := QK) Finset.univ (fun j _ => hm_y j)
    rw [Measure.sum_apply _ hS, tsum_fintype, hsum_y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (measurable_pi_apply j) hS,
      withDensity_apply _ ((measurable_pi_apply j) hS),
      ← lintegral_indicator ((measurable_pi_apply j) hS)]
    refine lintegral_congr fun y => ?_
    by_cases hmem : y j ∈ S <;> simp [hmem]
  have h2 : (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ =
      accTot := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    dsimp only [accTot]
    have hsum_y : (∫⁻ y, ∑ j : Fin (m + 1),
        ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
        ∑ j : Fin (m + 1), ∫⁻ y,
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK :=
      lintegral_finsetSum (μ := QK) Finset.univ
        (fun j _ => imtm_term_measurable_y π q hπ_meas hq_meas m x j)
    rw [hsum_y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [h1, h2]

/-- **Main `H5a` Measure-Theoretic `π`-Stationarity & `SoundRewrite` for ALL `K = m + 1 ≥ 1`:** -/
theorem imtmKernel_stationary {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    let πMeas := μ.withDensity (fun x => ENNReal.ofReal (π x))
    πMeas.bind (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) = πMeas := by
  intro πMeas
  let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
  have : IsProbabilityMeasure Q := hQ_prob
  let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
  have : IsProbabilityMeasure QK := inferInstance
  have : SigmaFinite QK := inferInstance
  let w := imtmWeight π q
  ext S hS
  have hπ_ofReal : Measurable (fun x : Θ => ENNReal.ofReal (π x)) := hπ_meas.ennreal_ofReal
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul₀ hπ_ofReal.aemeasurable
      ((imtmKernel μ π q hπ_meas hq_meas m hQ_prob).measurable_coe hS).aemeasurable,
    withDensity_apply _ hS]
  let accTot : Θ → ℝ≥0∞ := fun x =>
    ∫⁻ y, ∑ j : Fin (m + 1), ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK
  have haccTot_le : ∀ x, accTot x ≤ 1 := fun x =>
    (imtm_kernel_split μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob S hS x).1
  have hsplit : ∀ x : Θ,
      ENNReal.ofReal (π x) * (imtmKernel μ π q hπ_meas hq_meas m hQ_prob x S) =
        ENNReal.ofReal (π x) *
          (∫⁻ y, ∑ j : Fin (m + 1),
            S.indicator 1 (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) +
        ENNReal.ofReal (π x) * (1 - accTot x) * S.indicator 1 x := fun x =>
    (imtm_kernel_split μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob S hS x).2
  have haccTot_meas : Measurable accTot :=
    (Finset.measurable_sum Finset.univ fun j _ =>
      imtm_term_measurable_prod π q hπ_meas hq_meas m j).lintegral_prod_right'
  change (∫⁻ x, ENNReal.ofReal (π x) * (imtmKernel μ π q hπ_meas hq_meas m hQ_prob x S) ∂μ) = _
  rw [lintegral_congr hsplit]
  have h1_meas : Measurable (fun x : Θ =>
      ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          S.indicator 1 (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK)) := by
    have hsum_m : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
        ∑ j : Fin (m + 1),
          S.indicator (1 : Θ → ℝ≥0∞) (p.2 j) *
            ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) := by
      refine Finset.measurable_sum Finset.univ fun j _ => ?_
      have hpi : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have hind : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => S.indicator (1 : Θ → ℝ≥0∞) (p.2 j)) :=
        (measurable_const.indicator hS).comp hpi
      exact hind.mul (imtm_term_measurable_prod π q hπ_meas hq_meas m j)
    exact (hπ_meas.ennreal_ofReal).mul hsum_m.lintegral_prod_right'
  rw [lintegral_add_left h1_meas]
  have hfS : Measurable (Function.uncurry (fun (_ : Θ) (z : Θ) => S.indicator (1 : Θ → ℝ≥0∞) z)) :=
    (measurable_const.indicator hS).comp measurable_snd
  have hbal := imtmKernel_integral_detailed_balance μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob
    (fun _ z => S.indicator 1 z) hfS
  rw [hbal]
  have h1_rew :
      (∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          S.indicator 1 x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (π x) * accTot x * S.indicator 1 x ∂μ := by
    refine lintegral_congr fun x => ?_
    have hpull : (∫⁻ y, ∑ j : Fin (m + 1),
        S.indicator 1 x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) =
        S.indicator 1 x * accTot x := by
      simp_rw [← Finset.mul_sum]
      exact lintegral_const_mul' _ _ (by by_cases h : x ∈ S <;> simp [h])
    rw [hpull]
    ring
  rw [h1_rew]
  have h1_meas' : Measurable (fun x : Θ => ENNReal.ofReal (π x) * accTot x * S.indicator 1 x) :=
    ((hπ_meas.ennreal_ofReal).mul haccTot_meas).mul (measurable_const.indicator hS)
  rw [← lintegral_add_left h1_meas', ← lintegral_indicator hS]
  refine lintegral_congr fun x => ?_
  by_cases hmem : x ∈ S
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [← mul_add, add_tsub_cancel_of_le (haccTot_le x), mul_one]
  · simp only [Set.indicator_of_notMem hmem, mul_zero, add_zero]

theorem imtmKernel_soundRewrite {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    let πMeas := μ.withDensity (fun x => ENNReal.ofReal (π x))
    SoundRewrite πMeas πMeas (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) where
  markov := imtmKernel_isMarkov μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob
  sound := imtmKernel_stationary μ π q hπ_meas hq_meas hπ_pos hq_pos m hQ_prob

/-- **Exact `K = 1` Reduction to Standard IMH:** -/
theorem imtmAccept_one_eq_imh {Θ : Type*} (π q : Θ → ℝ) (x : Θ) (y : Fin 1 → Θ)
    (hπx : 0 < π x) (hqx : 0 < q x) (hqy : 0 < q (y 0)) :
    imtmAccept (imtmWeight π q) x y 0 = imhAccept π q x (y 0) ∧
      imtmAccept (imtmWeight π q) x y 0 =
        min 1 (imtmWeight π q (y 0) / imtmWeight π q x) := by
  have h1 : imtmAccept (imtmWeight π q) x y 0 =
      min 1 (imtmWeight π q (y 0) / imtmWeight π q x) := by
    simp [imtmAccept, imtmPoolSum]
  refine ⟨?_, h1⟩
  rw [h1]
  unfold imhAccept imtmWeight
  congr 1
  field_simp [hπx.ne', hqx.ne', hqy.ne']

/-- **Auxiliary-Pool Acceptance Dominance (`H5a`):**
Whenever `0 < w(y_j) ≤ w(x)` and auxiliary weights `w(y_k) ≥ 0` (`k ≠ j`), the `K`-try reuse
acceptance probability dominates the single-try IMH acceptance ratio `min 1 (w(y_j) / w(x))`. -/
theorem imtmAccept_ge_imh_of_le {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwyj : 0 < w (y j)) (hle : w (y j) ≤ w x) (haux : ∀ k ≠ j, 0 ≤ w (y k)) :
    min 1 (w (y j) / w x) ≤ imtmAccept w x y j := by
  set S : ℝ := ∑ k ∈ Finset.univ.erase j, w (y k)
  have hS : 0 ≤ S := Finset.sum_nonneg fun k hk => haux k (Finset.ne_of_mem_erase hk)
  have hwx : 0 < w x := lt_of_lt_of_le hwyj hle
  have hnum : imtmPoolSum w y = w (y j) + S := by
    unfold imtmPoolSum
    exact (Finset.add_sum_erase Finset.univ (fun k => w (y k)) (Finset.mem_univ j)).symm
  have hden : imtmPoolSum w (Function.update y j x) = w x + S :=
    imtm_slot_replacement_sum w x y j
  unfold imtmAccept
  rw [hnum, hden]
  refine min_le_min le_rfl ?_
  rw [div_le_div_iff₀ hwx (by linarith)]
  nlinarith

/-- **Negative Control (`H5a`) — Wrong Reverse Denominator (`K * w(x)`) Breaks Detailed Balance
and `π`-Stationarity:**
On a 2-state space (`Fin 2`) with `K = 2`, `π = (3/4, 1/4)`, `q = (1/2, 1/2)`, replacing the
exact reused-pool reverse denominator `w(x) + S_{-j}` by `2 * w(x)` strictly violates both
detailed balance and `π`-stationarity. -/
theorem imtm_wrong_reverse_denom_breaks_balance :
    let π : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w := imtmWeight π q
    let badAccept (x : Fin 2) (y : Fin 2 → Fin 2) : ℝ :=
      min 1 (imtmPoolSum w y / (2 * w x))
    let badFlow (x z : Fin 2) : ℝ :=
      ∑ y : Fin 2 → Fin 2, (∏ k : Fin 2, q (y k)) *
        ∑ j : Fin 2, if y j = z then imtmSelectProb w y j * badAccept x y else 0
    let badKernel (x z : Fin 2) : ℝ :=
      badFlow x z + if z = x then (1 - ∑ u : Fin 2, badFlow x u) else 0
    (π 0 * badKernel 0 1 ≠ π 1 * badKernel 1 0) ∧
      (∑ x : Fin 2, π x * badKernel x 0 ≠ π 0) := by
  dsimp only
  have hsum : ∀ (f : (Fin 2 → Fin 2) → ℝ),
      (∑ y : Fin 2 → Fin 2, f y) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 : g 0 = 0 ∨ g 0 = 1 := by generalize g 0 = a; fin_cases a <;> simp
      have h1 : g 1 = 0 ∨ g 1 = 1 := by generalize g 1 = a; fin_cases a <;> simp
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    rw [hcard]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  constructor
  · simp only [Fin.sum_univ_two, Fin.prod_univ_two, hsum, imtmSelectProb, imtmPoolSum, imtmWeight]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.prod_univ_two, hsum, imtmSelectProb, imtmPoolSum, imtmWeight]
    norm_num

/-! ## Section 3: `H4` — `FreezeGuard` Two-Phase Stationarity & Rotated Householder-HMC Invariance -/

/-! ### 3.1 Exact Householder-Rotated HMC Leapfrog Invariance (`_rotated_hmc_step_inplace`) -/

/-- Rotated HMC momentum kick `(q, p) ↦ (q, p - δ • (Lᵀ *ᵥ ∇U(q)))`. -/
def rotKickStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (δ : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  (s.1, s.2 - δ • (Lᵀ *ᵥ gradU s.1))

/-- Rotated HMC position drift `(q, p) ↦ (q + δ • (L *ᵥ p), p)`. -/
def rotDriftStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ) (δ : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  (s.1 + δ • (L *ᵥ s.2), s.2)

/-- Single Householder-rotated HMC leapfrog step:
`p_{1/2} = p - (ε/2) Lᵀ ∇U(q)`, `q' = q + ε L p_{1/2}`, `p' = p_{1/2} - (ε/2) Lᵀ ∇U(q')`. -/
def rotLeapfrogStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  rotKickStep L gradU (ε / 2) (rotDriftStep L ε (rotKickStep L gradU (ε / 2) s))

/-- `n`-step rotated HMC leapfrog rollout `Φ_{L,ε}^n`. -/
def rotLeapfrogRollout {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ℕ → (Fin D → ℝ) × (Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ)
  | 0, s => s
  | n + 1, s => rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε n s)

/-- Separable rotated-HMC Hamiltonian `H(q, p) = U(q) + (1 / 2) ‖p‖²`. -/
def rotHamiltonian {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  U s.1 + (1 / 2 : ℝ) * (s.2 ⬝ᵥ s.2)

/-- Energy change `ΔH(s) = H(Φ_{L,ε}^n s) - H(s)` along an `n`-step rotated leapfrog rollout. -/
def rotDeltaH {D : ℕ} (U : (Fin D → ℝ) → ℝ) (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) (n : ℕ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  rotHamiltonian U (rotLeapfrogRollout L gradU ε n s) - rotHamiltonian U s

/-- `L`-adapted symplectic 2-form `ω_L(v, w) = (L⁻¹ v₁) ⬝ᵥ w₂ - v₂ ⬝ᵥ (L⁻¹ w₁)` on phase space
(pullback of canonical `ω` along `(q, p) = (L u, p)`). -/
def adaptedSymplecticForm {D : ℕ} (Linv : Matrix (Fin D) (Fin D) ℝ)
    (v w : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  (Linv *ᵥ v.1) ⬝ᵥ w.2 - v.2 ⬝ᵥ (Linv *ᵥ w.1)

/-- Standard `D`-dimensional isotropic Gaussian density `∏_j φ(p_j)`. -/
def rotStdGaussPdf {D : ℕ} (p : Fin D → ℝ) : ℝ :=
  ∏ j : Fin D, ProbabilityTheory.gaussianPDFReal 0 1 (p j)

theorem rotLeapfrogStep_reversible {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    momFlip (rotLeapfrogStep L gradU ε (momFlip (rotLeapfrogStep L gradU ε s))) = s := by
  have hstep : ∀ x, rotLeapfrogStep L gradU ε x =
      kickStep (fun q => Lᵀ *ᵥ gradU q) (ε / 2)
        (driftStep L ε (kickStep (fun q => Lᵀ *ᵥ gradU q) (ε / 2) x)) := fun _ => rfl
  have hK : ∀ (δ : ℝ) (y : (Fin D → ℝ) × (Fin D → ℝ)),
      momFlip (kickStep (fun q => Lᵀ *ᵥ gradU q) δ y) =
        kickStep (fun q => Lᵀ *ᵥ gradU q) (-δ) (momFlip y) := fun δ y => by
    have := kickStep_momFlip_conj (fun q => Lᵀ *ᵥ gradU q) δ (momFlip y)
    rwa [momFlip_involutive] at this
  have hD : ∀ (δ : ℝ) (y : (Fin D → ℝ) × (Fin D → ℝ)),
      momFlip (driftStep L δ y) = driftStep L (-δ) (momFlip y) := fun δ y => by
    have := driftStep_momFlip_conj L δ (momFlip y)
    rwa [momFlip_involutive] at this
  rw [hstep, hstep, hK, hD, hK, momFlip_involutive,
    kickStep_neg_cancel, driftStep_neg_cancel, kickStep_neg_cancel]

theorem rotLeapfrogRollout_reversible {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ∀ (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)),
      momFlip (rotLeapfrogRollout L gradU ε n
        (momFlip (rotLeapfrogRollout L gradU ε n s))) = s
  | 0, s => by simp [rotLeapfrogRollout]
  | n + 1, s => by
    have hcomm : ∀ (k : ℕ) (x : (Fin D → ℝ) × (Fin D → ℝ)),
        rotLeapfrogRollout L gradU ε (k + 1) x =
          rotLeapfrogRollout L gradU ε k (rotLeapfrogStep L gradU ε x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        change rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε (k + 1) x) = _
        rw [ih x]; rfl
    change momFlip (rotLeapfrogRollout L gradU ε (n + 1)
      (momFlip (rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε n s)))) = s
    rw [hcomm n]
    have hstep := rotLeapfrogStep_reversible L gradU ε (rotLeapfrogRollout L gradU ε n s)
    have hinner :
        rotLeapfrogStep L gradU ε
          (momFlip (rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε n s))) =
        momFlip (rotLeapfrogRollout L gradU ε n s) := by
      calc
        _ = momFlip (momFlip (rotLeapfrogStep L gradU ε
              (momFlip (rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε n s))))) :=
              (momFlip_involutive _).symm
        _ = momFlip (rotLeapfrogRollout L gradU ε n s) := by rw [hstep]
    rw [hinner]
    exact rotLeapfrogRollout_reversible L gradU ε n s

theorem rotLeapfrogStep_measurePreserving {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU) (ε : ℝ) :
    MeasurePreserving (rotLeapfrogStep L gradU ε)
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))) := by
  have hgradL : Measurable (fun q : Fin D → ℝ => Lᵀ *ᵥ gradU q) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin Lᵀ)).measurable.comp hgrad
  exact ((kickStep_measurePreserving (fun q => Lᵀ *ᵥ gradU q) hgradL (ε / 2)).comp
    (driftStep_measurePreserving L ε)).comp
    (kickStep_measurePreserving (fun q => Lᵀ *ᵥ gradU q) hgradL (ε / 2))

theorem rotLeapfrogRollout_measurePreserving {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU) (ε : ℝ) :
    ∀ n : ℕ,
      MeasurePreserving (rotLeapfrogRollout L gradU ε n)
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))
  | 0 => MeasurePreserving.id _
  | n + 1 =>
    (rotLeapfrogStep_measurePreserving L gradU hgrad ε).comp
      (rotLeapfrogRollout_measurePreserving L gradU hgrad ε n)

/-- **Exact Whitened-Coordinate Conjugacy (`q = L u`):**
`rotLeapfrogStep L gradU ε (L u, p)` equals `(L u', p')` where `(u', p')` is the standard
identity-mass leapfrog step on `Ũ(u) = U(L u)` with gradient `∇Ũ(u) = Lᵀ ∇U(L u)`. -/
theorem rotLeapfrogStep_whitened_conjugacy {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (u p : Fin D → ℝ) :
    let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
    let res := rotLeapfrogStep 1 gradTilde ε (u, p)
    rotLeapfrogStep L gradU ε (L *ᵥ u, p) = (L *ᵥ res.1, res.2) := by
  dsimp only [rotLeapfrogStep, rotKickStep, rotDriftStep]
  simp only [Matrix.transpose_one, Matrix.one_mulVec]
  have hpos : L *ᵥ u + ε • (L *ᵥ (p - (ε / 2) • (Lᵀ *ᵥ gradU (L *ᵥ u)))) =
      L *ᵥ (u + ε • (p - (ε / 2) • (Lᵀ *ᵥ gradU (L *ᵥ u)))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hpos]

theorem rotLeapfrogRollout_whitened_conjugacy {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ∀ (n : ℕ) (u p : Fin D → ℝ),
      let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
      let res := rotLeapfrogRollout 1 gradTilde ε n (u, p)
      rotLeapfrogRollout L gradU ε n (L *ᵥ u, p) = (L *ᵥ res.1, res.2)
  | 0, u, p => by simp [rotLeapfrogRollout]
  | n + 1, u, p => by
    dsimp only [rotLeapfrogRollout]
    have ih := rotLeapfrogRollout_whitened_conjugacy L gradU ε n u p
    dsimp only at ih
    rw [ih]
    exact rotLeapfrogStep_whitened_conjugacy L gradU ε _ _

/-- **Exact Canonical Symplectic 2-Form Preservation in Whitened Coordinates `(u, p)`:**
When `gradU` has symmetric Hessian `H q` at every `q`, the whitened gradient
`∇Ũ(u) = Lᵀ ∇U(L u)` has symmetric Hessian `Lᵀ H(L u) L`, and the Fréchet derivative of
`rotLeapfrogRollout 1 gradTilde ε n` preserves the canonical symplectic 2-form `symplecticForm`. -/
theorem rotLeapfrogRollout_whitened_hasFDerivAt_symplectic {D : ℕ}
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (H : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
    ∃ dΦ : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)),
      HasFDerivAt (rotLeapfrogRollout 1 gradTilde ε n) dΦ s ∧
      ∀ v w, symplecticForm (dΦ v) (dΦ w) = symplecticForm v w := by
  intro gradTilde
  let HTilde : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ := fun u => Lᵀ * H (L *ᵥ u) * L
  have hHTilde_sym : ∀ u, (HTilde u)ᵀ = HTilde u := by
    intro u
    dsimp only [HTilde]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHsym (L *ᵥ u),
      Matrix.mul_assoc]
  have hgradTilde : ∀ u, HasFDerivAt gradTilde
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (HTilde u))) u := by
    intro u
    have hL1 : HasFDerivAt (fun w : Fin D → ℝ => L *ᵥ w)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)) u :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).hasFDerivAt
    have hL2 : HasFDerivAt (fun y : Fin D → ℝ => Lᵀ *ᵥ y)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Lᵀ)) (gradU (L *ᵥ u)) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Lᵀ)).hasFDerivAt
    have hcomp := hL2.comp u ((hgrad (L *ᵥ u)).comp u hL1)
    have hlin : LinearMap.toContinuousLinearMap (Matrix.mulVecLin (HTilde u)) =
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Lᵀ)).comp
          ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H (L *ᵥ u)))).comp
            (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L))) := by
      ext v i
      change ((HTilde u) *ᵥ v) i = (Lᵀ *ᵥ (H (L *ᵥ u) *ᵥ (L *ᵥ v))) i
      simp [HTilde, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rwa [hlin]
  have hstep_eq : ∀ x, rotLeapfrogStep 1 gradTilde ε x =
      omelyanMn2Step gradTilde 1 ε (1 / 2) x := by
    intro x
    unfold rotLeapfrogStep rotKickStep rotDriftStep omelyanMn2Step kickStep driftStep
    have h0 : ((1 - 2 * (1 / 2 : ℝ)) * ε) = 0 := by ring
    have hhalf : (1 / 2 : ℝ) * ε = ε / 2 := by ring
    rw [h0, hhalf, Matrix.transpose_one]
    simp only [zero_smul, sub_zero, Matrix.one_mulVec]
    have hq : x.1 + ε • (x.2 - (ε / 2) • gradTilde x.1) =
        x.1 + (ε / 2) • (x.2 - (ε / 2) • gradTilde x.1) +
          (ε / 2) • (x.2 - (ε / 2) • gradTilde x.1) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hq]
  have hroll_eq : ∀ k x, rotLeapfrogRollout 1 gradTilde ε k x =
      omelyanMn2Rollout gradTilde 1 ε (1 / 2) k x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change rotLeapfrogStep 1 gradTilde ε (rotLeapfrogRollout 1 gradTilde ε k x) =
        omelyanMn2Step gradTilde 1 ε (1 / 2) (omelyanMn2Rollout gradTilde 1 ε (1 / 2) k x)
      rw [ih x, hstep_eq]
  have hfun : rotLeapfrogRollout 1 gradTilde ε n =
      omelyanMn2Rollout gradTilde 1 ε (1 / 2) n := funext (hroll_eq n)
  rw [hfun]
  exact omelyanMn2Rollout_hasFDerivAt_symplectic gradTilde HTilde hgradTilde hHTilde_sym
    1 Matrix.transpose_one ε (1 / 2) n s

/-- **Exact `L`-Adapted Symplectic 2-Form Preservation in `(q, p)` Coordinates:**
For any invertible `L` (`Linv * L = 1`, `L * Linv = 1`, in particular `L = householderPrecond V d`),
the Fréchet derivative of `rotLeapfrogRollout L gradU ε n` preserves `adaptedSymplecticForm Linv`. -/
theorem rotLeapfrogRollout_adapted_hasFDerivAt_symplectic {D : ℕ}
    (L Linv : Matrix (Fin D) (Fin D) ℝ)
    (hLLinv : L * Linv = 1) (hLinvL : Linv * L = 1)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (H : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    ∃ dΦ : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)),
      HasFDerivAt (rotLeapfrogRollout L gradU ε n) dΦ s ∧
      ∀ v w, adaptedSymplecticForm Linv (dΦ v) (dΦ w) = adaptedSymplecticForm Linv v w := by
  let fwd : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).prodMap (ContinuousLinearMap.id ℝ _)
  let bwd : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Linv)).prodMap (ContinuousLinearMap.id ℝ _)
  obtain ⟨dTilde, hdTilde, hsym⟩ :=
    rotLeapfrogRollout_whitened_hasFDerivAt_symplectic L gradU H hgrad hHsym ε n (bwd s)
  have hconj : rotLeapfrogRollout L gradU ε n =
      fun x => fwd (rotLeapfrogRollout 1 (fun w => Lᵀ *ᵥ gradU (L *ᵥ w)) ε n (bwd x)) := by
    funext ⟨q, p⟩
    have hq : L *ᵥ (Linv *ᵥ q) = q := by rw [Matrix.mulVec_mulVec, hLLinv, Matrix.one_mulVec]
    have h := rotLeapfrogRollout_whitened_conjugacy L gradU ε n (Linv *ᵥ q) p
    dsimp only at h
    rw [hq] at h
    exact h
  rw [hconj]
  refine ⟨fwd.comp (dTilde.comp bwd), (fwd.hasFDerivAt.comp s (hdTilde.comp s bwd.hasFDerivAt)),
    fun v w => ?_⟩
  have hform : ∀ a b : (Fin D → ℝ) × (Fin D → ℝ),
      adaptedSymplecticForm Linv (fwd a) (fwd b) = symplecticForm a b := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [adaptedSymplecticForm, symplecticForm, fwd, Matrix.mulVec_mulVec, hLinvL]
  have hform_bwd : ∀ a b : (Fin D → ℝ) × (Fin D → ℝ),
      symplecticForm (bwd a) (bwd b) = adaptedSymplecticForm Linv a b := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [adaptedSymplecticForm, symplecticForm, bwd]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hform, hsym, hform_bwd]

theorem rotHamiltonian_momFlip {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    rotHamiltonian U (momFlip s) = rotHamiltonian U s := by
  rcases s with ⟨q, p⟩
  simp [rotHamiltonian, momFlip, neg_dotProduct, dotProduct_neg]

theorem rotDeltaH_rev {D : ℕ} (U : (Fin D → ℝ) → ℝ) (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) (n : ℕ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    rotDeltaH U L gradU ε n (momFlip (rotLeapfrogRollout L gradU ε n s)) =
      -rotDeltaH U L gradU ε n s := by
  unfold rotDeltaH
  have hrev := rotLeapfrogRollout_reversible L gradU ε n s
  have hflip : rotLeapfrogRollout L gradU ε n (momFlip (rotLeapfrogRollout L gradU ε n s)) =
      momFlip s := by
    calc
      _ = momFlip (momFlip (rotLeapfrogRollout L gradU ε n
            (momFlip (rotLeapfrogRollout L gradU ε n s)))) := (momFlip_involutive _).symm
      _ = momFlip s := by rw [hrev]
  rw [hflip, rotHamiltonian_momFlip, rotHamiltonian_momFlip]
  ring

/-- **Pointwise Boltzmann Detailed Balance for Rotated Householder-HMC:** -/
theorem rotHmc_mh_detailed_balance {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ) (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    let s' := rotLeapfrogRollout L gradU ε n s
    let dH := rotDeltaH U L gradU ε n s
    let dHrev := rotDeltaH U L gradU ε n (momFlip s')
    Real.exp (-rotHamiltonian U s) * min 1 (Real.exp (-dH)) =
      Real.exp (-rotHamiltonian U (momFlip s')) * min 1 (Real.exp (-dHrev)) := by
  intro s' dH dHrev
  rw [show dHrev = -dH from rotDeltaH_rev U L gradU ε n s, neg_neg, rotHamiltonian_momFlip,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add, ← Real.exp_add]
  have h1 : -rotHamiltonian U s + -dH = -rotHamiltonian U s' := by
    dsimp only [dH, rotDeltaH, s']; ring
  have h2 : -rotHamiltonian U s' + dH = -rotHamiltonian U s := by
    dsimp only [dH, rotDeltaH, s']; ring
  rw [h1, h2, min_comm]

/-- **Phase-Space Integral Boltzmann Skew-Detailed Balance for Rotated HMC:** -/
theorem rotHmc_integral_detailed_balance {D : ℕ}
    (U : (Fin D → ℝ) → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ)
    (f : ((Fin D → ℝ) × (Fin D → ℝ)) → ((Fin D → ℝ) × (Fin D → ℝ)) → ℝ≥0∞) :
    let Φ := rotLeapfrogRollout L gradU ε n
    let μ := (volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))
    let w : ((Fin D → ℝ) × (Fin D → ℝ)) → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s)))
    ∫⁻ s, w s * f s (Φ s) ∂μ = ∫⁻ s, w s * f (momFlip (Φ s)) (momFlip s) ∂μ := by
  intro Φ μ w
  have hΦ_mp : MeasurePreserving Φ μ μ :=
    rotLeapfrogRollout_measurePreserving L gradU hgrad ε n
  have hR_mp : MeasurePreserving (momFlip (d := D)) μ μ := momFlip_measurePreserving
  have hT_mp : MeasurePreserving (momFlip ∘ Φ) μ μ := hR_mp.comp hΦ_mp
  have hinv : Function.LeftInverse (momFlip ∘ Φ) (momFlip ∘ Φ) := fun s =>
    rotLeapfrogRollout_reversible L gradU ε n s
  have hT_emb : MeasurableEmbedding (momFlip ∘ Φ) :=
    (MeasurableEquiv.mk ⟨momFlip ∘ Φ, momFlip ∘ Φ, hinv, hinv⟩
      hT_mp.measurable hT_mp.measurable).measurableEmbedding
  rw [← hT_mp.lintegral_comp_emb hT_emb (fun s => w s * f (momFlip (Φ s)) (momFlip s))]
  refine lintegral_congr fun s => ?_
  simp only [Function.comp_apply]
  have hrev : Φ (momFlip (Φ s)) = momFlip s := by
    have h := rotLeapfrogRollout_reversible L gradU ε n s
    calc
      Φ (momFlip (Φ s)) = momFlip (momFlip (Φ (momFlip (Φ s)))) := (momFlip_involutive _).symm
      _ = momFlip s := by rw [h]
  have hw_eq : w (momFlip (Φ s)) = w s := by
    dsimp only [w]
    congr 1
    exact (rotHmc_mh_detailed_balance U L gradU ε n s).symm
  rw [hw_eq, hrev, momFlip_involutive, momFlip_involutive]

/-- Full Rotated Householder-HMC Markov transition kernel on position space `Fin D → ℝ`:
refreshes `p ~ N(0, I_D)`, integrates `n` steps of `rotLeapfrogRollout L gradU ε n`, applies
Metropolis–Hastings accept/reject with `min 1 (exp (-ΔH))`, and projects to the new position. -/
def rotHmcKernel {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    Kernel (Fin D → ℝ) (Fin D → ℝ) where
  toFun q :=
    let Φ := rotLeapfrogRollout L gradU ε n
    let α : (Fin D → ℝ) × (Fin D → ℝ) → ℝ := fun s =>
      min 1 (Real.exp (-rotDeltaH U L gradU ε n s))
    let pGauss : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
    (pGauss.withDensity (fun p => ENNReal.ofReal (α (q, p)))).map (fun p => (Φ (q, p)).1) +
      (∫⁻ p, ENNReal.ofReal (1 - α (q, p)) ∂pGauss) • Measure.dirac q
  measurable' := by
    let Φ := rotLeapfrogRollout L gradU ε n
    have hΦ_meas : Measurable Φ :=
      (rotLeapfrogRollout_measurePreserving L gradU hgrad ε n).measurable
    have hH_meas : Measurable (rotHamiltonian U) := by
      unfold rotHamiltonian
      have hsq : Measurable (fun p : Fin D → ℝ => p ⬝ᵥ p) := by
        unfold dotProduct
        exact Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).mul (measurable_pi_apply i)
      exact (hU.comp measurable_fst).add (measurable_const.mul (hsq.comp measurable_snd))
    have hα_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) :=
      measurable_const.min
        (Real.continuous_exp.measurable.comp ((hH_meas.comp hΦ_meas).sub hH_meas).neg)
    let pGauss : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
    have hp_prob : IsProbabilityMeasure pGauss := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hind : ∀ k : ℕ, ∫⁻ p : Fin k → ℝ, ENNReal.ofReal (rotStdGaussPdf p) = 1 := by
        intro k
        induction k with
        | zero =>
          simp [rotStdGaussPdf, volume_pi]
        | succ k ih =>
          have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
            (fun _ : Fin (k + 1) => ℝ) 0
          rw [← hmp.symm.lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
          have hfact : ∀ x : ℝ × (Fin k → ℝ),
              ENNReal.ofReal (rotStdGaussPdf
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm x)) =
              ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
                ENNReal.ofReal (rotStdGaussPdf x.2) := by
            intro ⟨u, rest⟩
            unfold rotStdGaussPdf
            rw [Fin.prod_univ_succ,
              ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [lintegral_congr hfact]
          have hmeas_prod : Measurable (fun x : ℝ × (Fin k → ℝ) =>
              ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
                ENNReal.ofReal (rotStdGaussPdf x.2)) :=
            ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp measurable_fst).ennreal_ofReal.mul
              ((Finset.measurable_prod Finset.univ fun j _ =>
                (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)).comp
                measurable_snd).ennreal_ofReal
          rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih, mul_one]
          exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
      exact hind D
    have : IsProbabilityMeasure pGauss := hp_prob
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h1 : Measurable (fun q : Fin D → ℝ =>
        ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
          (fun p => (Φ (q, p)).1)) S) := by
      have hrew : (fun q : Fin D → ℝ =>
          ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) S) =
          fun q => ∫⁻ p, S.indicator 1 (Φ (q, p)).1 *
            ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss := by
        funext q
        have hqΦ : Measurable (fun p : Fin D → ℝ => (Φ (q, p)).1) :=
          measurable_fst.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
        rw [Measure.map_apply hqΦ hS, withDensity_apply _ (hqΦ hS), ← lintegral_indicator (hqΦ hS)]
        refine lintegral_congr fun p => ?_
        by_cases hmem : (Φ (q, p)).1 ∈ S <;> simp [hmem]
      rw [hrew]
      exact (((measurable_const.indicator hS).comp (measurable_fst.comp hΦ_meas)).mul
        hα_meas.ennreal_ofReal).lintegral_prod_right'
    have hrej : Measurable (fun q : Fin D → ℝ =>
        ∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) :=
      ((measurable_const.sub hα_meas).ennreal_ofReal).lintegral_prod_right'
    have h2 : Measurable (fun q : Fin D → ℝ =>
        ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
          Measure.dirac q) S) := by
      have hrew : (fun q : Fin D → ℝ =>
          ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S) =
          fun q => (∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) *
            S.indicator 1 q := by
        funext q
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact hrej.mul (measurable_const.indicator hS)
    have htot : (fun q : Fin D → ℝ =>
        (((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) +
          (∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S) =
        fun q =>
          ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) S +
          ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S := by
      funext q; simp
    rw [htot]
    exact h1.add h2

private lemma rotStdGaussPdf_lintegral_one (D : ℕ) :
    ∫⁻ p : Fin D → ℝ, ENNReal.ofReal (rotStdGaussPdf p) = 1 := by
  induction D with
  | zero =>
    simp [rotStdGaussPdf, volume_pi]
  | succ k ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => ℝ) 0
    rw [← hmp.symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
    have hfact : ∀ x : ℝ × (Fin k → ℝ),
        ENNReal.ofReal (rotStdGaussPdf
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm x)) =
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
          ENNReal.ofReal (rotStdGaussPdf x.2) := by
      intro ⟨u, rest⟩
      unfold rotStdGaussPdf
      rw [Fin.prod_univ_succ,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [lintegral_congr hfact]
    have hmeas_prod : Measurable (fun x : ℝ × (Fin k → ℝ) =>
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
          ENNReal.ofReal (rotStdGaussPdf x.2)) :=
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp measurable_fst).ennreal_ofReal.mul
        ((Finset.measurable_prod Finset.univ fun j _ =>
          (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)).comp
          measurable_snd).ennreal_ofReal
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih, mul_one]
    exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma rotStdGaussPdf_eq_const_mul_exp {D : ℕ} (p : Fin D → ℝ) :
    rotStdGaussPdf p =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ D * Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ p))) := by
  unfold rotStdGaussPdf dotProduct
  have hterm : ∀ j : Fin D, ProbabilityTheory.gaussianPDFReal 0 1 (p j) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 / 2 : ℝ) * (p j * p j))) := by
    intro j
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem rotHmcKernel_isMarkov {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    IsMarkovKernel (rotHmcKernel U hU L gradU hgrad ε n) := by
  let Φ := rotLeapfrogRollout L gradU ε n
  have hΦ_meas : Measurable Φ :=
    (rotLeapfrogRollout_measurePreserving L gradU hgrad ε n).measurable
  have hH_meas : Measurable (rotHamiltonian U) := by
    unfold rotHamiltonian
    have hsq : Measurable (fun p : Fin D → ℝ => p ⬝ᵥ p) := by
      unfold dotProduct
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).mul (measurable_pi_apply i)
    exact (hU.comp measurable_fst).add (measurable_const.mul (hsq.comp measurable_snd))
  have hα_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) :=
    measurable_const.min
      (Real.continuous_exp.measurable.comp ((hH_meas.comp hΦ_meas).sub hH_meas).neg)
  let pGauss : Measure (Fin D → ℝ) :=
    (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
  refine ⟨fun q => ⟨?_⟩⟩
  change ((pGauss.withDensity (fun p =>
      ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
        (fun p => (Φ (q, p)).1) +
    (∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
      Measure.dirac q) Set.univ = 1
  have hqΦ : Measurable (fun p : Fin D → ℝ => (Φ (q, p)).1) :=
    measurable_fst.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
  simp only [FunLike.coe_add, Pi.add_apply, Measure.map_apply hqΦ MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ q), mul_one]
  have hmeas_q : Measurable (fun p : Fin D → ℝ =>
      ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))))) :=
    (hα_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← lintegral_add_left hmeas_q]
  have hsum : ∀ p : Fin D → ℝ,
      ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) +
        ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) = 1 := by
    intro p
    have hnn : 0 ≤ min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))) :=
      le_min zero_le_one (Real.exp_pos _).le
    have hle : min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))) ≤ 1 := min_le_left _ _
    rw [← ENNReal.ofReal_add hnn (by linarith)]
    simp
  simp_rw [hsum, lintegral_one]
  dsimp only [pGauss]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact rotStdGaussPdf_lintegral_one D

/-- **Main `H4` Rotated Householder-HMC `π`-Marginal Invariance:**
The full rotated-HMC transition kernel (isotropic Gaussian momentum refresh + `n`-step
`rotLeapfrogRollout L gradU ε n` + MH accept/reject) leaves the unnormalized Boltzmann target
`πMeas = volume.withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))` strictly invariant
for EVERY frozen matrix `L` (in particular `L = householderPrecond V d`), step size `ε`,
and leapfrog count `n`. -/
theorem rotHmcKernel_pi_invariant {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    πMeas.bind (rotHmcKernel U hU L gradU hgrad ε n) = πMeas := by
  intro πMeas
  let Φ := rotLeapfrogRollout L gradU ε n
  have hΦ_meas : Measurable Φ :=
    (rotLeapfrogRollout_measurePreserving L gradU hgrad ε n).measurable
  have hH_meas : Measurable (rotHamiltonian U) := by
    unfold rotHamiltonian
    have hsq : Measurable (fun p : Fin D → ℝ => p ⬝ᵥ p) := by
      unfold dotProduct
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).mul (measurable_pi_apply i)
    exact (hU.comp measurable_fst).add (measurable_const.mul (hsq.comp measurable_snd))
  have hα_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) :=
    measurable_const.min
      (Real.continuous_exp.measurable.comp ((hH_meas.comp hΦ_meas).sub hH_meas).neg)
  have hp_meas : Measurable (rotStdGaussPdf (D := D)) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)
  let pGauss : Measure (Fin D → ℝ) :=
    (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
  let C : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ D
  have hC_pos : 0 < C := by positivity
  ext S hS
  have hπ_m : Measurable (fun q : Fin D → ℝ => ENNReal.ofReal (Real.exp (-U q))) :=
    (Real.continuous_exp.measurable.comp hU.neg).ennreal_ofReal
  rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
  dsimp only [πMeas]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hπ_m.aemeasurable
      ((rotHmcKernel U hU L gradU hgrad ε n).measurable_coe hS).aemeasurable,
    withDensity_apply _ hS]
  have hsplit : ∀ q : Fin D → ℝ,
      ENNReal.ofReal (Real.exp (-U q)) * (rotHmcKernel U hU L gradU hgrad ε n q S) =
        (ENNReal.ofReal C * ∫⁻ p,
          ENNReal.ofReal (Real.exp (-rotHamiltonian U (q, p)) *
            min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) *
          S.indicator 1 (Φ (q, p)).1 ∂volume) +
        (ENNReal.ofReal C * ∫⁻ p,
          ENNReal.ofReal (Real.exp (-rotHamiltonian U (q, p)) *
            (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))))) *
          S.indicator 1 q ∂volume) := by
    intro q
    change ENNReal.ofReal (Real.exp (-U q)) *
      (((pGauss.withDensity (fun p =>
          ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) S +
        ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
          Measure.dirac q) S) = _
    have hqΦ : Measurable (fun p : Fin D → ℝ => (Φ (q, p)).1) :=
      measurable_fst.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
    have hp_ofReal : Measurable (fun p : Fin D → ℝ => ENNReal.ofReal (rotStdGaussPdf p)) :=
      hp_meas.ennreal_ofReal
    have hα_q : Measurable (fun p : Fin D → ℝ =>
        ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))))) :=
      (hα_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hrej_q : Measurable (fun p : Fin D → ℝ =>
        ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p))))) :=
      ((measurable_const.sub hα_meas).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    dsimp only [pGauss]
    rw [mul_add, Measure.map_apply hqΦ hS, withDensity_apply _ (hqΦ hS),
      ← lintegral_indicator (hqΦ hS),
      lintegral_withDensity_eq_lintegral_mul₀ hp_ofReal.aemeasurable
        (hα_q.indicator (hqΦ hS)).aemeasurable,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
      lintegral_withDensity_eq_lintegral_mul₀ hp_ofReal.aemeasurable hrej_q.aemeasurable]
    congr 1
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      have hgauss := rotStdGaussPdf_eq_const_mul_exp p
      have hexp_H : Real.exp (-rotHamiltonian U (q, p)) =
          Real.exp (-U q) * Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ p))) := by
        unfold rotHamiltonian
        rw [← Real.exp_add]
        congr 1; ring
      by_cases hmem : (Φ (q, p)).1 ∈ S
      · simp only [Pi.mul_apply, Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show p ∈ (fun p => (Φ (q, p)).1) ⁻¹' S from hmem),
          Pi.one_apply, mul_one]
        rw [hgauss, hexp_H, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (mul_nonneg hC_pos.le (Real.exp_pos _).le)),
          ← ENNReal.ofReal_mul hC_pos.le]
        congr 1; ring
      · simp only [Pi.mul_apply, Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (show p ∉ (fun p => (Φ (q, p)).1) ⁻¹' S from hmem),
          mul_zero]
    · rw [mul_comm _ (S.indicator 1 q), ← mul_assoc,
        ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by by_cases h : q ∈ S <;> simp [h])),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      have hgauss := rotStdGaussPdf_eq_const_mul_exp p
      have hexp_H : Real.exp (-rotHamiltonian U (q, p)) =
          Real.exp (-U q) * Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ p))) := by
        unfold rotHamiltonian
        rw [← Real.exp_add]
        congr 1; ring
      by_cases hmem : q ∈ S
      · simp only [Pi.mul_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        rw [hgauss, hexp_H, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (mul_nonneg hC_pos.le (Real.exp_pos _).le)),
          ← ENNReal.ofReal_mul hC_pos.le]
        congr 1; ring
      · simp only [Pi.mul_apply, Set.indicator_of_notMem hmem, mul_zero, zero_mul]
  change (∫⁻ q, ENNReal.ofReal (Real.exp (-U q)) *
      (rotHmcKernel U hU L gradU hgrad ε n q S) ∂volume) = _
  rw [lintegral_congr hsplit]
  have hf1_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) * S.indicator 1 (Φ s).1) :=
    (((Real.continuous_exp.measurable.comp hH_meas.neg).mul hα_meas).ennreal_ofReal).mul
      ((measurable_const.indicator hS).comp (measurable_fst.comp hΦ_meas))
  have hf2_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n s)))) * S.indicator 1 s.1) :=
    (((Real.continuous_exp.measurable.comp hH_meas.neg).mul (measurable_const.sub hα_meas)).ennreal_ofReal).mul
      ((measurable_const.indicator hS).comp measurable_fst)
  have hadd1_meas : Measurable (fun q : Fin D → ℝ =>
      ENNReal.ofReal C * ∫⁻ p,
        ENNReal.ofReal (Real.exp (-rotHamiltonian U (q, p)) *
          min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) *
        S.indicator 1 (Φ (q, p)).1 ∂volume) :=
    measurable_const.mul hf1_meas.lintegral_prod_right'
  rw [lintegral_add_left hadd1_meas,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_prod _ hf1_meas.aemeasurable,
    ← lintegral_prod _ hf2_meas.aemeasurable]
  have hbal := rotHmc_integral_detailed_balance U L gradU hgrad ε n
    (fun _ s' => S.indicator 1 s'.1)
  have hbal_simp :
      (∫⁻ s, ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) * S.indicator 1 (Φ s).1
        ∂((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) * S.indicator 1 s.1
        ∂((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))) := by
    simpa [momFlip] using hbal
  rw [hbal_simp, ← mul_add]
  have hf1'_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) * S.indicator 1 s.1) :=
    (((Real.continuous_exp.measurable.comp hH_meas.neg).mul hα_meas).ennreal_ofReal).mul
      ((measurable_const.indicator hS).comp measurable_fst)
  rw [← lintegral_add_left hf1'_meas]
  have hsum_s : ∀ s : (Fin D → ℝ) × (Fin D → ℝ),
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) * S.indicator 1 s.1 +
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n s)))) * S.indicator 1 s.1 =
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s)) * S.indicator 1 s.1 := by
    intro s
    have hnn1 : 0 ≤ Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s)) :=
      mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (Real.exp_pos _).le)
    have hnn2 : 0 ≤ Real.exp (-rotHamiltonian U s) *
        (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [min_le_left (1 : ℝ) (Real.exp (-rotDeltaH U L gradU ε n s))])
    rw [← add_mul, ← ENNReal.ofReal_add hnn1 hnn2]
    congr 2; ring
  simp_rw [hsum_s]
  have hprod_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s)) * S.indicator 1 s.1) :=
    (Real.continuous_exp.measurable.comp hH_meas.neg).ennreal_ofReal.mul
      ((measurable_const.indicator hS).comp measurable_fst)
  rw [lintegral_prod _ hprod_meas.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hS]
  refine lintegral_congr fun q => ?_
  by_cases hmem : q ∈ S
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hfactor : ∀ p : Fin D → ℝ,
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-rotHamiltonian U (q, p))) =
          ENNReal.ofReal (Real.exp (-U q)) * ENNReal.ofReal (rotStdGaussPdf p) := by
      intro p
      rw [rotStdGaussPdf_eq_const_mul_exp p, ← ENNReal.ofReal_mul hC_pos.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold rotHamiltonian
      rw [← mul_assoc, mul_comm (Real.exp (-U q)) C, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rotStdGaussPdf_lintegral_one D, mul_one]
  · simp only [Set.indicator_of_notMem hmem, mul_zero, lintegral_zero]

theorem rotHmcKernel_soundRewrite {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    SoundRewrite πMeas πMeas (rotHmcKernel U hU L gradU hgrad ε n) where
  markov := rotHmcKernel_isMarkov U hU L gradU hgrad ε n
  sound := rotHmcKernel_pi_invariant U hU L gradU hgrad ε n

/-! ### 3.2 `FreezeGuard` Two-Phase Stationarity Theorem -/

/-- Production kernel selected by a `FreezeGuard` warmup policy `Θ : Ω₁ → 𝒱`, held strictly
constant across all production transitions `t = 1, ..., T`. -/
def frozenProductionKernel {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X) (ω₁ : Ω₁) : Kernel X X :=
  K (Θ ω₁)

/-- **`FreezeGuard` Conditional `T`-Step `π`-Invariance:**
If every frozen parameter tuple `θ : 𝒱` yields a `π`-invariant kernel `K θ`, then for ANY
warmup policy `Θ : Ω₁ → 𝒱`, ANY warmup trajectory `ω₁ : Ω₁`, and ANY production length `T`,
running `T` frozen transitions preserves `π` identically. -/
theorem freezeGuard_conditional_iter_invariant {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (ω₁ : Ω₁) :
    ∀ T : ℕ, π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T) = π
  | 0 => (SoundRewrite.refl π).sound
  | T + 1 => by
    change π.bind (frozenProductionKernel Θ K ω₁ ∘ₖ
      iterKernel (frozenProductionKernel Θ K ω₁) T) = π
    have hcomp : π.bind (frozenProductionKernel Θ K ω₁ ∘ₖ
        iterKernel (frozenProductionKernel Θ K ω₁) T) =
        (π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)).bind
          (frozenProductionKernel Θ K ω₁) := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _)
          ((frozenProductionKernel Θ K ω₁).measurable_coe hs).aemeasurable]
      refine lintegral_congr fun x => Kernel.comp_apply' _ _ _ hs
    rw [hcomp, freezeGuard_conditional_iter_invariant π Θ K hinv ω₁ T,
      frozenProductionKernel, hinv (Θ ω₁)]

theorem freezeGuard_soundRewrite {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    [∀ θ : 𝒱, IsMarkovKernel (K θ)]
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (ω₁ : Ω₁) (T : ℕ) :
    SoundRewrite π π (iterKernel (frozenProductionKernel Θ K ω₁) T) := by
  have : IsMarkovKernel (frozenProductionKernel Θ K ω₁) := by
    unfold frozenProductionKernel; infer_instance
  induction T with
  | zero => exact SoundRewrite.refl π
  | succ k ih =>
    have hstep : SoundRewrite π π (frozenProductionKernel Θ K ω₁) :=
      ⟨this, hinv (Θ ω₁)⟩
    exact hstep.comp ih

/-- **`FreezeGuard` Unconditional Marginal `π`-Invariance (Averaged Over Warmup):** -/
theorem freezeGuard_unconditional_invariant {Ω₁ 𝒱 X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (T : ℕ) (A : Set X) :
    ∫⁻ ω₁, (π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)) A ∂μ₁ = π A := by
  simp_rw [freezeGuard_conditional_iter_invariant π Θ K hinv _ T]
  simp [IsProbabilityMeasure.measure_univ]

/-- **`FreezeGuard` Unbiased Monte Carlo Expectations (Marginal & Trajectory Average):**
For any `π`-integrable observable `f : X → ℝ`, any production count `T`, and any warmup
probability law `μ₁`:
1. The `T`-step marginal expectation equals `∫ f dπ` conditionally for every `ω₁`.
2. The `T`-step marginal expectation averaged over warmup `μ₁` equals `∫ f dπ`.
3. The `(T + 1)`-draw trajectory sample average `pathSampleMean f` is conditionally and
   unconditionally unbiased (`= ∫ f dπ`). -/
theorem freezeGuard_observable_unbiased {Ω₁ 𝒱 X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    [∀ θ : 𝒱, IsMarkovKernel (K θ)]
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π)
    (T : ℕ) (f : X → ℝ) (hf : Integrable f π) :
    (∀ ω₁, ∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)) = ∫ x, f x ∂π) ∧
    (∫ ω₁, (∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T))) ∂μ₁ = ∫ x, f x ∂π) ∧
    (∀ ω₁, ∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T) =
      ∫ x, f x ∂π) ∧
    (∫ ω₁, (∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T)) ∂μ₁ =
      ∫ x, f x ∂π) := by
  have h1 : ∀ ω₁, ∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)) =
      ∫ x, f x ∂π := fun ω₁ => by
    rw [freezeGuard_conditional_iter_invariant π Θ K hinv ω₁ T]
  have h2 : ∫ ω₁, (∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T))) ∂μ₁ =
      ∫ x, f x ∂π := by
    simp_rw [h1]
    simp [MeasureTheory.integral_const]
  have h3 : ∀ ω₁, ∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T) =
      ∫ x, f x ∂π := fun ω₁ => by
    have : IsMarkovKernel (frozenProductionKernel Θ K ω₁) := by
      unfold frozenProductionKernel; infer_instance
    exact markovChainLaw_pathSampleMean_unbiased π (frozenProductionKernel Θ K ω₁) (hinv (Θ ω₁)) T f hf
  have h4 : ∫ ω₁, (∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T)) ∂μ₁ =
      ∫ x, f x ∂π := by
    simp_rw [h3]
    simp [MeasureTheory.integral_const]
  exact ⟨h1, h2, h3, h4⟩

/-- **Concrete `FreezeGuard` + Householder-Rotated HMC Stationarity Theorem:**
Whenever a warmup trajectory `ω₁` selects a frozen Householder-HMC tuple `(V*, d*, ε*, n*)`
and holds it strictly constant throughout production, every `T`-step production rollout leaves
`πMeas = volume.withDensity (ofReal ∘ exp(-U))` strictly invariant. -/
theorem freezeGuard_householderHmc_invariant {Ω₁ : Type*} {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (Θ : Ω₁ → List (Fin D → ℝ) × (Fin D → ℝ) × ℝ × ℕ)
    (ω₁ : Ω₁) (T : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    let K : (List (Fin D → ℝ) × (Fin D → ℝ) × ℝ × ℕ) → Kernel (Fin D → ℝ) (Fin D → ℝ) :=
      fun p => rotHmcKernel U hU (householderPrecond p.1 p.2.1) gradU hgrad p.2.2.1 p.2.2.2
    πMeas.bind (iterKernel (frozenProductionKernel Θ K ω₁) T) = πMeas := by
  intro πMeas K
  exact freezeGuard_conditional_iter_invariant πMeas Θ K
    (fun p => rotHmcKernel_pi_invariant U hU (householderPrecond p.1 p.2.1) gradU hgrad p.2.2.1 p.2.2.2)
    ω₁ T

/-! ### 3.3 Negative Control (`H4`) — Post-Freeze Adaptation Leakage Breaks Stationarity -/

/-- **Negative Control (`H4`) — Post-Freeze Adaptation Leakage Breaks Stationarity:**
Even when EVERY frozen parameter `θ : Bool` defines a reversible, `π`-invariant Markov kernel
`K θ` for the non-uniform target `π = (2/3, 1/3)` on `Fin 2`, adapting `θ` as a function of
the current state `x` (`K_adapt x y = K (adapt x) x y`, violating `FreezeGuard`) strictly
destroys `π`-invariance (`(π K_adapt)(0) = 1 ≠ 2/3 = π(0)`). -/
theorem postFreezeAdaptationLeakage_breaks_stationarity :
    let π : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let K : Bool → Fin 2 → Fin 2 → ℝ := fun θ i j =>
      if θ then
        -- Frozen parameter `true`: full Metropolis swap for `π = (2/3, 1/3)`
        if i = 0 then (if j = 0 then 1 / 2 else 1 / 2)
        else (if j = 0 then 1 else 0)
      else
        -- Frozen parameter `false`: lazy identity kernel
        if i = j then 1 else 0
    let adapt : Fin 2 → Bool := fun i => decide (i = 1)
    let K_adapt : Fin 2 → Fin 2 → ℝ := fun i j => K (adapt i) i j
    (∀ θ i, ∑ j : Fin 2, K θ i j = 1) ∧
    (∀ θ j, ∑ i : Fin 2, π i * K θ i j = π j) ∧
    (∑ i : Fin 2, π i * K_adapt i 0 ≠ π 0) := by
  intro π K adapt K_adapt
  refine ⟨?_, ?_, ?_⟩
  · intro θ i
    cases θ <;> fin_cases i <;> norm_num [K, Fin.sum_univ_two]
  · intro θ j
    cases θ <;> fin_cases j <;> norm_num [π, K, Fin.sum_univ_two]
  · norm_num [π, K, adapt, K_adapt, Fin.sum_univ_two]

/-! ## Section 4: Concrete Non-Vacuity Witnesses (`H1`, `H5a`, `H4`) -/

/-- Concrete `D = 2, r = 2` non-vacuity witness for `H1` (Householder preconditioner
`|det L| = 6`, SPD covariance `L Lᵀ`, unit Barker local integral, and epistemic gate in `(0, 1)`). -/
theorem witness_h1_householder_barker_epistemic_mixture :
    let V : List (Fin 2 → ℝ) := [![1, 0], ![1, 1]]
    let d : Fin 2 → ℝ := ![2, 3]
    let s : Fin 2 → ℝ := ![1 / 2, -(1 / 4)]
    let θ₀ : Fin 2 → ℝ := ![0, 0]
    |(householderPrecond V d).det| = 6 ∧
    (householderPrecond V d * (householderPrecond V d)ᵀ).PosDef ∧
    (∫ θ' : Fin 2 → ℝ, barkerLocalPdf V d s θ₀ θ' = 1) ∧
    (0 < epistemicGateWeight (1 / 10) 2 1 (3 / 2) ∧
      epistemicGateWeight (1 / 10) 2 1 (3 / 2) < 1) := by
  intro V d s θ₀
  have hV : ∀ v ∈ V, v ≠ 0 := by
    intro v hv
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · intro h0; have := congrFun h0 0; norm_num at this
    · intro h0; have := congrFun h0 0; norm_num at this
  have hd : ∀ j : Fin 2, 0 < d j := by
    intro j; fin_cases j <;> norm_num [d]
  have hdet := (householderPrecond_abs_det_and_logAbsDet V d hV hd).1
  have hprod : (∏ j : Fin 2, d j) = 6 := by simp [d, Fin.prod_univ_two]; norm_num
  have hgb := epistemicGateWeight_bounds (epsMin := 1 / 10) (by norm_num) (by norm_num) 2 1 (3 / 2)
  exact ⟨hdet.trans hprod,
    (householderPrecond_cov_eq_and_posDef V d hV hd).2,
    barkerLocalPdf_integral_eq_one V d s θ₀ hV hd,
    hgb.2.2.1, hgb.2.2.2⟩

/-- Concrete `N = 2, K = 3` non-vacuity witness for `H5a` (Independent Multimodal Multiple-Try MH). -/
theorem witness_h5a_indep_mtm :
    let π : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ x, ∑ z : Fin 2, imtmFinKernel (K := 3) π q x z = 1) ∧
    (∀ x z, π x * imtmFinKernel (K := 3) π q x z = π z * imtmFinKernel (K := 3) π q z x) ∧
    (∀ z, ∑ x : Fin 2, π x * imtmFinKernel (K := 3) π q x z = π z) := by
  intro π q
  have hπ : ∀ u : Fin 2, 0 < π u := by intro u; fin_cases u <;> norm_num [π]
  have hq : ∀ u : Fin 2, 0 < q u := by intro u; fin_cases u <;> norm_num [q]
  exact imtmFinKernel_balance_and_stationary (K := 3) π q hπ hq

/-- Concrete `D = 2, r = 1, T = 3` non-vacuity witness for `H4` (`FreezeGuard` + Householder-rotated
HMC reversibility, volume preservation, `SoundRewrite`, and `T`-step stationarity). -/
theorem witness_h4_freezeGuard_rotated_hmc :
    let U : (Fin 2 → ℝ) → ℝ := fun q => (1 / 2 : ℝ) * (q ⬝ᵥ q)
    let gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q => q
    let V : List (Fin 2 → ℝ) := [![1, 1]]
    let d : Fin 2 → ℝ := ![2, 1 / 2]
    let L := householderPrecond V d
    let πMeas : Measure (Fin 2 → ℝ) :=
      (volume : Measure (Fin 2 → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    (∀ s, momFlip (rotLeapfrogRollout L gradU (1 / 4) 2
        (momFlip (rotLeapfrogRollout L gradU (1 / 4) 2 s))) = s) ∧
    MeasurePreserving (rotLeapfrogRollout L gradU (1 / 4) 2)
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ))) ∧
    (∃ (hU : Measurable U) (hgrad : Measurable gradU),
      SoundRewrite πMeas πMeas (iterKernel (rotHmcKernel U hU L gradU hgrad (1 / 4) 2) 3)) := by
  intro U gradU V d L πMeas
  have hU : Measurable U := by
    dsimp only [U, dotProduct]
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).mul (measurable_pi_apply i))
  have hgrad : Measurable gradU := measurable_id
  refine ⟨rotLeapfrogRollout_reversible L gradU (1 / 4) 2,
    rotLeapfrogRollout_measurePreserving L gradU hgrad (1 / 4) 2,
    hU, hgrad, ?_⟩
  exact @freezeGuard_soundRewrite Unit Unit (Fin 2 → ℝ) _ πMeas (fun _ => ())
    (fun _ => rotHmcKernel U hU L gradU hgrad (1 / 4) 2)
    (fun _ => rotHmcKernel_isMarkov U hU L gradU hgrad (1 / 4) 2)
    (fun _ => rotHmcKernel_pi_invariant U hU L gradU hgrad (1 / 4) 2) () 3

end NumenomicsPPL
