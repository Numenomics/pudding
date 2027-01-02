import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DependentBijector
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.V011PfnV2SchurMesa`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Real Matrix MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal

namespace NumenomicsPPL

/-! ## Shared Helpers -/

/-- Squared Euclidean norm `∑ i, (u i)^2` on `Fin d → ℝ`. -/
def pfnVecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (u i) ^ 2

/-! ## Part 1: Row-Permutation-Invariant Mesa-Newton Operator & SPD Cholesky Whitening -/

/-- Cauchy IRLS weight `1 / (1 + (|r| / s)^2)` used in `masked_robust_scale`. -/
def mesaCauchyWeight (r s : ℝ) : ℝ :=
  (1 + (|r| / s) ^ 2)⁻¹

/-- Single masked Cauchy robust scale update matching `masked_robust_scale` in `mesa_newton.rs`:
`max (1 / 1000) ((14826 / 10000) * (num / max den (1 / 1000000)))`. -/
def mesaRobustScaleStep {N : ℕ} (valid resid : Fin N → ℝ) (s : ℝ) : ℝ :=
  let num := ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s * |resid i|
  let den := ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s
  max (1 / 1000 : ℝ) ((14826 / 10000 : ℝ) * (num / max den (1 / 1000000 : ℝ)))

/-- `K`-step iterated masked Cauchy robust scale estimator `mesaRobustScale`. -/
def mesaRobustScale {N : ℕ} : ℕ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ
  | 0, _, _, s0 => s0
  | k + 1, valid, resid, s0 =>
      mesaRobustScaleStep valid resid (mesaRobustScale k valid resid s0)

/-- Row-wise rank-1 outer product `x xᵀ`. -/
def mesaRowPrecTerm {p : ℕ} (x : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => x a * x b

/-- Weighted Mesa precision matrix `H(w) = Λ + ε I + ∑_i (valid_i * τ * ω_i) x_i x_iᵀ`. -/
def mesaPrecision {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega : Fin N → ℝ) (X : Fin N → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Λ + ε • (1 : Matrix (Fin p) (Fin p) ℝ) +
    ∑ i : Fin N, (valid i * τ * omega i) • mesaRowPrecTerm (X i)

/-- Weighted Mesa score gradient `g(w) = ∑_i (valid_i * τ * s_i) x_i`. -/
def mesaScoreGrad {N p : ℕ}
    (τ : ℝ) (valid score : Fin N → ℝ) (X : Fin N → Fin p → ℝ) : Fin p → ℝ :=
  ∑ i : Fin N, (valid i * τ * score i) • X i

/-- Row-wise linear-predictor residual `r_i(w) = y_i - x_i ⬝ᵥ w`. -/
def mesaResidual {N p : ℕ} (X : Fin N → Fin p → ℝ) (y : Fin N → ℝ) (w : Fin p → ℝ) : Fin N → ℝ :=
  fun i => y i - X i ⬝ᵥ w

/-- Single damped Mesa-Newton update `w' = w + γ H(w)⁻¹ (g(w) - Λ (w - μ₀))` with row-wise
likelihood kernels `(rowOmega, rowScore)` depending only on row `i`'s `(x_i, y_i, valid_i, obs_i)`,
current weights `w`, and the permutation-invariant robust scale `robSd`. -/
def mesaStep {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (w : Fin p → ℝ) : Fin p → ℝ :=
  let robSd := mesaRobustScale scaleSteps valid (mesaResidual X y w) s0
  let H := mesaPrecision Λ ε τ valid
    (fun i => rowOmega (X i) (y i) (valid i) (obs i) w robSd) X
  let g := mesaScoreGrad τ valid
    (fun i => rowScore (X i) (y i) (valid i) (obs i) w robSd) X
  w + γ • (H⁻¹ *ᵥ (g - Λ *ᵥ (w - μ0)))

/-- `K`-step iterated Mesa-Newton fixed-point operator `mesaIterate K`. -/
def mesaIterate {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ) :
    ℕ → (Fin p → ℝ) → (Fin p → ℝ)
  | 0, w => w
  | k + 1, w =>
      mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs
        (mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs k w)

/-- Prior precision matrix `Λ = L₀ L₀ᵀ + ε I`. -/
def priorPrecision {p : ℕ} (L0 : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  L0 * L0ᵀ + ε • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Non-symmetric position-weighted row aggregator `∑_i (i + 1) x_i` (negative control). -/
def posWeightedScore {N p : ℕ} (X : Fin N → Fin p → ℝ) : Fin p → ℝ :=
  ∑ i : Fin N, (((i : ℕ) + 1 : ℝ)) • X i

theorem mesaCauchyWeight_pos (r s : ℝ) : 0 < mesaCauchyWeight r s := by
  sorry

theorem mesaCauchyWeight_le_one (r s : ℝ) : mesaCauchyWeight r s ≤ 1 := by
  sorry

theorem mesaRobustScaleStep_pos {N : ℕ} (valid resid : Fin N → ℝ) (s : ℝ) :
    0 < mesaRobustScaleStep valid resid s := by
  sorry

theorem mesaRobustScale_pos {N : ℕ} (K : ℕ) (valid resid : Fin N → ℝ) {s0 : ℝ}
    (hs0 : 0 < s0) :
    0 < mesaRobustScale K valid resid s0 := by
  sorry

theorem mesaRobustScaleStep_perm_invariant {N : ℕ}
    (valid resid : Fin N → ℝ) (s : ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaRobustScaleStep (valid ∘ σ) (resid ∘ σ) s = mesaRobustScaleStep valid resid s := by
  sorry

theorem mesaRobustScale_perm_invariant {N : ℕ}
    (K : ℕ) (valid resid : Fin N → ℝ) (s0 : ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaRobustScale K (valid ∘ σ) (resid ∘ σ) s0 = mesaRobustScale K valid resid s0 := by
  sorry

theorem mesaPrecision_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega : Fin N → ℝ) (X : Fin N → Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaPrecision Λ ε τ (valid ∘ σ) (omega ∘ σ) (X ∘ σ) =
      mesaPrecision Λ ε τ valid omega X := by
  sorry

theorem mesaScoreGrad_perm_invariant {N p : ℕ}
    (τ : ℝ) (valid score : Fin N → ℝ) (X : Fin N → Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaScoreGrad τ (valid ∘ σ) (score ∘ σ) (X ∘ σ) =
      mesaScoreGrad τ valid score X := by
  sorry

theorem mesaStep_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (w : Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore (X ∘ σ) (y ∘ σ) (valid ∘ σ) (obs ∘ σ) w =
      mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs w := by
  sorry

theorem mesaIterate_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (K : ℕ) (w : Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore (X ∘ σ) (y ∘ σ) (valid ∘ σ) (obs ∘ σ) K w =
      mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs K w := by
  sorry

theorem mesaPrecision_mask_invariance {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega omega' : Fin N → ℝ) (X X' : Fin N → Fin p → ℝ)
    (hmask : ∀ i, valid i ≠ 0 → omega i = omega' i ∧ X i = X' i) :
    mesaPrecision Λ ε τ valid omega X = mesaPrecision Λ ε τ valid omega' X' := by
  sorry

theorem mesaScoreGrad_mask_invariance {N p : ℕ}
    (τ : ℝ) (valid score score' : Fin N → ℝ) (X X' : Fin N → Fin p → ℝ)
    (hmask : ∀ i, valid i ≠ 0 → score i = score' i ∧ X i = X' i) :
    mesaScoreGrad τ valid score X = mesaScoreGrad τ valid score' X' := by
  sorry

theorem priorPrecision_posDef {p : ℕ} (L0 : Matrix (Fin p) (Fin p) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (priorPrecision L0 ε).PosDef := by
  sorry

theorem mesaPrecision_posDef {N p : ℕ}
    {Λ : Matrix (Fin p) (Fin p) ℝ} {ε τ : ℝ}
    {valid omega : Fin N → ℝ} {X : Fin N → Fin p → ℝ}
    (hΛ : Λ.PosDef) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hvalid : ∀ i, 0 ≤ valid i) (homega : ∀ i, 0 ≤ omega i) :
    (mesaPrecision Λ ε τ valid omega X).PosDef := by
  sorry

theorem cholesky_lower_det_pos {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i) :
    L.det = (∏ i : Fin p, L i i) ∧ 0 < L.det := by
  sorry

theorem cholesky_posDef_of_factor {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    P.PosDef := by
  sorry

theorem cholesky_whitening_exact {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    L⁻¹ * P * (L⁻¹)ᵀ = 1 ∧ P⁻¹ = (L⁻¹)ᵀ * L⁻¹ ∧ P⁻¹.PosDef := by
  sorry

theorem cholesky_det_and_logDet {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    P.det = (∏ i : Fin p, L i i) ^ 2 ∧
      Real.log P.det = 2 * ∑ i : Fin p, Real.log (L i i) := by
  sorry

/-- Negative control: an index-dependent row weight (`i + 1`) strictly breaks row-permutation
invariance on `N = 2, p = 1`. -/
theorem posWeightedScore_breaks_perm_invariance :
    ∃ (X : Fin 2 → Fin 1 → ℝ) (σ : Equiv.Perm (Fin 2)),
      posWeightedScore (X ∘ σ) ≠ posWeightedScore X := by
  sorry

/-! ## Part 2: `asinh`-Bounded Bijective Affine Coupling Layer (`bijective_flow.rs`) -/

/-- Smooth bounded squashing `B * tanh(u / B)` used for coupling scales (`s_max`) and shifts
(`t_max`) in `BoundedTailBijectiveFlow`. -/
def boundedTanh (bound u : ℝ) : ℝ :=
  bound * Real.tanh (u / bound)

/-- Masked `asinh` conditioner input: applies `Real.arsinh` to masked (`m j = true`) coordinates
and zeroes active (`m j = false`) coordinates. -/
def maskedAsinh {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j => if m j then Real.arsinh (x j) else 0

/-- Exact Fréchet derivative of `maskedAsinh m` at `x`. -/
def maskedAsinhCLM {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) :
    (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if m j then (Real.sqrt (1 + (x j) ^ 2))⁻¹ • ContinuousLinearMap.proj (R := ℝ) j else 0

/-- Bounded affine coupling log-scale `s_j(x) = s_max * tanh(rawS(asinh(x_m))_j / s_max) * (1 - m_j)`. -/
def couplingScale {D : ℕ} (sMax : ℝ) (m : Fin D → Bool)
    (rawS : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) : ℝ :=
  if m j then 0 else boundedTanh sMax (rawS (maskedAsinh m x) j)

/-- Bounded affine coupling shift `t_j(x) = t_max * tanh(rawT(asinh(x_m))_j / t_max) * (1 - m_j)`. -/
def couplingShift {D : ℕ} (tMax : ℝ) (m : Fin D → Bool)
    (rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) : ℝ :=
  if m j then 0 else boundedTanh tMax (rawT (maskedAsinh m x) j)

/-- Forward `asinh`-bounded affine coupling map: masked coordinates pass through identically,
active coordinates undergo `x_j * exp(s_j) + t_j`. -/
def boundedCouplingFwd {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j =>
    if m j then x j
    else x j * Real.exp (couplingScale sMax m rawS x j) + couplingShift tMax m rawT x j

/-- Exact analytical inverse of `boundedCouplingFwd`. -/
def boundedCouplingInv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (y : Fin D → ℝ) : Fin D → ℝ :=
  fun j =>
    if m j then y j
    else (y j - couplingShift tMax m rawT y j) * Real.exp (-(couplingScale sMax m rawS y j))

/-- Parameters of a single orthogonal-rotated `asinh`-bounded coupling layer. -/
structure CouplingLayerParams (D : ℕ) where
  sMax : ℝ
  tMax : ℝ
  m : Fin D → Bool
  Q : Matrix (Fin D) (Fin D) ℝ
  rawS : (Fin D → ℝ) → Fin D → ℝ
  rawT : (Fin D → ℝ) → Fin D → ℝ

/-- Forward map of a single orthogonal-rotated coupling layer `z ↦ coupling(Q z)`. -/
def couplingLayerFwd {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) : Fin D → ℝ :=
  boundedCouplingFwd L.sMax L.tMax L.m L.rawS L.rawT (L.Q *ᵥ z)

/-- Exact inverse of a single orthogonal-rotated coupling layer `y ↦ Qᵀ coupling⁻¹(y)`. -/
def couplingLayerInv {D : ℕ} (L : CouplingLayerParams D) (y : Fin D → ℝ) : Fin D → ℝ :=
  L.Qᵀ *ᵥ boundedCouplingInv L.sMax L.tMax L.m L.rawS L.rawT y

/-- Forward log-abs-det Jacobian `∑_j s_j(Q z)` of a single orthogonal-rotated coupling layer. -/
def couplingLayerLogDetFwd {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, couplingScale L.sMax L.m L.rawS (L.Q *ᵥ z) j

/-- Inverse log-abs-det Jacobian `-∑_j s_j(y)` of a single orthogonal-rotated coupling layer. -/
def couplingLayerLogDetInv {D : ℕ} (L : CouplingLayerParams D) (y : Fin D → ℝ) : ℝ :=
  -(∑ j : Fin D, couplingScale L.sMax L.m L.rawS y j)

/-- Multi-layer forward composition `flowFwd` over a finite `List` of coupling layers. -/
def flowFwd {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], z => z
  | L :: Ls, z => flowFwd Ls (couplingLayerFwd L z)

/-- Multi-layer inverse composition `flowInv` over a finite `List` of coupling layers. -/
def flowInv {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], y => y
  | L :: Ls, y => couplingLayerInv L (flowInv Ls y)

/-- Multi-layer additive forward log-abs-det Jacobian `flowLogDetFwd`. -/
def flowLogDetFwd {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → ℝ
  | [], _ => 0
  | L :: Ls, z => couplingLayerLogDetFwd L z + flowLogDetFwd Ls (couplingLayerFwd L z)

/-- Multi-layer additive inverse log-abs-det Jacobian `flowLogDetInv`. -/
def flowLogDetInv {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → ℝ
  | [], _ => 0
  | L :: Ls, y => flowLogDetInv Ls y + couplingLayerLogDetInv L (flowInv Ls y)

/-- Exact Fréchet derivative CLM of `boundedCouplingFwd` at `x` given conditioner derivatives
`dRawS`, `dRawT` at `maskedAsinh m x`. -/
def boundedCouplingFDeriv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
  let u := maskedAsinh m x
  let dU := maskedAsinhCLM m x
  ContinuousLinearMap.pi fun j =>
    if m j then
      ContinuousLinearMap.proj (R := ℝ) j
    else
      let sj := boundedTanh sMax (rawS u j)
      let dsj := ((Real.cosh (rawS u j / sMax))⁻¹ ^ 2) • (dRawS j).comp dU
      let dtj := ((Real.cosh (rawT u j / tMax))⁻¹ ^ 2) • (dRawT j).comp dU
      Real.exp sj • ContinuousLinearMap.proj (R := ℝ) j +
        (x j * Real.exp sj) • dsj + dtj

/-- Jacobian matrix `(J)_{i, j} = (DF (e_j))_i` of `boundedCouplingFwd`. -/
def boundedCouplingJac {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  jacobianMatrix (boundedCouplingFDeriv sMax tMax m rawS rawT dRawS dRawT x)

/-- Jacobian matrix of a full orthogonal-rotated coupling layer `J_coup(Q z) * Q`. -/
def couplingLayerJac {D : ℕ} (L : CouplingLayerParams D)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  boundedCouplingJac L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z) * L.Q

/-- Iterated `L`-layer linear norm-envelope additive constant `C_L`. -/
def flowNormEnvelopeConst (D : ℕ) (sMax tMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.exp sMax * flowNormEnvelopeConst D sMax tMax n + Real.sqrt (D : ℝ) * tMax

/-- Unbounded-scale `D = 2` coupling map `(x₀, x₁) ↦ (x₀, x₁ exp(x₀))` (negative control). -/
def unboundedCoupling2 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 1 * Real.exp (x 0)]

/-- Exact Jacobian matrix of `unboundedCoupling2`. -/
def unboundedCoupling2Jac (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; x 1 * Real.exp (x 0), Real.exp (x 0)]

theorem boundedTanh_abs_lt {bound : ℝ} (hb : 0 < bound) (u : ℝ) :
    |boundedTanh bound u| < bound := by
  sorry

theorem hasDerivAt_boundedTanh {bound : ℝ} (hb : bound ≠ 0) (u : ℝ) :
    HasDerivAt (boundedTanh bound) ((Real.cosh (u / bound))⁻¹ ^ 2) u := by
  sorry

theorem maskedAsinh_eq_arsinh_mul_mask {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) (j : Fin D) :
    maskedAsinh m x j = Real.arsinh (if m j then x j else 0) := by
  sorry

theorem maskedAsinh_hasFDerivAt {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) :
    HasFDerivAt (maskedAsinh m) (maskedAsinhCLM m x) x := by
  sorry

theorem boundedCouplingFwd_preserves_masked {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) :
    (∀ j, m j = true → boundedCouplingFwd sMax tMax m rawS rawT x j = x j) ∧
      maskedAsinh m (boundedCouplingFwd sMax tMax m rawS rawT x) = maskedAsinh m x := by
  sorry

theorem boundedCouplingInv_boundedCouplingFwd {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) :
    boundedCouplingInv sMax tMax m rawS rawT (boundedCouplingFwd sMax tMax m rawS rawT x) = x := by
  sorry

theorem boundedCouplingFwd_boundedCouplingInv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (y : Fin D → ℝ) :
    boundedCouplingFwd sMax tMax m rawS rawT (boundedCouplingInv sMax tMax m rawS rawT y) = y := by
  sorry

theorem couplingLayerInv_couplingLayerFwd {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    couplingLayerInv L (couplingLayerFwd L z) = z := by
  sorry

theorem couplingLayerFwd_couplingLayerInv {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1) (y : Fin D → ℝ) :
    couplingLayerFwd L (couplingLayerInv L y) = y := by
  sorry

theorem flowInv_flowFwd {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    flowInv layers (flowFwd layers z) = z := by
  sorry

theorem flowFwd_flowInv {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (y : Fin D → ℝ) :
    flowFwd layers (flowInv layers y) = y := by
  sorry

theorem boundedCouplingFwd_hasFDerivAt {D : ℕ} {sMax tMax : ℝ}
    (hsMax : sMax ≠ 0) (htMax : tMax ≠ 0)
    (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ)
    (hS : ∀ j, HasFDerivAt (fun u => rawS u j) (dRawS j) (maskedAsinh m x))
    (hT : ∀ j, HasFDerivAt (fun u => rawT u j) (dRawT j) (maskedAsinh m x)) :
    HasFDerivAt (boundedCouplingFwd sMax tMax m rawS rawT)
      (boundedCouplingFDeriv sMax tMax m rawS rawT dRawS dRawT x) x := by
  sorry

theorem boundedCouplingJac_det {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) :
    (boundedCouplingJac sMax tMax m rawS rawT dRawS dRawT x).det =
        Real.exp (∑ j : Fin D, couplingScale sMax m rawS x j) ∧
      0 < (boundedCouplingJac sMax tMax m rawS rawT dRawS dRawT x).det := by
  sorry

theorem couplingLayerFwd_hasFDerivAt {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ)
    (hS : ∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z)))
    (hT : ∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))) :
    HasFDerivAt (couplingLayerFwd L)
      (Matrix.toLin' (couplingLayerJac L dRawS dRawT z)).toContinuousLinearMap z := by
  sorry

theorem couplingLayerJac_abs_det_and_log {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ) :
    |(couplingLayerJac L dRawS dRawT z).det| = Real.exp (couplingLayerLogDetFwd L z) ∧
      Real.log |(couplingLayerJac L dRawS dRawT z).det| = couplingLayerLogDetFwd L z := by
  sorry

theorem couplingLayer_logDet_inv_cancel {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) :
    couplingLayerLogDetInv L (couplingLayerFwd L z) + couplingLayerLogDetFwd L z = 0 := by
  sorry

theorem flow_logDet_inv_cancel {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    flowLogDetInv layers (flowFwd layers z) + flowLogDetFwd layers z = 0 := by
  sorry

theorem couplingLayer_change_of_variables {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (g : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ y : Fin D → ℝ, g y ∂volume =
      ∫⁻ z : Fin D → ℝ,
        ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z)) *
          g (couplingLayerFwd L z) ∂volume := by
  sorry

theorem couplingLayer_pushforward_density_norm {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (p : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ y : Fin D → ℝ,
        p (couplingLayerInv L y) * ENNReal.ofReal (Real.exp (couplingLayerLogDetInv L y)) ∂volume =
      ∫⁻ z : Fin D → ℝ, p z ∂volume := by
  sorry

theorem couplingLayer_soundRewrite {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (target : (Fin D → ℝ) → ℝ≥0∞) :
    SoundRewrite
      ((volume : Measure (Fin D → ℝ)).withDensity target)
      ((volume : Measure (Fin D → ℝ)).withDensity
        (fun z => target (couplingLayerFwd L z) *
          ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z))))
      (ProbabilityTheory.Kernel.deterministic (couplingLayerFwd L)
        (continuous_iff_continuousAt.mpr fun z => by
          obtain ⟨dS, dT, hS, hT⟩ := hDiff z
          exact (couplingLayerFwd_hasFDerivAt L hsMax htMax dS dT z hS hT).continuousAt).measurable) := by
  sorry

theorem couplingScale_and_shift_abs_lt {D : ℕ} {sMax tMax : ℝ}
    (hsMax : 0 < sMax) (htMax : 0 < tMax)
    (m : Fin D → Bool) (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    |couplingScale sMax m rawS x j| < sMax ∧ |couplingShift tMax m rawT x j| < tMax := by
  sorry

theorem couplingLayer_logDet_uniform_bound {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : 0 < L.sMax) (z : Fin D → ℝ) :
    |couplingLayerLogDetFwd L z| ≤ (D : ℝ) * L.sMax := by
  sorry

theorem boundedCoupling_coord_linear_bounds {D : ℕ} {sMax tMax : ℝ}
    (hsMax : 0 < sMax) (htMax : 0 < tMax)
    (m : Fin D → Bool) (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    Real.exp (-sMax) * |x j| - tMax ≤ |boundedCouplingFwd sMax tMax m rawS rawT x j| ∧
      |boundedCouplingFwd sMax tMax m rawS rawT x j| ≤ Real.exp sMax * |x j| + tMax := by
  sorry

theorem couplingLayer_norm_envelope {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : 0 < L.sMax) (htMax : 0 < L.tMax) (hQ : L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    Real.sqrt (pfnVecNormSq (couplingLayerFwd L z)) ≤
      Real.exp L.sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * L.tMax := by
  sorry

theorem flow_norm_envelope {D : ℕ} (layers : List (CouplingLayerParams D))
    {sMax tMax : ℝ} (_hsMax : 0 < sMax) (_htMax : 0 < tMax)
    (hL : ∀ L ∈ layers, 0 < L.sMax ∧ L.sMax ≤ sMax ∧ 0 < L.tMax ∧ L.tMax ≤ tMax ∧ L.Qᵀ * L.Q = 1)
    (z : Fin D → ℝ) :
    Real.sqrt (pfnVecNormSq (flowFwd layers z)) ≤
      Real.exp ((layers.length : ℝ) * sMax) * Real.sqrt (pfnVecNormSq z) +
        flowNormEnvelopeConst D sMax tMax layers.length := by
  sorry

/-- Negative control: an unbounded linear-scale coupling (`s(x₀) = x₀`) has unbounded
`log |det J|` and exhibits super-linear exponential coordinate blowup exceeding every linear
envelope `C * (1 + |x₀|)`. -/
theorem unboundedCoupling2_blowup :
    (∀ x : Fin 2 → ℝ,
      HasFDerivAt unboundedCoupling2
        (Matrix.toLin' (unboundedCoupling2Jac x)).toContinuousLinearMap x ∧
      (unboundedCoupling2Jac x).det = Real.exp (x 0) ∧
      Real.log |(unboundedCoupling2Jac x).det| = x 0) ∧
    (∀ M : ℝ, ∃ x : Fin 2 → ℝ, M < Real.log |(unboundedCoupling2Jac x).det|) ∧
    (∀ C : ℝ, ∃ x0 : ℝ, 0 ≤ x0 ∧ C * (1 + |x0|) < |unboundedCoupling2 ![x0, 1] 1|) := by
  sorry

/-! ## Part 3: Exact Schur-Complement Student-t Predictive Law & Dyadic Split-Conformal Coverage -/

/-- Block Schur complement `S = D - C A⁻¹ B`. -/
def schurComp {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  D - C * A⁻¹ * B

/-- Symmetric `2 × 2` block matrix `[A, B; Bᵀ, D]`. -/
def symBlockMat {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A B Bᵀ D

/-- Unit block-lower-triangular LDU factor `[I, 0; Bᵀ A⁻¹, I]`. -/
def schurLowerFactor {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (Bᵀ * A⁻¹) 1

/-- Component covariance `Σ_q = Σ_e + λ_q • diag(σ²)` of `SchurStudentTLaw`. -/
def schurCompCov {m : ℕ} (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  SigmaE + lam • Matrix.diagonal (fun j => σ j ^ 2)

/-- Exact finite scale-mixture joint predictive density on `Fin m → ℝ` matching
`SchurStudentTLaw::joint_log_prob`. -/
def schurMixturePdf {m Q : ℕ}
    (w : Fin Q → ℝ) (μ : Fin m → ℝ)
    (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : Fin Q → ℝ)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ q : Fin Q, ENNReal.ofReal (w q) * DenseGp.pdf (schurCompCov SigmaE σ (lam q)) (y - μ)

/-- Coordinate `j` variance `(Σ_e)_{jj} + λ σ_j²` in component `λ`. -/
def schurMarginalVar {m : ℕ} (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ)
    (lam : ℝ) (j : Fin m) : ℝ :=
  SigmaE j j + lam * σ j ^ 2

/-- Exact 1D coordinate marginal scale-mixture density matching `SchurStudentTLaw::marginal_log_prob_all`. -/
def schurMarginalMixPdfReal {m Q : ℕ}
    (w : Fin Q → ℝ) (μ : Fin m → ℝ)
    (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : Fin Q → ℝ)
    (j : Fin m) (x : ℝ) : ℝ :=
  ∑ q : Fin Q,
    w q * ProbabilityTheory.gaussianPDFReal (μ j)
      (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x

/-- Exact dyadic split-conformal order-statistic rank `⌈(m + 1)(1 - a / M)⌉` matching
`pfn_kernels::conformal_rank` (`M = 2^24`). -/
def conformalRank (m a M : ℕ) : ℕ :=
  ((m + 1) * (M - a) + M - 1) / M

theorem schur_ldu_congruence {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hAsymm : Aᵀ = A) (hAunit : IsUnit A.det) :
    symBlockMat A B D =
      schurLowerFactor A B *
        Matrix.fromBlocks A 0 0 (schurComp A B Bᵀ D) *
        (schurLowerFactor A B)ᵀ := by
  sorry

theorem symBlockMat_posDef_of_schur {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hS : (schurComp A B Bᵀ D).PosDef) :
    (symBlockMat A B D).PosDef := by
  sorry

theorem symBlockMat_det_eq_schur {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hAunit : IsUnit A.det) :
    (symBlockMat A B D).det = A.det * (schurComp A B Bᵀ D).det := by
  sorry

theorem woodbury_rankK_inv {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin k) (Fin m) ℝ}
    (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U).det) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  sorry

theorem woodbury_rankK_det {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin k) (Fin m) ℝ}
    (hA : IsUnit A.det) (hC : IsUnit C.det) :
    (A + U * C * V).det = A.det * C.det * (C⁻¹ + V * A⁻¹ * U).det := by
  sorry

theorem sherman_morrison_rank1_denom_pos {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    0 < 1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u) := by
  sorry

theorem sherman_morrison_rank1_inv {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    (A + c • Matrix.of fun i j => u i * u j)⁻¹ =
      A⁻¹ - (c / (1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u))) •
        Matrix.of fun i j => (A⁻¹ *ᵥ u) i * (A⁻¹ *ᵥ u) j := by
  sorry

theorem sherman_morrison_rank1_det {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (c : ℝ) (u : Fin m → ℝ) :
    (A + c • Matrix.of fun i j => u i * u j).det =
      A.det * (1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u)) := by
  sorry

theorem schurCompCov_posDef {m : ℕ}
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : ℝ}
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : 0 < lam) :
    (schurCompCov SigmaE σ lam).PosDef := by
  sorry

theorem schurMixturePdf_lintegral_eq_one {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw : ∀ q, 0 < w q) (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) :
    ∫⁻ y : Fin m → ℝ, schurMixturePdf w μ SigmaE σ lam y ∂volume = 1 := by
  sorry

theorem schurMarginalVar_eq_diag_and_pos {m : ℕ}
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : ℝ}
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : 0 < lam) (j : Fin m) :
    schurMarginalVar SigmaE σ lam j = schurCompCov SigmaE σ lam j j ∧
      0 < schurMarginalVar SigmaE σ lam j := by
  sorry

theorem schurMarginalMixPdf_integral_eq_one {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    ∫ x : ℝ, schurMarginalMixPdfReal w μ SigmaE σ lam j x = 1 := by
  sorry

theorem schurMarginalMixPdf_mean_eq {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    ∫ x : ℝ, x * schurMarginalMixPdfReal w μ SigmaE σ lam j x = μ j := by
  sorry

theorem schurMarginalMixPdf_var_eq {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw : ∀ q, 0 < w q) (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    (∫ x : ℝ, (x - μ j) ^ 2 * schurMarginalMixPdfReal w μ SigmaE σ lam j x) =
        SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 ∧
      0 < SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 := by
  sorry

theorem conformalRank_pos (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    1 ≤ conformalRank m a M := by
  sorry

theorem conformalRank_ceil_ge (m : ℕ) {a M : ℕ} (_ha : 0 < a) (hM : a < M) :
    ((m : ℝ) + 1) * (1 - (a : ℝ) / (M : ℝ)) ≤ (conformalRank m a M : ℝ) := by
  sorry

theorem conformalRank_ceil_lt (m : ℕ) {a M : ℕ} (_ha : 0 < a) (hM : a < M) :
    (conformalRank m a M : ℝ) < ((m : ℝ) + 1) * (1 - (a : ℝ) / (M : ℝ)) + 1 := by
  sorry

theorem conformalRank_coverage_bound (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    1 - (a : ℝ) / (M : ℝ) ≤ (conformalRank m a M : ℝ) / ((m : ℝ) + 1) := by
  sorry

theorem conformalRank_le_iff_sufficient (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    conformalRank m a M ≤ m ↔ M ≤ (m + 1) * a := by
  sorry

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

/-- Witness 1: concrete `N = 2, p = 2` Mesa-Newton precision matrix, exact permutation invariance
under `swap 0 1`, strict SPD, and Cholesky whitening with exact `log det`. -/
theorem witness_mesa_perm_invariant_and_spd :
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
    let X : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![-1, 1]]
    let valid : Fin 2 → ℝ := ![1, 1]
    let omega : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    P.PosDef ∧
      L⁻¹ * P * (L⁻¹)ᵀ = 1 ∧
      Real.log P.det = 2 * (Real.log 2 + Real.log 3) ∧
      (mesaPrecision P (1 / 10) 1 valid omega X).PosDef ∧
      mesaPrecision P (1 / 10) 1 (valid ∘ σ) (omega ∘ σ) (X ∘ σ) =
        mesaPrecision P (1 / 10) 1 valid omega X := by
  sorry

/-- Witness 2: concrete `D = 2` `asinh`-bounded affine coupling layer (`s_max = 12/10, t_max = 6`)
with exact analytical inverse, exact `log |det J|`, uniform bound `|log |det J|| ≤ 24/10`, and
coordinate linear growth envelope. -/
theorem witness_bounded_coupling_invertible_and_bounded :
    let L : CouplingLayerParams 2 := {
      sMax := 12 / 10
      tMax := 6
      m := ![true, false]
      Q := 1
      rawS := fun u => ![0, u 0]
      rawT := fun u => ![0, 2 * u 0]
    }
    let z : Fin 2 → ℝ := ![1, -2]
    couplingLayerInv L (couplingLayerFwd L z) = z ∧
      couplingLayerLogDetInv L (couplingLayerFwd L z) + couplingLayerLogDetFwd L z = 0 ∧
      |couplingLayerLogDetFwd L z| ≤ 24 / 10 ∧
      Real.exp (-(12 / 10 : ℝ)) * |z 1| - 6 ≤ |couplingLayerFwd L z 1| ∧
      |couplingLayerFwd L z 1| ≤ Real.exp (12 / 10 : ℝ) * |z 1| + 6 := by
  sorry

/-- Witness 3: concrete `m = 2, Q = 2` Schur scale-mixture joint normalization & positive marginal
variance, plus `M = 2^24, a = 1677722` (`≈ 0.1 * 2^24`) exact dyadic conformal rank witness
separating sufficient (`m = 9`) and insufficient (`m = 8`) calibration set sizes. -/
theorem witness_schur_mixture_and_conformal_rank :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → ℝ := ![0, 1]
    let SigmaE : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 2 → ℝ := ![1, 3]
    (∫⁻ y : Fin 2 → ℝ, schurMixturePdf w μ SigmaE σ lam y ∂volume = 1) ∧
      (∫ x : ℝ, (x - μ 1) ^ 2 * schurMarginalMixPdfReal w μ SigmaE σ lam 1 x = 9) ∧
      conformalRank 9 1677722 (2 ^ 24) = 9 ∧
      conformalRank 9 1677722 (2 ^ 24) ≤ 9 ∧
      1 - (1677722 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) ≤ (conformalRank 9 1677722 (2 ^ 24) : ℝ) / 10 ∧
      ¬ (conformalRank 8 1677722 (2 ^ 24) ≤ 8) := by
  sorry

end NumenomicsPPL
