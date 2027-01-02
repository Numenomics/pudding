import NumenomicsPPL.DenseGp
import NumenomicsPPL.HmmMarginal
import NumenomicsPPL.KroneckerGpV010
import NumenomicsPPL.LogQuad
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.V010OmelyanSymplectic
import NumenomicsPPL.V010StructuralPasses

/-!
# `NumenomicsPPL.VacuityWitnesses` — Concrete Non-Vacuity Witnesses

Directly addresses `TRUSTED.md` §6's specification-vacuity concern by exhibiting **concrete,
non-degenerate models** (positive dimensions, non-zero probability or Lebesgue base measures,
non-identity matrices, and strictly positive densities/parameters) that simultaneously satisfy
every hypothesis of the flagship `SoundRewrite`, `FiberwiseSoundRewrite`, Kronecker GP, and
symplectic integrator theorems in `NumenomicsPPL`:

1. `logQuad_blockDiag_sound` (`LogQuad`)
2. `denseGp_sound` (`DenseGp`)
3. `hmm_marginal_sound` (`HmmMarginal`)
4. `thinQR_soundRewrite` (`V010StructuralPasses`)
5. `partialCenter_hierarchical_sound` (`V010StructuralPasses`)
6. `betaBinom_plate_fiberwise_sound` (`V010StructuralPasses`)
7. `gammaPoisson_prod_fiberwise_sound` (`V010StructuralPasses`)
8. `helmert_interceptMean_collapse_fiberwise` (`V010StructuralPasses`)
9. `kron_add_noise_posDef` and `kron_add_noise_quadForm` (`KroneckerGpV010`)
10. `omelyanMn2Rollout_symGuard_integral_balance` (`V010OmelyanSymplectic`)
11. `asisInterweaveKernel_soundRewrite` (`V010EllipticalAsis`)
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Kronecker

namespace NumenomicsPPL
namespace VacuityWitnesses

/-! ## 1. `logQuad_blockDiag_sound` (2-group conjugate Gaussian block elimination) -/

/-- Concrete 2-group `LogQuad` precision schedule `P g θ = 1 + g + θ² > 0`. -/
def witnessLogQuadP : Fin 2 → ℝ → ℝ := fun g θ => 1 + (g : ℝ) + θ ^ 2

/-- Concrete 2-group `LogQuad` linear coefficient `b g θ = g * θ + 1`. -/
def witnessLogQuadB : Fin 2 → ℝ → ℝ := fun g θ => (g : ℝ) * θ + 1

/-- Concrete 2-group `LogQuad` constant term `c g θ = -θ² / 2`. -/
def witnessLogQuadC : Fin 2 → ℝ → ℝ := fun _ θ => -(θ ^ 2) / 2

private lemma witnessLogQuadP_meas (g : Fin 2) : Measurable (witnessLogQuadP g) := by
  unfold witnessLogQuadP; fun_prop

private lemma witnessLogQuadB_meas (g : Fin 2) : Measurable (witnessLogQuadB g) := by
  unfold witnessLogQuadB; fun_prop

private lemma witnessLogQuadC_meas (g : Fin 2) : Measurable (witnessLogQuadC g) := by
  unfold witnessLogQuadC; fun_prop

private lemma witnessLogQuadP_pos (g : Fin 2) (θ : ℝ) : 0 < witnessLogQuadP g θ := by
  unfold witnessLogQuadP
  have hg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g.val
  have hsq : (0 : ℝ) ≤ θ ^ 2 := sq_nonneg θ
  linarith

/-- Non-vacuity witness for `logQuad_blockDiag_sound` on a concrete 2-group model with
standard-normal prior `gaussianReal 0 1` on `Θ = ℝ`. -/
theorem witness_logQuad_blockDiag_sound :
    FiberwiseSoundRewrite
      (((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          (∑ g : Fin 2,
            (LogQuad.mk (witnessLogQuadP g p.1) (witnessLogQuadB g p.1)
              (witnessLogQuadC g p.1)).eval (p.2 g)))))
      ((gaussianReal 0 1).withDensity
        (fun θ => ENNReal.ofReal (Real.exp
          (∑ g : Fin 2,
            (LogQuad.mk (witnessLogQuadP g θ) (witnessLogQuadB g θ)
              (witnessLogQuadC g θ)).marginalLogZ))))
      (Kernel.id ×ₖ gaussBlockKernel 2
        (fun g θ => witnessLogQuadB g θ / witnessLogQuadP g θ)
        (fun g θ => invPrec (witnessLogQuadP g θ))
        (fun g => (witnessLogQuadB_meas g).div (witnessLogQuadP_meas g))
        (fun g => measurable_invPrec (witnessLogQuadP_meas g))) :=
  logQuad_blockDiag_sound (gaussianReal 0 1) 2
    witnessLogQuadP witnessLogQuadB witnessLogQuadC
    witnessLogQuadP_meas witnessLogQuadB_meas witnessLogQuadC_meas witnessLogQuadP_pos

/-! ## 2. `denseGp_sound` (2-point, 2D-input Dense RBF GP) -/

/-- Concrete 2-point, 2D-input `DenseGp.Model` with distinct design points `(0, 0)` and `(1, 2)`,
positive jitter `1 / 100`, and strictly positive length-scale/noise hyperparameters. -/
def witnessDenseGpModel : DenseGp.Model ℝ 2 2 where
  X := ![ ![0, 0], ![1, 2] ]
  y := ![1, -1]
  jitter := 1 / 100
  α := fun θ => Real.exp θ
  ℓ := fun θ => 1 + θ ^ 2
  σ := fun θ => 1 / 2 + θ ^ 2
  m := fun θ => ![θ, -θ]
  hj := by norm_num
  ha := Real.measurable_exp
  hl := by fun_prop
  hs := by fun_prop
  hm := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  length_pos := fun θ => by positivity
  noise_pos := fun θ => by positivity

/-- Non-vacuity witness for `denseGp_sound` on `witnessDenseGpModel` with prior
`gaussianReal 0 1`, together with strict positivity of its marginal evidence density. -/
theorem witness_denseGp_sound :
    FiberwiseSoundRewrite
      (((gaussianReal 0 1).prod (volume : Measure (DenseGp.Vec 2))).withDensity
        witnessDenseGpModel.joint)
      ((gaussianReal 0 1).withDensity witnessDenseGpModel.evidence)
      (Kernel.id ×ₖ witnessDenseGpModel.reconstruct) :=
  denseGp_sound (gaussianReal 0 1) witnessDenseGpModel

/-- The reduced marginal evidence density of `witnessDenseGpModel` is strictly positive everywhere. -/
theorem witness_denseGp_evidence_pos (θ : ℝ) : 0 < witnessDenseGpModel.evidence θ := by
  unfold DenseGp.Model.evidence DenseGp.pdf
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-! ## 3. `hmm_marginal_sound` (3-step, 2-state discrete HMM) -/

/-- Concrete 2-state initial weights `(3/5, 2/5)`. -/
def witnessHmmInit : ℝ → Fin 2 → ℝ≥0∞ :=
  fun _ s => if s = 0 then ENNReal.ofReal (3 / 5) else ENNReal.ofReal (2 / 5)

/-- Concrete 2-state sticky transition matrix (`4/5` stay, `1/5` switch). -/
def witnessHmmTrans : ℝ → Fin 2 → Fin 2 → ℝ≥0∞ :=
  fun _ i j => if i = j then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5)

/-- Concrete 3-step, 2-state Gaussian-kernel emission weights depending on `θ`. -/
def witnessHmmEmit : ℝ → Fin 3 → Fin 2 → ℝ≥0∞ :=
  fun θ t s => ENNReal.ofReal (Real.exp (-((θ - ((t : ℝ) + (s : ℝ))) ^ 2) / 2))

private lemma witnessHmmInit_meas (s : Fin 2) : Measurable (fun θ => witnessHmmInit θ s) := by
  unfold witnessHmmInit; split_ifs <;> exact measurable_const

private lemma witnessHmmTrans_meas (i j : Fin 2) :
    Measurable (fun θ => witnessHmmTrans θ i j) := by
  unfold witnessHmmTrans; split_ifs <;> exact measurable_const

private lemma witnessHmmEmit_meas (t : Fin 3) (s : Fin 2) :
    Measurable (fun θ => witnessHmmEmit θ t s) := by
  unfold witnessHmmEmit; fun_prop

private lemma hmmForwardVec_ne_top_of_ne_top {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞)
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞),
      (∀ t s, e t s ≠ ⊤) → ∀ s, hmmForwardVec π A n e s ≠ ⊤
  | 0, e, he, s => ENNReal.mul_ne_top (hπ s) (he 0 s)
  | n + 1, e, he, s_next => by
    unfold hmmForwardVec
    refine ENNReal.mul_ne_top ?_ (he (Fin.last (n + 1)) s_next)
    refine ENNReal.sum_ne_top.mpr fun s_prev _ => ?_
    exact ENNReal.mul_ne_top
      (hmmForwardVec_ne_top_of_ne_top π A hπ hA n (fun t => e t.castSucc)
        (fun t s => he t.castSucc s) s_prev)
      (hA s_prev s_next)

/-- Non-vacuity witness for `hmm_marginal_sound` on a concrete 3-step, 2-state HMM with
standard-normal prior `gaussianReal 0 1`. -/
theorem witness_hmm_marginal_sound :
    FiberwiseSoundRewrite
      (((gaussianReal 0 1).prod (Measure.count : Measure (Fin 3 → Fin 2))).withDensity
        (fun p => hmmJointWeight (witnessHmmInit p.1) (witnessHmmTrans p.1)
          (witnessHmmEmit p.1) p.2))
      ((gaussianReal 0 1).withDensity
        (fun θ => ∑ s : Fin 2, hmmForwardVec (witnessHmmInit θ) (witnessHmmTrans θ) 2
          (witnessHmmEmit θ) s))
      (hmmPosteriorKernel 2 2 witnessHmmInit witnessHmmTrans witnessHmmEmit
        witnessHmmInit_meas witnessHmmTrans_meas witnessHmmEmit_meas) := by
  refine hmm_marginal_sound (gaussianReal 0 1) 2 2
    witnessHmmInit witnessHmmTrans witnessHmmEmit
    witnessHmmInit_meas witnessHmmTrans_meas witnessHmmEmit_meas fun θ => ?_
  refine ENNReal.sum_ne_top.mpr fun s _ => ?_
  refine hmmForwardVec_ne_top_of_ne_top (witnessHmmInit θ) (witnessHmmTrans θ)
    (fun s' => by unfold witnessHmmInit; split_ifs <;> exact ENNReal.ofReal_ne_top)
    (fun i j => by unfold witnessHmmTrans; split_ifs <;> exact ENNReal.ofReal_ne_top)
    2 (witnessHmmEmit θ)
    (fun t s' => by unfold witnessHmmEmit; exact ENNReal.ofReal_ne_top) s

/-! ## 4. `thinQR_soundRewrite` (3×2 orthonormal `Q` and invertible upper-triangular `R`) -/

/-- Concrete `3 × 2` matrix with orthonormal columns (`Qᵀ * Q = 1`). -/
def witnessThinQ : Matrix (Fin 3) (Fin 2) ℝ :=
  !![3 / 5, 0; 4 / 5, 0; 0, 1]

/-- Concrete invertible upper-triangular `2 × 2` factor `R` (`det R = 6 ≠ 0`). -/
def witnessThinR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; 0, 3]

/-- Concrete `3 × 2` design matrix `X = Q * R`. -/
def witnessThinX : Matrix (Fin 3) (Fin 2) ℝ := witnessThinQ * witnessThinR

/-- Prior density on `β : Fin 2 → ℝ`. -/
def witnessThinPrior : (Fin 2 → ℝ) → ℝ≥0∞ :=
  fun β => ENNReal.ofReal (Real.exp (-(β 0 ^ 2 + β 1 ^ 2) / 2))

/-- Likelihood on linear predictor `η : Fin 3 → ℝ`. -/
def witnessThinLik : (Fin 3 → ℝ) → ℝ≥0∞ :=
  fun η => ENNReal.ofReal (Real.exp (-((η 0 - 1) ^ 2 + (η 1 + 1) ^ 2 + η 2 ^ 2) / 2))

/-- The concrete factor `witnessThinQ` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem witness_thinQ_orthonormal : witnessThinQᵀ * witnessThinQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessThinQ, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- The concrete upper-triangular factor `witnessThinR` has determinant `6 ≠ 0`. -/
theorem witness_thinR_det_ne_zero : witnessThinR.det ≠ 0 := by
  have hdet : witnessThinR.det = 6 := by
    simp [witnessThinR, Matrix.det_fin_two]
    norm_num
  rw [hdet]
  norm_num

/-- Non-vacuity witness for `thinQR_soundRewrite` on the concrete `3 × 2` QR factorization
`witnessThinX = witnessThinQ * witnessThinR`. -/
theorem witness_thinQR_soundRewrite :
    SoundRewrite
      ((volume : Measure (Fin 2 → ℝ)).withDensity
        (fun β => witnessThinPrior β * witnessThinLik (witnessThinX *ᵥ β)))
      ((volume : Measure (Fin 2 → ℝ)).withDensity
        (fun θ => witnessThinPrior (witnessThinR⁻¹ *ᵥ θ) *
          witnessThinLik (witnessThinQ *ᵥ θ) * ENNReal.ofReal |witnessThinR.det|⁻¹))
      (Kernel.deterministic (fun θ => witnessThinR⁻¹ *ᵥ θ)
        (LinearMap.continuous_of_finiteDimensional
          (Matrix.mulVecLin witnessThinR⁻¹)).measurable) := by
  refine thinQR_soundRewrite witnessThinX witnessThinQ witnessThinR rfl witness_thinR_det_ne_zero
    witnessThinPrior ?_ witnessThinLik ?_
  · unfold witnessThinPrior; fun_prop
  · unfold witnessThinLik; fun_prop

/-! ## 5. `partialCenter_hierarchical_sound` (2-group hierarchical partial centering) -/

/-- Mixed partial-centering weights `α = (1/4, 3/4)` across 2 groups. -/
def witnessPartialAlpha : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Concrete measurable observation likelihood on `(θ, x) : ℝ × (Fin 2 → ℝ)`. -/
def witnessPartialLik : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ :=
  fun p => ENNReal.ofReal (Real.exp (-((p.2 0 - 1) ^ 2 + (p.2 1 + 2) ^ 2) / 2))

/-- Non-vacuity witness for `partialCenter_hierarchical_sound` on a 2-group hierarchical
model with hyperprior `gaussianReal 0 1`, `μ θ = θ`, `σ θ = 1 + θ² > 0`, and mixed weights
`α = (1/4, 3/4)`. -/
theorem witness_partialCenter_hierarchical_sound :
    let hμ : Measurable (fun θ : ℝ => θ) := measurable_id
    let hσ : Measurable (fun θ : ℝ => 1 + θ ^ 2) := by fun_prop
    let kCentered := gaussBlockKernel 2
      (fun _ θ => θ)
      (fun _ θ => Real.toNNReal ((1 + θ ^ 2) ^ 2))
      (fun _ => hμ)
      (fun _ => measurable_real_toNNReal.comp (hσ.pow_const 2))
    let kPartial := gaussBlockKernel 2
      (fun _ _ => 0)
      (fun g θ => Real.toNNReal ((1 + θ ^ 2) ^ (2 * (1 - witnessPartialAlpha g))))
      (fun _ => measurable_const)
      (fun g => measurable_real_toNNReal.comp
        (hσ.pow_const (2 * (1 - witnessPartialAlpha g))))
    let f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) :=
      fun p => (p.1, fun g => partialCenterFwd p.1 (1 + p.1 ^ 2) (witnessPartialAlpha g) (p.2 g))
    SoundRewrite
      (((gaussianReal 0 1) ⊗ₘ kCentered).withDensity witnessPartialLik)
      (((gaussianReal 0 1) ⊗ₘ kPartial).withDensity (witnessPartialLik ∘ f))
      (Kernel.deterministic f
        (measurable_partialCenterMap 2
          (fun θ => θ) (fun θ => 1 + θ ^ 2) witnessPartialAlpha hμ hσ)) :=
  partialCenter_hierarchical_sound (gaussianReal 0 1) 2
    (fun θ => θ) (fun θ => 1 + θ ^ 2) witnessPartialAlpha
    measurable_id (by fun_prop) (fun θ => by positivity)
    witnessPartialLik (by unfold witnessPartialLik; fun_prop)

/-! ## 6. `betaBinom_plate_fiberwise_sound` (2-group Beta-Binomial plate) -/

/-- Concrete 2-group Beta shape `α g θ = 3/2 + g + θ² > 0`. -/
def witnessBetaAlpha : Fin 2 → ℝ → ℝ := fun g θ => 3 / 2 + (g : ℝ) + θ ^ 2

/-- Concrete 2-group Beta shape `β g θ = 2 + θ² > 0`. -/
def witnessBetaBeta : Fin 2 → ℝ → ℝ := fun _ θ => 2 + θ ^ 2

/-- Concrete trial counts `n = (5, 8)` and successes `y = (3, 2)`. -/
def witnessBinomN : Fin 2 → ℕ := ![5, 8]
def witnessBinomY : Fin 2 → ℕ := ![3, 2]

private lemma witnessBetaAlpha_meas (g : Fin 2) : Measurable (witnessBetaAlpha g) := by
  unfold witnessBetaAlpha; fun_prop

private lemma witnessBetaBeta_meas (g : Fin 2) : Measurable (witnessBetaBeta g) := by
  unfold witnessBetaBeta; fun_prop

/-- Non-vacuity witness for `betaBinom_plate_fiberwise_sound` on a concrete 2-group
Beta-Binomial plate with hyperprior `gaussianReal 0 1`. -/
theorem witness_betaBinom_plate_fiberwise_sound :
    let kPrior := betaBlockKernel 2 witnessBetaAlpha witnessBetaBeta
      witnessBetaAlpha_meas witnessBetaBeta_meas
    let kPost := betaBlockKernel 2
      (fun g θ => witnessBetaAlpha g θ + (witnessBinomY g : ℝ))
      (fun g θ => witnessBetaBeta g θ + ((witnessBinomN g - witnessBinomY g : ℕ) : ℝ))
      (fun g => (witnessBetaAlpha_meas g).add measurable_const)
      (fun g => (witnessBetaBeta_meas g).add measurable_const)
    let lik : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ :=
      fun x => ∏ g : Fin 2, ENNReal.ofReal (binomPmf (witnessBinomN g) (witnessBinomY g) (x.2 g))
    let marg : ℝ → ℝ≥0∞ :=
      fun θ => ENNReal.ofReal
        (∏ g : Fin 2, betaBinomPmf (witnessBinomN g) (witnessBetaAlpha g θ)
          (witnessBetaBeta g θ) (witnessBinomY g))
    FiberwiseSoundRewrite
      (((gaussianReal 0 1) ⊗ₘ kPrior).withDensity lik)
      ((gaussianReal 0 1).withDensity marg)
      (Kernel.id ×ₖ kPost) :=
  betaBinom_plate_fiberwise_sound (gaussianReal 0 1) 2
    witnessBetaAlpha witnessBetaBeta witnessBetaAlpha_meas witnessBetaBeta_meas
    (fun g θ => by
      unfold witnessBetaAlpha
      have hg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g.val
      have hsq : (0 : ℝ) ≤ θ ^ 2 := sq_nonneg θ
      linarith)
    (fun _ θ => by unfold witnessBetaBeta; positivity)
    witnessBinomN witnessBinomY
    (fun g => by fin_cases g <;> decide)

/-! ## 7. `gammaPoisson_prod_fiberwise_sound` (3-observation Gamma-Poisson plate) -/

/-- Concrete 3-observation exposure vector `e = (1, 2, 3/2) ≥ 0`. -/
def witnessPoissonExp : Fin 3 → ℝ := ![1, 2, 3 / 2]

/-- Concrete 3-observation Poisson count vector `ys = (4, 0, 7)`. -/
def witnessPoissonCounts : Fin 3 → ℕ := ![4, 0, 7]

private lemma witnessGammaAlpha_meas : Measurable (fun θ : ℝ => 2 + θ ^ 2) := by fun_prop
private lemma witnessGammaBeta_meas : Measurable (fun θ : ℝ => 1 + θ ^ 2) := by fun_prop

/-- Non-vacuity witness for `gammaPoisson_prod_fiberwise_sound` on a concrete 3-observation
Gamma-Poisson model with hyperprior `gaussianReal 0 1`. -/
theorem witness_gammaPoisson_prod_fiberwise_sound :
    let kPrior := gammaKernel (fun θ => 2 + θ ^ 2) (fun θ => 1 + θ ^ 2)
      witnessGammaAlpha_meas witnessGammaBeta_meas
    let kPost := gammaKernel
      (fun θ => (2 + θ ^ 2) + ((∑ i : Fin 3, witnessPoissonCounts i : ℕ) : ℝ))
      (fun θ => (1 + θ ^ 2) + ∑ i : Fin 3, witnessPoissonExp i)
      (witnessGammaAlpha_meas.add measurable_const)
      (witnessGammaBeta_meas.add measurable_const)
    let lik : ℝ × ℝ → ℝ≥0∞ :=
      fun x => ENNReal.ofReal (poissonProdPmf witnessPoissonExp witnessPoissonCounts x.2)
    let marg : ℝ → ℝ≥0∞ :=
      fun θ => ENNReal.ofReal
        (negBinProdMarginal (2 + θ ^ 2) (1 + θ ^ 2) witnessPoissonExp witnessPoissonCounts)
    FiberwiseSoundRewrite
      (((gaussianReal 0 1) ⊗ₘ kPrior).withDensity lik)
      ((gaussianReal 0 1).withDensity marg)
      (Kernel.id ×ₖ kPost) :=
  gammaPoisson_prod_fiberwise_sound (gaussianReal 0 1)
    (fun θ => 2 + θ ^ 2) (fun θ => 1 + θ ^ 2)
    witnessGammaAlpha_meas witnessGammaBeta_meas
    (fun θ => by positivity) (fun θ => by positivity)
    witnessPoissonExp
    (fun i => by fin_cases i <;> simp [witnessPoissonExp]; norm_num)
    witnessPoissonCounts

/-! ## 8. `helmert_interceptMean_collapse_fiberwise` (`G = 4`, `μ₀ = 1/2`, `τ₀ = 2`, `σ = 3/2`) -/

/-- Non-vacuity witness for `helmert_interceptMean_collapse_fiberwise` on a concrete 5-group
(`G = 4`) intercept-plus-random-effects model. -/
theorem witness_helmert_interceptMean_collapse_fiberwise :
    let vμ : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ 2)
    let vm : ℝ≥0 := Real.toNNReal (((3 / 2 : ℝ) ^ 2) / ((4 : ℝ) + 1))
    let vTot : ℝ≥0 := vμ + vm
    let w : ℝ := (vm : ℝ) / (vTot : ℝ)
    let vPost : ℝ≥0 := Real.toNNReal ((vμ : ℝ) * (vm : ℝ) / (vTot : ℝ))
    let joint : Measure (ℝ × ℝ) :=
      ((gaussianReal (1 / 2) vμ).prod (gaussianReal 0 vm)).map (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
    let kCond : Kernel ℝ ℝ :=
      gaussKernel (fun μ_eff => w * (μ_eff - 1 / 2)) (fun _ => vPost)
        (measurable_const.mul (measurable_id.sub measurable_const)) measurable_const
    FiberwiseSoundRewrite joint (gaussianReal (1 / 2) vTot) (Kernel.id ×ₖ kCond) :=
  helmert_interceptMean_collapse_fiberwise 4 (1 / 2) (by norm_num) (by norm_num)

/-! ## 9. `kron_add_noise_posDef` & `kron_add_noise_quadForm` (non-diagonal 2×2 × 2×2 Kronecker GP) -/

/-- Concrete Pythagorean `2 × 2` orthogonal rotation `U₁` (`3/5, 4/5`). -/
def witnessKronU1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

/-- Concrete Pythagorean `2 × 2` orthogonal rotation `U₂` (`5/13, 12/13`). -/
def witnessKronU2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5 / 13, -(12 / 13); 12 / 13, 5 / 13]

/-- Concrete nonnegative eigenvalues for factor 1 (`2, 1/2`). -/
def witnessKronLam1 : Fin 2 → ℝ := ![2, 1 / 2]

/-- Concrete nonnegative eigenvalues for factor 2 (`3, 1/4`). -/
def witnessKronLam2 : Fin 2 → ℝ := ![3, 1 / 4]

/-- Concrete factor-1 PSD kernel matrix `K₁ = U₁ * diag(λ₁) * U₁ᵀ`. -/
def witnessKronK1 : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessKronU1 * diagonal witnessKronLam1 * witnessKronU1ᵀ

/-- Concrete factor-2 PSD kernel matrix `K₂ = U₂ * diag(λ₂) * U₂ᵀ`. -/
def witnessKronK2 : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessKronU2 * diagonal witnessKronLam2 * witnessKronU2ᵀ

/-- Concrete non-zero response vector `y` on the `2 × 2` grid. -/
def witnessKronY : Fin 2 × Fin 2 → ℝ := fun p => (p.1 : ℝ) + 2 * (p.2 : ℝ) + 1

private lemma witnessKronU1_orth : witnessKronU1ᵀ * witnessKronU1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessKronU1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma witnessKronU2_orth : witnessKronU2ᵀ * witnessKronU2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessKronU2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma witnessKronLam1_nonneg (i : Fin 2) : 0 ≤ witnessKronLam1 i := by
  fin_cases i <;> simp [witnessKronLam1]

private lemma witnessKronLam2_nonneg (j : Fin 2) : 0 ≤ witnessKronLam2 j := by
  fin_cases j <;> simp [witnessKronLam2]

/-- Non-vacuity witness for `kron_add_noise_posDef` on two non-diagonal `2 × 2` rotated PSD
matrices with observation noise `σ = 1/2`. -/
theorem witness_kron_add_noise_posDef :
    (witnessKronK1 ⊗ₖ witnessKronK2 +
      (1 / 2 : ℝ) ^ 2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosDef :=
  kron_add_noise_posDef
    witnessKronK1 witnessKronU1 witnessKronLam1
    witnessKronK2 witnessKronU2 witnessKronLam2
    witnessKronU1_orth witnessKronU2_orth rfl rfl
    witnessKronLam1_nonneg witnessKronLam2_nonneg (by norm_num)

/-- Non-vacuity witness for `kron_add_noise_quadForm` on the concrete `2 × 2` Kronecker GP
grid with non-zero observation vector `witnessKronY`. -/
theorem witness_kron_add_noise_quadForm :
    witnessKronY ⬝ᵥ
      ((witnessKronK1 ⊗ₖ witnessKronK2 +
        (1 / 2 : ℝ) ^ 2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))⁻¹ *ᵥ
        witnessKronY) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (((witnessKronU1 ⊗ₖ witnessKronU2)ᵀ *ᵥ witnessKronY) (i, j)) ^ 2 /
          (witnessKronLam1 i * witnessKronLam2 j + (1 / 2 : ℝ) ^ 2) :=
  kron_add_noise_quadForm
    witnessKronK1 witnessKronU1 witnessKronLam1
    witnessKronK2 witnessKronU2 witnessKronLam2
    witnessKronU1_orth witnessKronU2_orth rfl rfl
    witnessKronLam1_nonneg witnessKronLam2_nonneg (by norm_num)
    witnessKronY

/-! ## 10. `omelyanMn2Rollout_symGuard_integral_balance` (2D anharmonic oscillator, `L = 3`) -/

/-- Concrete 2D anharmonic potential `U(q) = (q₀² + 2 q₁²)/2 + q₀⁴/4`. -/
def witnessOmelyanU : (Fin 2 → ℝ) → ℝ :=
  fun q => (q 0 ^ 2 + 2 * q 1 ^ 2) / 2 + q 0 ^ 4 / 4

/-- Exact gradient `∇U(q) = (q₀ + q₀³, 2 q₁)`. -/
def witnessOmelyanGradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun q => ![q 0 + q 0 ^ 3, 2 * q 1]

/-- Concrete non-diagonal symmetric inverse mass matrix `M⁻¹ = [[2, 1/2], [1/2, 3]]`. -/
def witnessOmelyanMinv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1 / 2; 1 / 2, 3]

/-- Concrete measurable two-state phase-space test function. -/
def witnessOmelyanTestF :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ≥0∞ :=
  fun s₁ s₂ => ENNReal.ofReal (Real.exp (-(s₁.1 0 ^ 2 + s₂.1 1 ^ 2)))

/-- Non-vacuity witness for `omelyanMn2Rollout_symGuard_integral_balance` on a 2D anharmonic
oscillator with non-diagonal inverse mass, `ε = 1/10`, `λ = omelyanLambdaC`, guard `B = 1000`,
and `L = 3` Omelyan-MN2 steps. -/
theorem witness_omelyanMn2Rollout_symGuard_integral_balance :
    let Φ := omelyanMn2Rollout witnessOmelyanGradU witnessOmelyanMinv (1 / 10) omelyanLambdaC 3
    let μ := (volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ))
    let w : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.exp (-hamiltonian witnessOmelyanU witnessOmelyanMinv s) *
        symGuardAccept 1000
          (omelyanDeltaH witnessOmelyanU witnessOmelyanMinv witnessOmelyanGradU
            (1 / 10) omelyanLambdaC 3 s))
    ∫⁻ s, w s * witnessOmelyanTestF s (Φ s) ∂μ =
      ∫⁻ s, w s * witnessOmelyanTestF (momFlip (Φ s)) (momFlip s) ∂μ := by
  refine omelyanMn2Rollout_symGuard_integral_balance
    witnessOmelyanU (by unfold witnessOmelyanU; fun_prop)
    witnessOmelyanMinv
    witnessOmelyanGradU
    (by
      refine measurable_pi_iff.mpr fun i => ?_
      fin_cases i <;> simp [witnessOmelyanGradU] <;> fun_prop)
    (1 / 10) omelyanLambdaC 1000 3
    witnessOmelyanTestF
    (by unfold Function.uncurry witnessOmelyanTestF; fun_prop)

/-! ## 11. `asisInterweaveKernel_soundRewrite` (2D affine non-centering ASIS interweaving) -/

/-- Concrete 2D affine non-centering measurable bijection `z ↦ (1, -2) + 3 • z`. -/
def witnessAsisEquiv : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  affineNonCenterEquiv ![1, -2] 3 (by norm_num)

/-- Concrete 2D standard-normal non-centered target measure `πNC`. -/
def witnessAsisPiNC : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)

/-- Concrete 2D centered target measure `πC = πNC.map T`. -/
def witnessAsisPiC : Measure (Fin 2 → ℝ) :=
  witnessAsisPiNC.map witnessAsisEquiv

private lemma witnessAsisPiNC_isProb : IsProbabilityMeasure witnessAsisPiNC := by
  unfold witnessAsisPiNC
  infer_instance

private lemma witnessAsisPiC_isProb : IsProbabilityMeasure witnessAsisPiC :=
  have := witnessAsisPiNC_isProb
  ⟨by
    unfold witnessAsisPiC
    rw [Measure.map_apply witnessAsisEquiv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Non-vacuity witness for `asisInterweaveKernel_soundRewrite` on a concrete 2D affine
centered/non-centered pair linked by `witnessAsisEquiv`, with non-identity independent-refresh
Markov kernels `Kernel.const _ witnessAsisPiC` and `Kernel.const _ witnessAsisPiNC`. -/
theorem witness_asisInterweaveKernel_soundRewrite :
    SoundRewrite witnessAsisPiC witnessAsisPiC
      (asisInterweaveKernel witnessAsisEquiv
        (Kernel.const (Fin 2 → ℝ) witnessAsisPiC)
        (Kernel.const (Fin 2 → ℝ) witnessAsisPiNC)) := by
  have : IsProbabilityMeasure witnessAsisPiNC := witnessAsisPiNC_isProb
  have : IsProbabilityMeasure witnessAsisPiC := witnessAsisPiC_isProb
  have hinvC : witnessAsisPiC.bind (Kernel.const (Fin 2 → ℝ) witnessAsisPiC) = witnessAsisPiC := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [Kernel.const_apply, lintegral_const, measure_univ]
  have hinvNC : witnessAsisPiNC.bind (Kernel.const (Fin 2 → ℝ) witnessAsisPiNC) = witnessAsisPiNC := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [Kernel.const_apply, lintegral_const, measure_univ]
  exact asisInterweaveKernel_soundRewrite
    witnessAsisEquiv witnessAsisPiC witnessAsisPiNC
    (Kernel.const (Fin 2 → ℝ) witnessAsisPiC)
    (Kernel.const (Fin 2 → ℝ) witnessAsisPiNC)
    rfl hinvC hinvNC

end VacuityWitnesses
end NumenomicsPPL
