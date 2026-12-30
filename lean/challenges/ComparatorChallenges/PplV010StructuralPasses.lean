import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.DependentBijector
import NumenomicsPPL.LogQuad
import NumenomicsPPL.NonCenter
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.V010StructuralPasses`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NumenomicsPPL

/-! ## Section 1: Non-Gaussian Conjugacy (`FiberwiseSoundRewrite`) -/

/-! ### 1.1 Beta–Binomial Conjugacy -/

def betaPdf (α β p : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal α β p

def binomPmf (n y : ℕ) (p : ℝ) : ℝ :=
  (n.choose y : ℝ) * p ^ y * (1 - p) ^ (n - y)

def betaBinomPmf (n : ℕ) (α β : ℝ) (y : ℕ) : ℝ :=
  (n.choose y : ℝ) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
    (Real.Gamma (α + (y : ℝ)) * Real.Gamma (β + ((n - y : ℕ) : ℝ)) /
      Real.Gamma (α + β + (n : ℝ)))

theorem betaBinomPmf_nonneg (n y : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ betaBinomPmf n α β y := by
  sorry

theorem betaBinom_bayes_factorization {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    betaPdf α β p * binomPmf n y p =
      betaBinomPmf n α β y * betaPdf (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ)) p := by
  sorry

theorem betaBinom_bayes_factorization_all {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) (p : ℝ) :
    betaPdf α β p * binomPmf n y p =
      betaBinomPmf n α β y * betaPdf (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ)) p := by
  sorry

theorem betaBinom_integral_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) :
    ∫ p in Ioo (0 : ℝ) 1, betaPdf α β p * binomPmf n y p = betaBinomPmf n α β y := by
  sorry

theorem betaBinom_lintegral_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) :
    ∫⁻ p : ℝ, ENNReal.ofReal (betaPdf α β p * binomPmf n y p) =
      ENNReal.ofReal (betaBinomPmf n α β y) := by
  sorry

theorem betaBinom_plate_factorization {G : ℕ} {α β : Fin G → ℝ}
    (hα : ∀ g, 0 < α g) (hβ : ∀ g, 0 < β g)
    {n y : Fin G → ℕ} (hy : ∀ g, y g ≤ n g) (p : Fin G → ℝ) :
    (∏ g : Fin G, betaPdf (α g) (β g) (p g) * binomPmf (n g) (y g) (p g)) =
      (∏ g : Fin G, betaBinomPmf (n g) (α g) (β g) (y g)) *
        (∏ g : Fin G, betaPdf (α g + (y g : ℝ)) (β g + ((n g - y g : ℕ) : ℝ)) (p g)) := by
  sorry

theorem betaBinom_plate_lintegral_eq {G : ℕ} {α β : Fin G → ℝ}
    (hα : ∀ g, 0 < α g) (hβ : ∀ g, 0 < β g)
    {n y : Fin G → ℕ} (hy : ∀ g, y g ≤ n g) :
    ∫⁻ p : Fin G → ℝ,
        (∏ g : Fin G, ENNReal.ofReal (betaPdf (α g) (β g) (p g) * binomPmf (n g) (y g) (p g)))
        ∂(Measure.pi fun _ : Fin G => (volume : Measure ℝ)) =
      ENNReal.ofReal (∏ g : Fin G, betaBinomPmf (n g) (α g) (β g) (y g)) := by
  sorry

def betaMarkovKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (_hα : Measurable α) (_hβ : Measurable β) : Kernel Θ ℝ :=
  (Kernel.const Θ (volume : Measure ℝ)).withDensity
    (fun θ p => ProbabilityTheory.betaPDF (α θ) (β θ) p)

theorem betaMarkovKernel_apply {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) (θ : Θ) :
    betaMarkovKernel α β hα hβ θ = ProbabilityTheory.betaMeasure (α θ) (β θ) := by
  sorry

theorem isMarkovKernel_betaMarkovKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ) :
    IsMarkovKernel (betaMarkovKernel α β hα hβ) := by
  sorry

def betaBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    (G : ℕ) → (α β : Fin G → Θ → ℝ) →
    (∀ g, Measurable (α g)) → (∀ g, Measurable (β g)) →
    Kernel Θ (Fin G → ℝ)
  | 0, _, _, _, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | G + 1, α, β, hα, hβ =>
    let k0 := betaMarkovKernel (α 0) (β 0) (hα 0) (hβ 0)
    let kRest := betaBlockKernel G (fun g => α g.succ) (fun g => β g.succ)
      (fun g => hα g.succ) (fun g => hβ g.succ)
    (k0 ×ₖ kRest).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm

theorem isMarkovKernel_betaBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (α β : Fin G → Θ → ℝ)
      (hα : ∀ g, Measurable (α g)) (hβ : ∀ g, Measurable (β g))
      (_ : ∀ g θ, 0 < α g θ) (_ : ∀ g θ, 0 < β g θ),
      IsMarkovKernel (betaBlockKernel G α β hα hβ) := by
  sorry

theorem betaBlockKernel_apply {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (α β : Fin G → Θ → ℝ)
      (hα : ∀ g, Measurable (α g)) (hβ : ∀ g, Measurable (β g))
      (_ : ∀ g θ, 0 < α g θ) (_ : ∀ g θ, 0 < β g θ) (θ : Θ),
      betaBlockKernel G α β hα hβ θ =
        Measure.pi (fun g => ProbabilityTheory.betaMeasure (α g θ) (β g θ)) := by
  sorry

theorem betaBinom_plate_fiberwise_sound {Θ : Type*} [MeasurableSpace Θ]
    (μΘ : Measure Θ) [SFinite μΘ] (G : ℕ)
    (α β : Fin G → Θ → ℝ) (hα : ∀ g, Measurable (α g)) (hβ : ∀ g, Measurable (β g))
    (hαpos : ∀ g θ, 0 < α g θ) (hβpos : ∀ g θ, 0 < β g θ)
    (n y : Fin G → ℕ) (hy : ∀ g, y g ≤ n g) :
    let kPrior := betaBlockKernel G α β hα hβ
    let kPost := betaBlockKernel G
      (fun g θ => α g θ + (y g : ℝ))
      (fun g θ => β g θ + ((n g - y g : ℕ) : ℝ))
      (fun g => (hα g).add measurable_const)
      (fun g => (hβ g).add measurable_const)
    let lik : Θ × (Fin G → ℝ) → ℝ≥0∞ :=
      fun x => ∏ g : Fin G, ENNReal.ofReal (binomPmf (n g) (y g) (x.2 g))
    let marg : Θ → ℝ≥0∞ :=
      fun θ => ENNReal.ofReal (∏ g : Fin G, betaBinomPmf (n g) (α g θ) (β g θ) (y g))
    FiberwiseSoundRewrite
      ((μΘ ⊗ₘ kPrior).withDensity lik)
      (μΘ.withDensity marg)
      (Kernel.id ×ₖ kPost) := by
  sorry

/-! ### 1.2 Gamma–Poisson (`NegBin`) Conjugacy -/

def gammaPdf (α β lam : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal α β lam

def poissonRatePmf (E : ℝ) (y : ℕ) (lam : ℝ) : ℝ :=
  (E * lam) ^ y * Real.exp (-(E * lam)) / (y.factorial : ℝ)

def poissonProdPmf {k : ℕ} (e : Fin k → ℝ) (ys : Fin k → ℕ) (lam : ℝ) : ℝ :=
  ∏ i : Fin k, poissonRatePmf (e i) (ys i) lam

def negBinMarginal (α β E : ℝ) (y : ℕ) : ℝ :=
  (E ^ y / (y.factorial : ℝ)) * (β ^ α / Real.Gamma α) *
    (Real.Gamma (α + (y : ℝ)) / (β + E) ^ (α + (y : ℝ)))

def negBinProdMarginal {k : ℕ} (α β : ℝ) (e : Fin k → ℝ) (ys : Fin k → ℕ) : ℝ :=
  (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) *
    (β ^ α / Real.Gamma α) *
    (Real.Gamma (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)) /
      (β + ∑ i : Fin k, e i) ^ (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)))

theorem negBinMarginal_nonneg {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E) (y : ℕ) :
    0 ≤ negBinMarginal α β E y := by
  sorry

theorem negBinProdMarginal_nonneg {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) :
    0 ≤ negBinProdMarginal α β e ys := by
  sorry

theorem poissonProdPmf_eq {k : ℕ} (e : Fin k → ℝ) (ys : Fin k → ℕ) (lam : ℝ) :
    poissonProdPmf e ys lam =
      (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) *
        lam ^ (∑ i : Fin k, ys i) *
        Real.exp (-((∑ i : Fin k, e i) * lam)) := by
  sorry

theorem gammaPoisson_bayes_factorization {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E)
    (y : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    gammaPdf α β lam * poissonRatePmf E y lam =
      negBinMarginal α β E y * gammaPdf (α + (y : ℝ)) (β + E) lam := by
  sorry

theorem gammaPoisson_prod_bayes_factorization {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    gammaPdf α β lam * poissonProdPmf e ys lam =
      negBinProdMarginal α β e ys *
        gammaPdf (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)) (β + ∑ i : Fin k, e i) lam := by
  sorry

theorem gammaPoisson_integral_eq {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E) (y : ℕ) :
    ∫ lam in Ioi (0 : ℝ), gammaPdf α β lam * poissonRatePmf E y lam = negBinMarginal α β E y := by
  sorry

theorem gammaPoisson_prod_integral_eq {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) :
    ∫ lam in Ioi (0 : ℝ), gammaPdf α β lam * poissonProdPmf e ys lam =
      negBinProdMarginal α β e ys := by
  sorry

def gammaKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (_hα : Measurable α) (_hβ : Measurable β) : Kernel Θ ℝ :=
  (Kernel.const Θ (volume : Measure ℝ)).withDensity
    (fun θ lam => ProbabilityTheory.gammaPDF (α θ) (β θ) lam)

theorem gammaKernel_apply {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) (θ : Θ) :
    gammaKernel α β hα hβ θ = ProbabilityTheory.gammaMeasure (α θ) (β θ) := by
  sorry

theorem isMarkovKernel_gammaKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ) :
    IsMarkovKernel (gammaKernel α β hα hβ) := by
  sorry

theorem gammaPoisson_prod_fiberwise_sound {Θ : Type*} [MeasurableSpace Θ]
    (μΘ : Measure Θ) [SFinite μΘ] {k : ℕ}
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ)
    (e : Fin k → ℝ) (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) :
    let kPrior := gammaKernel α β hα hβ
    let kPost := gammaKernel
      (fun θ => α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ))
      (fun θ => β θ + ∑ i : Fin k, e i)
      (hα.add measurable_const)
      (hβ.add measurable_const)
    let lik : Θ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (poissonProdPmf e ys x.2)
    let marg : Θ → ℝ≥0∞ := fun θ => ENNReal.ofReal (negBinProdMarginal (α θ) (β θ) e ys)
    FiberwiseSoundRewrite
      ((μΘ ⊗ₘ kPrior).withDensity lik)
      (μΘ.withDensity marg)
      (Kernel.id ×ₖ kPost) := by
  sorry

theorem gammaPoisson_fiberwise_sound {Θ : Type*} [MeasurableSpace Θ]
    (μΘ : Measure Θ) [SFinite μΘ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ)
    (E : ℝ) (hE : 0 ≤ E) (y : ℕ) :
    let kPrior := gammaKernel α β hα hβ
    let kPost := gammaKernel
      (fun θ => α θ + (y : ℝ)) (fun θ => β θ + E)
      (hα.add measurable_const) (hβ.add measurable_const)
    let lik : Θ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (poissonRatePmf E y x.2)
    let marg : Θ → ℝ≥0∞ := fun θ => ENNReal.ofReal (negBinMarginal (α θ) (β θ) E y)
    FiberwiseSoundRewrite
      ((μΘ ⊗ₘ kPrior).withDensity lik)
      (μΘ.withDensity marg)
      (Kernel.id ×ₖ kPost) := by
  sorry

/-! ### 1.3 Dirichlet–Multinomial (`K` categories) Conjugacy -/

def dirichletUnnorm {K : ℕ} (α p : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, (p k) ^ (α k - 1)

def dirichletNorm {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  (∏ k : Fin K, Real.Gamma (α k)) / Real.Gamma (∑ k : Fin K, α k)

def multinomCoeff {K : ℕ} (y : Fin K → ℕ) : ℝ :=
  ((∑ k : Fin K, y k).factorial : ℝ) / ∏ k : Fin K, ((y k).factorial : ℝ)

def multinomPmf {K : ℕ} (y : Fin K → ℕ) (p : Fin K → ℝ) : ℝ :=
  multinomCoeff y * ∏ k : Fin K, (p k) ^ (y k)

def dirichletMultinomRatio {K : ℕ} (α : Fin K → ℝ) (y : Fin K → ℕ) : ℝ :=
  multinomCoeff y * (dirichletNorm (fun k => α k + (y k : ℝ)) / dirichletNorm α)

theorem dirichletNorm_pos {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    0 < dirichletNorm α := by
  sorry

theorem dirichletNorm_ratio_eq {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (y : Fin K → ℕ) :
    dirichletNorm (fun k => α k + (y k : ℝ)) / dirichletNorm α =
      (Real.Gamma (∑ k : Fin K, α k) /
          Real.Gamma ((∑ k : Fin K, α k) + ((∑ k : Fin K, y k : ℕ) : ℝ))) *
        (∏ k : Fin K, Real.Gamma (α k + (y k : ℝ)) / Real.Gamma (α k)) := by
  sorry

theorem dirichletMultinom_unnorm_factorization {K : ℕ} (α : Fin K → ℝ) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    dirichletUnnorm α p * multinomPmf y p =
      multinomCoeff y * dirichletUnnorm (fun k => α k + (y k : ℝ)) p := by
  sorry

theorem dirichletMultinom_bayes_factorization {K : ℕ} (hK : 0 < K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    (dirichletUnnorm α p / dirichletNorm α) * multinomPmf y p =
      dirichletMultinomRatio α y *
        (dirichletUnnorm (fun k => α k + (y k : ℝ)) p /
          dirichletNorm (fun k => α k + (y k : ℝ))) := by
  sorry

theorem dirichletMultinom_logDensity_factorization {K : ℕ} (hK : 0 < K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (_hsimp : ∑ k : Fin K, p k = 1) :
    Real.log (dirichletUnnorm α p / dirichletNorm α) + Real.log (multinomPmf y p) =
      Real.log (dirichletMultinomRatio α y) +
        Real.log (dirichletUnnorm (fun k => α k + (y k : ℝ)) p /
          dirichletNorm (fun k => α k + (y k : ℝ))) := by
  sorry

/-! ## Section 2: Automatic Thin-QR Orthogonalization (`X = Q * R`) -/

theorem thinQR_linearPredictor_eq {N P : ℕ}
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0) (θ : Fin P → ℝ) :
    X *ᵥ (R⁻¹ *ᵥ θ) = Q *ᵥ θ := by
  sorry

theorem stanScaledQR_eq {N P : ℕ} (hN : 2 ≤ N)
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0) :
    let c : ℝ := Real.sqrt ((N : ℝ) - 1)
    let Q_ast : Matrix (Fin N) (Fin P) ℝ := c • Q
    let R_ast : Matrix (Fin P) (Fin P) ℝ := c⁻¹ • R
    0 < c ∧ Q_ast * R_ast = X ∧ R_ast.det = (c ^ P)⁻¹ * R.det ∧ R_ast.det ≠ 0 := by
  sorry

theorem upperTriangular_det_eq_prod {P : ℕ} (R : Matrix (Fin P) (Fin P) ℝ)
    (hup : ∀ i j : Fin P, j < i → R i j = 0) :
    R.det = ∏ i : Fin P, R i i := by
  sorry

theorem upperTriangular_inv_log_abs_det {P : ℕ} (R : Matrix (Fin P) (Fin P) ℝ)
    (hup : ∀ i j : Fin P, j < i → R i j = 0)
    (hdiag : ∀ i : Fin P, R i i ≠ 0) :
    R.det ≠ 0 ∧ Real.log |R⁻¹.det| = -∑ i : Fin P, Real.log |R i i| := by
  sorry

theorem thinQR_changeOfVariables_map {N P : ℕ}
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0)
    (pβ : (Fin P → ℝ) → ℝ≥0∞) (hpβ : Measurable pβ)
    (lik : (Fin N → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    ((volume : Measure (Fin P → ℝ)).withDensity
        (fun θ => pβ (R⁻¹ *ᵥ θ) * lik (Q *ᵥ θ) * ENNReal.ofReal |R.det|⁻¹)).map
        (fun θ => R⁻¹ *ᵥ θ) =
      (volume : Measure (Fin P → ℝ)).withDensity
        (fun β => pβ β * lik (X *ᵥ β)) := by
  sorry

theorem thinQR_soundRewrite {N P : ℕ}
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0)
    (pβ : (Fin P → ℝ) → ℝ≥0∞) (hpβ : Measurable pβ)
    (lik : (Fin N → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    SoundRewrite
      ((volume : Measure (Fin P → ℝ)).withDensity (fun β => pβ β * lik (X *ᵥ β)))
      ((volume : Measure (Fin P → ℝ)).withDensity
        (fun θ => pβ (R⁻¹ *ᵥ θ) * lik (Q *ᵥ θ) * ENNReal.ofReal |R.det|⁻¹))
      (Kernel.deterministic (fun θ => R⁻¹ *ᵥ θ)
        (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin R⁻¹)).measurable) := by
  sorry

/-! ## Section 3: Helmert Intercept-Mean Collapse & Data-Informed Partial Centering -/

/-! ### 3.1 Helmert Intercept-Mean Collapse -/

def helmertAug (G : ℕ) : Matrix (Fin (G + 1)) (Fin (G + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (1 / Real.sqrt ((G : ℝ) + 1)) (fun k => helmertMatrix G i k) j

theorem helmertAug_transpose_mul_self (G : ℕ) :
    (helmertAug G)ᵀ * helmertAug G = 1 := by
  sorry

theorem helmertAug_mul_transpose (G : ℕ) :
    helmertAug G * (helmertAug G)ᵀ = 1 := by
  sorry

theorem helmertAug_abs_det (G : ℕ) :
    |(helmertAug G).det| = 1 := by
  sorry

theorem helmertAug_mulVec_cons (G : ℕ) (m : ℝ) (v : Fin G → ℝ) :
    helmertAug G *ᵥ Fin.cons (Real.sqrt ((G : ℝ) + 1) * m) v =
      (fun _ => m) + helmertMatrix G *ᵥ v := by
  sorry

theorem helmert_intercept_sum_sq_split (G : ℕ) (m : ℝ) (v : Fin G → ℝ) :
    ∑ i : Fin (G + 1), (m + (helmertMatrix G *ᵥ v) i) ^ 2 =
      ((G : ℝ) + 1) * m ^ 2 + ∑ j : Fin G, (v j) ^ 2 := by
  sorry

theorem orthogonal_preserves_isoGaussian {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).map
        (fun x => Q *ᵥ x) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  sorry

theorem helmert_isoGaussian_factorization (G : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianReal 0 (⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0)).prod
        (Measure.pi fun _ : Fin G => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))).map
        (fun p : ℝ × (Fin G → ℝ) => (fun _ => p.1) + helmertMatrix G *ᵥ p.2) =
      Measure.pi fun _ : Fin (G + 1) => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  sorry

theorem helmert_interceptMean_marginal (G : ℕ) (μ₀ τ₀ σ : ℝ) :
    ((gaussianReal μ₀ (⟨τ₀ ^ 2, sq_nonneg τ₀⟩ : ℝ≥0)).prod
        (gaussianReal 0 (⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0))).map
        (fun p : ℝ × ℝ => p.1 + p.2) =
      gaussianReal μ₀ (⟨τ₀ ^ 2 + σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0) := by
  sorry

theorem helmert_interceptMean_collapse_fiberwise (G : ℕ) (μ₀ : ℝ) {τ₀ σ : ℝ}
    (hτ₀ : 0 < τ₀) (hσ : 0 < σ) :
    let vμ : ℝ≥0 := Real.toNNReal (τ₀ ^ 2)
    let vm : ℝ≥0 := Real.toNNReal (σ ^ 2 / ((G : ℝ) + 1))
    let vTot : ℝ≥0 := vμ + vm
    let w : ℝ := (vm : ℝ) / (vTot : ℝ)
    let vPost : ℝ≥0 := Real.toNNReal ((vμ : ℝ) * (vm : ℝ) / (vTot : ℝ))
    let joint : Measure (ℝ × ℝ) :=
      ((gaussianReal μ₀ vμ).prod (gaussianReal 0 vm)).map (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
    let kCond : Kernel ℝ ℝ :=
      gaussKernel (fun μ_eff => w * (μ_eff - μ₀)) (fun _ => vPost)
        (measurable_const.mul (measurable_id.sub measurable_const)) measurable_const
    FiberwiseSoundRewrite joint (gaussianReal μ₀ vTot) (Kernel.id ×ₖ kCond) := by
  sorry

/-! ### 3.2 Data-Informed Partial Centering (`α : ℝ`, specializing to `α ∈ [0, 1]`) -/

def partialCenterFwd (μ σ α z : ℝ) : ℝ :=
  μ + σ ^ α * z

def partialCenterInv (μ σ α θ : ℝ) : ℝ :=
  (θ - μ) / σ ^ α

theorem partialCenter_left_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α z : ℝ) :
    partialCenterInv μ σ α (partialCenterFwd μ σ α z) = z := by
  sorry

theorem partialCenter_right_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α θ : ℝ) :
    partialCenterFwd μ σ α (partialCenterInv μ σ α θ) = θ := by
  sorry

theorem hasDerivAt_partialCenterFwd (μ σ α z : ℝ) :
    HasDerivAt (partialCenterFwd μ σ α) (σ ^ α) z := by
  sorry

theorem partialCenter_log_abs_jac {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    Real.log |σ ^ α| = α * Real.log σ := by
  sorry

theorem partialCenter_pushforward_normal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    (gaussianReal 0 (⟨σ ^ (2 * (1 - α)), (Real.rpow_pos_of_pos hσ _).le⟩ : ℝ≥0)).map
        (partialCenterFwd μ σ α) =
      gaussianReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  sorry

theorem partialCenter_zero_eq (μ σ z : ℝ) :
    partialCenterFwd μ σ 0 z = μ + z ∧ σ ^ (2 * (1 - (0 : ℝ))) = σ ^ 2 := by
  sorry

theorem partialCenter_one_eq (μ σ z : ℝ) :
    partialCenterFwd μ σ 1 z = μ + σ * z ∧ σ ^ (2 * (1 - (1 : ℝ))) = 1 := by
  sorry

lemma measurable_partialCenterPlateMap (G : ℕ) (μ σ α : Fin G → ℝ) :
    Measurable (fun (z : Fin G → ℝ) (g : Fin G) => partialCenterFwd (μ g) (σ g) (α g) (z g)) := by
  sorry

theorem partialCenter_pushforward_normal_plate (G : ℕ) (μ σ α : Fin G → ℝ)
    (hσ : ∀ g, 0 < σ g) :
    (Measure.pi fun g : Fin G =>
        gaussianReal 0 (⟨(σ g) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσ g) _).le⟩ : ℝ≥0)).map
        (fun z g => partialCenterFwd (μ g) (σ g) (α g) (z g)) =
      Measure.pi fun g : Fin G => gaussianReal (μ g) (⟨(σ g) ^ 2, sq_nonneg (σ g)⟩ : ℝ≥0) := by
  sorry

theorem partialCenter_plate_sound (G : ℕ) (μ σ α : Fin G → ℝ) (hσ : ∀ g, 0 < σ g) :
    SoundRewrite
      (Measure.pi fun g : Fin G => gaussianReal (μ g) (⟨(σ g) ^ 2, sq_nonneg (σ g)⟩ : ℝ≥0))
      (Measure.pi fun g : Fin G =>
        gaussianReal 0 (⟨(σ g) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσ g) _).le⟩ : ℝ≥0))
      (Kernel.deterministic (fun z g => partialCenterFwd (μ g) (σ g) (α g) (z g))
        (measurable_partialCenterPlateMap G μ σ α)) := by
  sorry

lemma measurable_partialCenterMap {Θ : Type*} [MeasurableSpace Θ] (G : ℕ)
    (μ σ : Θ → ℝ) (α : Fin G → ℝ) (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable (fun p : Θ × (Fin G → ℝ) =>
      (p.1, fun g => partialCenterFwd (μ p.1) (σ p.1) (α g) (p.2 g))) := by
  sorry

theorem partialCenter_hierarchical_sound {Θ : Type*} [MeasurableSpace Θ]
    (μΘ : Measure Θ) [SFinite μΘ] (G : ℕ)
    (μ σ : Θ → ℝ) (α : Fin G → ℝ)
    (hμ : Measurable μ) (hσ : Measurable σ) (hσpos : ∀ θ, 0 < σ θ)
    (lik : Θ × (Fin G → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    let kCentered := gaussBlockKernel G
      (fun _ θ => μ θ)
      (fun _ θ => Real.toNNReal ((σ θ) ^ 2))
      (fun _ => hμ)
      (fun _ => measurable_real_toNNReal.comp (hσ.pow_const 2))
    let kPartial := gaussBlockKernel G
      (fun _ _ => 0)
      (fun g θ => Real.toNNReal ((σ θ) ^ (2 * (1 - α g))))
      (fun _ => measurable_const)
      (fun g => measurable_real_toNNReal.comp (hσ.pow_const (2 * (1 - α g))))
    let f : Θ × (Fin G → ℝ) → Θ × (Fin G → ℝ) :=
      fun p => (p.1, fun g => partialCenterFwd (μ p.1) (σ p.1) (α g) (p.2 g))
    SoundRewrite
      ((μΘ ⊗ₘ kCentered).withDensity lik)
      ((μΘ ⊗ₘ kPartial).withDensity (fun p => lik (f p)))
      (Kernel.deterministic f (measurable_partialCenterMap G μ σ α hμ hσ)) := by
  sorry

end NumenomicsPPL
