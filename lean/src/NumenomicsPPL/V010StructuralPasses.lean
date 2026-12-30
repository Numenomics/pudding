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
# `NumenomicsPPL.V010StructuralPasses` — Structural Compiler Pass Soundness (`v0.10.0`)

Formalizes exact algebraic, integral, and measure-theoretic soundness for three v0.10.0
structural compiler passes:

## Section 1 — Non-Gaussian Conjugacy (`FiberwiseSoundRewrite`)
* **Beta–Binomial (`v09_efron_morris_baseball`):**
  * `betaBinom_bayes_factorization`, `betaBinom_integral_eq`, `betaBinom_lintegral_eq` —
    for `0 < α`, `0 < β`, and `y ≤ n`, the joint Beta–Binomial density factors into
    `betaBinomPmf n α β y * betaPdf (α + y) (β + (n - y)) p` and integrates to `betaBinomPmf`.
  * `betaBinom_plate_factorization`, `betaBinom_plate_lintegral_eq`,
    `betaBinom_plate_fiberwise_sound` — plated `G`-group extension and explicit
    `FiberwiseSoundRewrite` eliminating `p : Fin G → ℝ` with exact Beta conditional redraw.
* **Gamma–Poisson (`NegBin`):**
  * `poissonProdPmf_eq`, `gammaPoisson_bayes_factorization`,
    `gammaPoisson_prod_bayes_factorization`, `gammaPoisson_integral_eq`,
    `gammaPoisson_prod_integral_eq` — exact marginalization and conditional Gamma posterior
    factorization for both single-count (`0 ≤ E`) and plated `k`-count (`∀ i, 0 ≤ e i`)
    Poisson likelihoods with sufficient statistics `S = ∑ i, ys i` and `E_tot = ∑ i, e i`.
  * `gammaPoisson_fiberwise_sound`, `gammaPoisson_prod_fiberwise_sound` — explicit
    `FiberwiseSoundRewrite` witnesses eliminating `lam : ℝ` with exact Gamma conditional redraw.
* **Dirichlet–Multinomial (`K` categories):**
  * `dirichletNorm_pos`, `dirichletNorm_ratio_eq`, `dirichletMultinom_unnorm_factorization`,
    `dirichletMultinom_bayes_factorization`, `dirichletMultinom_logDensity_factorization` —
    for `0 < K`, `∀ k, 0 < α k`, and `∀ k, 0 < p k` (in particular on the open simplex),
    exact algebraic and log-density Bayes factorization together with the exact
    multivariate-Beta normalizing-constant ratio identity.

## Section 2 — Automatic Thin-QR Orthogonalization (`X = Q * R`)
* `thinQR_linearPredictor_eq` — for `X = Q * R` with `R.det ≠ 0`, `X *ᵥ (R⁻¹ *ᵥ θ) = Q *ᵥ θ`.
* `stanScaledQR_eq` — for `2 ≤ N` and `c = √(N - 1)`, `(c • Q) * (c⁻¹ • R) = X` with
  `(c⁻¹ • R).det = (c ^ P)⁻¹ * R.det ≠ 0`.
* `upperTriangular_det_eq_prod`, `upperTriangular_inv_log_abs_det` — for upper-triangular `R`
  with nonzero diagonal, `R.det = ∏ i, R i i` and `log |R⁻¹.det| = -∑ i, log |R i i|`.
* `thinQR_changeOfVariables_map`, `thinQR_soundRewrite` — exact pushforward and `SoundRewrite`
  for arbitrary measurable prior `pβ` and arbitrary measurable likelihood `lik`.

## Section 3 — Helmert Intercept-Mean Collapse & Data-Informed Partial Centering
* **Helmert Intercept-Mean Collapse (reusing `BijectorsV010.helmertMatrix`):**
  * `helmertAug_transpose_mul_self`, `helmertAug_mul_transpose`, `helmertAug_abs_det`,
    `helmertAug_mulVec_cons`, `helmert_intercept_sum_sq_split` — orthogonal `(G + 1) × (G + 1)`
    completion of `helmertMatrix G` with column `0` equal to `1 / √(G + 1)` and exact
    sum-of-squares split `∑ i, (m + (H *ᵥ v) i)^2 = (G + 1) * m^2 + ∑ j, (v j)^2`.
  * `orthogonal_preserves_isoGaussian`, `helmert_isoGaussian_factorization` — exact isotropic
    Gaussian invariance under orthogonal matrices and decomposition of `N(0, σ² I_{G+1})` into
    independent `m ~ N(0, σ² / (G + 1))` and `v ~ N(0, σ² I_G)` for `0 < σ`.
  * `helmert_interceptMean_marginal`, `helmert_interceptMean_collapse_fiberwise` — for
    `μ ~ N(μ₀, τ₀²)` independent of `m ~ N(0, σ² / (G + 1))` (`0 < τ₀`, `0 < σ`), exact
    marginal `μ_eff = μ + m ~ N(μ₀, τ₀² + σ² / (G + 1))` and `FiberwiseSoundRewrite`
    eliminating `m` with exact Gaussian conditional redraw `m | μ_eff`.
* **Data-Informed Partial Centering (`α : ℝ`, specializing to `α ∈ [0, 1]`):**
  * `partialCenter_left_inv`, `partialCenter_right_inv`, `hasDerivAt_partialCenterFwd`,
    `partialCenter_log_abs_jac`, `partialCenter_pushforward_normal`, `partialCenter_zero_eq`,
    `partialCenter_one_eq` — exact bijection, derivative, log-Jacobian, and Gaussian pushforward
    for `0 < σ` and any `α : ℝ`.
  * `partialCenter_plate_sound`, `partialCenter_hierarchical_sound` — plated `G`-group vector
    `α : Fin G → ℝ` and hierarchical `Θ × (Fin G → ℝ)` `SoundRewrite` witnesses extending
    `NonCenter.lean`.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NumenomicsPPL

/-! ## Internal Measurability & Product-Integral Helpers -/

/-- `Real.Gamma` is measurable on `ℝ` (continuous off the countable set of non-positive integers
`{-m | m : ℕ}`, where it vanishes). -/
private lemma measurable_real_Gamma : Measurable Real.Gamma := by
  let poles : Set ℝ := Set.range (fun m : ℕ => -(m : ℝ))
  have hpoles_count : poles.Countable := Set.countable_range _
  have hpoles_closed : IsClosed poles := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hx
    have hdist : ∀ n, ∃ m : ℕ, -(m : ℝ) = u n := fun n => hu n
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (1 / 2) (by norm_num)
    obtain ⟨mN, hmN⟩ := hdist N
    have hconst : ∀ n ≥ N, u n = u N := by
      intro n hn
      obtain ⟨mn, hmn⟩ := hdist n
      have hd1 := hN n hn
      have hd2 := hN N le_rfl
      have hdist_un : dist (u n) (u N) < 1 := by
        calc dist (u n) (u N) ≤ dist (u n) x + dist x (u N) := dist_triangle _ _ _
        _ = dist (u n) x + dist (u N) x := by rw [dist_comm x (u N)]
        _ < 1 / 2 + 1 / 2 := add_lt_add hd1 hd2
        _ = 1 := by norm_num
      rw [← hmn, ← hmN, Real.dist_eq] at hdist_un
      have hcast : |(mN : ℝ) - (mn : ℝ)| < 1 := by
        have heq : -(mn : ℝ) - -(mN : ℝ) = (mN : ℝ) - (mn : ℝ) := by ring
        rwa [heq] at hdist_un
      have heq_nat : mn = mN := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (1 : ℝ) ≤ (mN : ℝ) - (mn : ℝ) := by
            have : mn + 1 ≤ mN := hlt
            have : ((mn + 1 : ℕ) : ℝ) ≤ (mN : ℝ) := Nat.cast_le.mpr this
            push_cast at this; linarith
          rw [abs_of_nonneg (by linarith)] at hcast; linarith
        · have h1 : (1 : ℝ) ≤ (mn : ℝ) - (mN : ℝ) := by
            have : mN + 1 ≤ mn := hgt
            have : ((mN + 1 : ℕ) : ℝ) ≤ (mn : ℝ) := Nat.cast_le.mpr this
            push_cast at this; linarith
          rw [abs_of_nonpos (by linarith)] at hcast; linarith
      rw [← hmn, ← hmN, heq_nat]
    have hx_eq : x = u N := tendsto_nhds_unique hx (tendsto_atTop_of_eventually_const hconst)
    exact hx_eq ▸ hu N
  have hcont : ContinuousOn Real.Gamma polesᶜ := fun x hx =>
    (Real.differentiableAt_Gamma fun m hxm => hx ⟨m, hxm.symm⟩).continuousAt.continuousWithinAt
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : Real.Gamma ⁻¹' U = (Real.Gamma ⁻¹' U ∩ polesᶜ) ∪ (Real.Gamma ⁻¹' U ∩ poles) := by
    ext x; by_cases hx : x ∈ poles <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (polesᶜ ∩ Real.Gamma ⁻¹' U) :=
      hcont.isOpen_inter_preimage hpoles_closed.isOpen_compl hU
    rw [Set.inter_comm]
    exact hopen.measurableSet
  · exact (hpoles_count.mono Set.inter_subset_right).measurableSet

/-- Fubini factorization for a product of measurable `ℝ≥0∞`-valued functions over `Measure.pi`
on `Fin G → ℝ`. -/
private lemma lintegral_pi_fin_prod :
    ∀ {G : ℕ} (μ : Fin G → Measure ℝ) [∀ g, SigmaFinite (μ g)]
      (f : Fin G → ℝ → ℝ≥0∞) (_ : ∀ g, Measurable (f g)),
      ∫⁻ x : Fin G → ℝ, (∏ g : Fin G, f g (x g)) ∂(Measure.pi μ) =
        ∏ g : Fin G, ∫⁻ y : ℝ, f g y ∂(μ g)
  | 0, μ, _, f, _ => by
    have huniv : (Measure.pi μ) Set.univ = 1 := by
      have hset : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext x; simp
      rw [hset, Measure.pi_pi]
      simp
    simp_rw [Fin.prod_univ_zero]
    rw [lintegral_one, huniv]
  | G + 1, μ, hμ, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hmeas_prod : Measurable (fun x : Fin (G + 1) → ℝ => ∏ g : Fin (G + 1), f g (x g)) :=
      Finset.measurable_prod Finset.univ fun g _ => (hf g).comp (measurable_pi_apply g)
    rw [← hmp.symm.map_eq, lintegral_map hmeas_prod e.symm.measurable]
    have hsplit : ∀ p : ℝ × (Fin G → ℝ),
        (∏ g : Fin (G + 1), f g (e.symm p g)) = f 0 p.1 * ∏ g : Fin G, f g.succ (p.2 g) := by
      intro ⟨x0, xs⟩
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hsplit]
    have hmeas2 : Measurable (fun p : ℝ × (Fin G → ℝ) =>
        f 0 p.1 * ∏ g : Fin G, f g.succ (p.2 g)) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun g _ =>
          (hf g.succ).comp ((measurable_pi_apply g).comp measurable_snd))
    rw [MeasureTheory.lintegral_prod _ hmeas2.aemeasurable]
    have hinner : ∀ x0 : ℝ,
        ∫⁻ xs : Fin G → ℝ, f 0 x0 * (∏ g : Fin G, f g.succ (xs g))
            ∂(Measure.pi fun g : Fin G => μ (Fin.succAbove 0 g)) =
          f 0 x0 * ∏ g : Fin G, ∫⁻ y : ℝ, f g.succ y ∂(μ g.succ) := fun x0 => by
      have hsucc : (fun g : Fin G => μ (Fin.succAbove 0 g)) = fun g => μ g.succ := by
        funext g; rfl
      rw [hsucc, lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun g _ =>
            (hf g.succ).comp (measurable_pi_apply g)),
        lintegral_pi_fin_prod (fun g => μ g.succ) (fun g => f g.succ) (fun g => hf g.succ)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-! ## Section 1: Non-Gaussian Conjugacy (`FiberwiseSoundRewrite`) -/

/-! ### 1.1 Beta–Binomial Conjugacy -/

/-- `Beta(α, β)` probability density on `ℝ`, supported on `(0, 1)`. -/
def betaPdf (α β p : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal α β p

/-- `Binomial(n, p)` probability mass function evaluated at count `y`. -/
def binomPmf (n y : ℕ) (p : ℝ) : ℝ :=
  (n.choose y : ℝ) * p ^ y * (1 - p) ^ (n - y)

/-- Exact `Beta-Binomial(n, α, β)` marginal probability mass function at count `y`. -/
def betaBinomPmf (n : ℕ) (α β : ℝ) (y : ℕ) : ℝ :=
  (n.choose y : ℝ) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
    (Real.Gamma (α + (y : ℝ)) * Real.Gamma (β + ((n - y : ℕ) : ℝ)) /
      Real.Gamma (α + β + (n : ℝ)))

theorem betaBinomPmf_nonneg (n y : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ betaBinomPmf n α β y := by
  unfold betaBinomPmf
  have h1 : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h3 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have h4 : 0 < Real.Gamma (α + (y : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have h5 : 0 < Real.Gamma (β + ((n - y : ℕ) : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have h6 : 0 < Real.Gamma (α + β + (n : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Exact pointwise Beta–Binomial Bayes factorization on `(0, 1)`. -/
theorem betaBinom_bayes_factorization {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    betaPdf α β p * binomPmf n y p =
      betaBinomPmf n α β y * betaPdf (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ)) p := by
  rcases hp with ⟨hp0, hp1⟩
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hny : (y : ℝ) + ((n - y : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hy
  have hsum : (α + (y : ℝ)) + (β + ((n - y : ℕ) : ℝ)) = α + β + (n : ℝ) := by linarith
  have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGab : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGay : Real.Gamma (α + (y : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGbny : Real.Gamma (β + ((n - y : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGabn : Real.Gamma (α + β + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold betaPdf betaBinomPmf binomPmf ProbabilityTheory.betaPDFReal ProbabilityTheory.beta
  rw [ite_eq_left ⟨hp0, hp1⟩, ite_eq_left ⟨hp0, hp1⟩, hsum]
  have hp_pow : p ^ (α - 1) * p ^ y = p ^ (α + (y : ℝ) - 1) := by
    rw [← Real.rpow_natCast p y, ← Real.rpow_add hp0]
    congr 1; ring
  have h1mp_pow : (1 - p) ^ (β - 1) * (1 - p) ^ (n - y) =
      (1 - p) ^ (β + ((n - y : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_natCast (1 - p) (n - y), ← Real.rpow_add h1mp]
    congr 1; ring
  calc
    1 / (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) *
        p ^ (α - 1) * (1 - p) ^ (β - 1) *
        ((n.choose y : ℝ) * p ^ y * (1 - p) ^ (n - y))
        = (n.choose y : ℝ) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
            (p ^ (α - 1) * p ^ y) * ((1 - p) ^ (β - 1) * (1 - p) ^ (n - y)) := by
          field_simp [hGa, hGb, hGab]
    _ = (n.choose y : ℝ) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
          p ^ (α + (y : ℝ) - 1) * (1 - p) ^ (β + ((n - y : ℕ) : ℝ) - 1) := by
          rw [hp_pow, h1mp_pow]
    _ = (n.choose y : ℝ) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
          (Real.Gamma (α + (y : ℝ)) * Real.Gamma (β + ((n - y : ℕ) : ℝ)) /
            Real.Gamma (α + β + (n : ℝ))) *
          (1 / (Real.Gamma (α + (y : ℝ)) * Real.Gamma (β + ((n - y : ℕ) : ℝ)) /
            Real.Gamma (α + β + (n : ℝ))) *
            p ^ (α + (y : ℝ) - 1) * (1 - p) ^ (β + ((n - y : ℕ) : ℝ) - 1)) := by
          field_simp [hGa, hGb, hGab, hGay, hGbny, hGabn]

/-- Pointwise Beta–Binomial Bayes factorization on all of `ℝ` (both sides vanish outside `(0, 1)`). -/
theorem betaBinom_bayes_factorization_all {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) (p : ℝ) :
    betaPdf α β p * binomPmf n y p =
      betaBinomPmf n α β y * betaPdf (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ)) p := by
  by_cases hp : 0 < p ∧ p < 1
  · exact betaBinom_bayes_factorization hα hβ hy hp
  · unfold betaPdf ProbabilityTheory.betaPDFReal
    rw [ite_eq_right hp, ite_eq_right hp, zero_mul, mul_zero]

private lemma integral_Ioo_betaPdf_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ p in Ioo (0 : ℝ) 1, betaPdf α β p = 1 := by
  have hlin : ∫⁻ p in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDF α β p = 1 := by
    have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
    rw [ProbabilityTheory.lintegral_betaPDF] at h1
    rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun p ⟨hp0, hp1⟩ => ProbabilityTheory.betaPDF_of_pos_lt_one hp0 hp1)]
    exact h1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] betaPdf α β :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun p ⟨hp0, hp1⟩ =>
      (ProbabilityTheory.betaPDFReal_pos hp0 hp1 hα hβ).le
  have hmeas : AEStronglyMeasurable (betaPdf α β) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (ProbabilityTheory.measurable_betaPDFReal α β).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  change (∫⁻ p in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDF α β p).toReal = 1
  rw [hlin, ENNReal.toReal_one]

/-- Exact Beta–Binomial marginalization integral over `(0, 1)`. -/
theorem betaBinom_integral_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) :
    ∫ p in Ioo (0 : ℝ) 1, betaPdf α β p * binomPmf n y p = betaBinomPmf n α β y := by
  rw [setIntegral_congr_fun measurableSet_Ioo
    (fun p hp => betaBinom_bayes_factorization hα hβ hy hp),
    integral_const_mul,
    integral_Ioo_betaPdf_eq_one (by positivity) (by positivity), mul_one]

/-- Exact Beta–Binomial marginalization as an `ℝ≥0∞` Lebesgue integral over `ℝ`. -/
theorem betaBinom_lintegral_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n y : ℕ} (hy : y ≤ n) :
    ∫⁻ p : ℝ, ENNReal.ofReal (betaPdf α β p * binomPmf n y p) =
      ENNReal.ofReal (betaBinomPmf n α β y) := by
  have hfac : ∀ p : ℝ, ENNReal.ofReal (betaPdf α β p * binomPmf n y p) =
      ENNReal.ofReal (betaBinomPmf n α β y) *
        ProbabilityTheory.betaPDF (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ)) p := fun p => by
    rw [betaBinom_bayes_factorization_all hα hβ hy p,
      ENNReal.ofReal_mul (betaBinomPmf_nonneg n y hα hβ)]
    rfl
  have hmeas_post :
      Measurable (ProbabilityTheory.betaPDF (α + (y : ℝ)) (β + ((n - y : ℕ) : ℝ))) :=
    (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  simp_rw [hfac]
  rw [lintegral_const_mul _ hmeas_post,
    ProbabilityTheory.lintegral_betaPDF_eq_one (by positivity) (by positivity), mul_one]

/-- Plated `G`-group Beta–Binomial pointwise Bayes factorization. -/
theorem betaBinom_plate_factorization {G : ℕ} {α β : Fin G → ℝ}
    (hα : ∀ g, 0 < α g) (hβ : ∀ g, 0 < β g)
    {n y : Fin G → ℕ} (hy : ∀ g, y g ≤ n g) (p : Fin G → ℝ) :
    (∏ g : Fin G, betaPdf (α g) (β g) (p g) * binomPmf (n g) (y g) (p g)) =
      (∏ g : Fin G, betaBinomPmf (n g) (α g) (β g) (y g)) *
        (∏ g : Fin G, betaPdf (α g + (y g : ℝ)) (β g + ((n g - y g : ℕ) : ℝ)) (p g)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => betaBinom_bayes_factorization_all (hα g) (hβ g) (hy g) (p g)

/-- Plated `G`-group Beta–Binomial marginalization `lintegral` over `Fin G → ℝ`. -/
theorem betaBinom_plate_lintegral_eq {G : ℕ} {α β : Fin G → ℝ}
    (hα : ∀ g, 0 < α g) (hβ : ∀ g, 0 < β g)
    {n y : Fin G → ℕ} (hy : ∀ g, y g ≤ n g) :
    ∫⁻ p : Fin G → ℝ,
        (∏ g : Fin G, ENNReal.ofReal (betaPdf (α g) (β g) (p g) * binomPmf (n g) (y g) (p g)))
        ∂(Measure.pi fun _ : Fin G => (volume : Measure ℝ)) =
      ENNReal.ofReal (∏ g : Fin G, betaBinomPmf (n g) (α g) (β g) (y g)) := by
  have hmeas : ∀ g : Fin G,
      Measurable (fun x : ℝ => ENNReal.ofReal (betaPdf (α g) (β g) x * binomPmf (n g) (y g) x)) :=
    fun g => ((ProbabilityTheory.measurable_betaPDFReal (α g) (β g)).mul
      (by unfold binomPmf; fun_prop)).ennreal_ofReal
  rw [lintegral_pi_fin_prod _ _ hmeas]
  simp_rw [fun g => betaBinom_lintegral_eq (hα g) (hβ g) (hy g)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun g _ => betaBinomPmf_nonneg (n g) (y g) (hα g) (hβ g))]

private lemma measurable_betaPDF_joint {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) :
    Measurable (Function.uncurry fun (θ : Θ) (p : ℝ) => ProbabilityTheory.betaPDF (α θ) (β θ) p) := by
  have hreal : Measurable (fun x : Θ × ℝ => ProbabilityTheory.betaPDFReal (α x.1) (β x.1) x.2) := by
    unfold ProbabilityTheory.betaPDFReal ProbabilityTheory.beta
    have hset : MeasurableSet {x : Θ × ℝ | 0 < x.2 ∧ x.2 < 1} :=
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).preimage measurable_snd
    refine Measurable.ite hset ?_ measurable_const
    have hGa : Measurable (fun x : Θ × ℝ => Real.Gamma (α x.1)) :=
      measurable_real_Gamma.comp (hα.comp measurable_fst)
    have hGb : Measurable (fun x : Θ × ℝ => Real.Gamma (β x.1)) :=
      measurable_real_Gamma.comp (hβ.comp measurable_fst)
    have hGab : Measurable (fun x : Θ × ℝ => Real.Gamma (α x.1 + β x.1)) :=
      measurable_real_Gamma.comp ((hα.comp measurable_fst).add (hβ.comp measurable_fst))
    have hpx : Measurable (fun x : Θ × ℝ => x.2 ^ (α x.1 - 1)) :=
      measurable_snd.pow ((hα.comp measurable_fst).sub measurable_const)
    have h1mx : Measurable (fun x : Θ × ℝ => (1 - x.2) ^ (β x.1 - 1)) :=
      (measurable_const.sub measurable_snd).pow ((hβ.comp measurable_fst).sub measurable_const)
    exact ((measurable_const.div ((hGa.mul hGb).div hGab)).mul hpx).mul h1mx
  exact hreal.ennreal_ofReal

/-- Parametric 1D `Beta(α θ, β θ)` Markov kernel. -/
def betaMarkovKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (_hα : Measurable α) (_hβ : Measurable β) : Kernel Θ ℝ :=
  (Kernel.const Θ (volume : Measure ℝ)).withDensity
    (fun θ p => ProbabilityTheory.betaPDF (α θ) (β θ) p)

theorem betaMarkovKernel_apply {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) (θ : Θ) :
    betaMarkovKernel α β hα hβ θ = ProbabilityTheory.betaMeasure (α θ) (β θ) := by
  unfold betaMarkovKernel ProbabilityTheory.betaMeasure
  rw [Kernel.withDensity_apply _ (measurable_betaPDF_joint α β hα hβ)]
  rfl

theorem isMarkovKernel_betaMarkovKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ) :
    IsMarkovKernel (betaMarkovKernel α β hα hβ) := by
  refine ⟨fun θ => ?_⟩
  rw [betaMarkovKernel_apply]
  exact ProbabilityTheory.isProbabilityMeasureBeta (hαpos θ) (hβpos θ)

/-- Product `G`-group Beta Markov kernel on `Fin G → ℝ`. -/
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
      IsMarkovKernel (betaBlockKernel G α β hα hβ)
  | 0, _, _, _, _, _, _ => by
    change IsMarkovKernel (Kernel.deterministic (fun _ => Fin.elim0) measurable_const)
    infer_instance
  | G + 1, α, β, hα, hβ, hαpos, hβpos => by
    let k0 := betaMarkovKernel (α 0) (β 0) (hα 0) (hβ 0)
    let kRest := betaBlockKernel G (fun g => α g.succ) (fun g => β g.succ)
      (fun g => hα g.succ) (fun g => hβ g.succ)
    have : IsMarkovKernel k0 := isMarkovKernel_betaMarkovKernel (α 0) (β 0) (hα 0) (hβ 0)
      (hαpos 0) (hβpos 0)
    have : IsMarkovKernel kRest := isMarkovKernel_betaBlockKernel G
      (fun g => α g.succ) (fun g => β g.succ)
      (fun g => hα g.succ) (fun g => hβ g.succ)
      (fun g => hαpos g.succ) (fun g => hβpos g.succ)
    have : IsMarkovKernel (k0 ×ₖ kRest) := Kernel.IsMarkovKernel.prod k0 kRest
    exact Kernel.IsMarkovKernel.map (k0 ×ₖ kRest)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm.measurable

theorem betaBlockKernel_apply {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (α β : Fin G → Θ → ℝ)
      (hα : ∀ g, Measurable (α g)) (hβ : ∀ g, Measurable (β g))
      (_ : ∀ g θ, 0 < α g θ) (_ : ∀ g θ, 0 < β g θ) (θ : Θ),
      betaBlockKernel G α β hα hβ θ =
        Measure.pi (fun g => ProbabilityTheory.betaMeasure (α g θ) (β g θ))
  | 0, α, β, _, _, _, _, θ => by
    have : ∀ g : Fin 0, SigmaFinite (ProbabilityTheory.betaMeasure (α g θ) (β g θ)) :=
      fun g => Fin.elim0 g
    change Kernel.deterministic (fun _ : Θ => (Fin.elim0 : Fin 0 → ℝ)) measurable_const θ = _
    rw [Kernel.deterministic_apply]
    refine (Measure.pi_eq fun s _ => ?_).symm
    have hset : Set.univ.pi s = Set.univ := by
      ext f; simp only [Set.mem_pi, Set.mem_univ, forall_const, iff_true]; intro g; exact Fin.elim0 g
    rw [hset, measure_univ]; simp
  | G + 1, α, β, hα, hβ, hαpos, hβpos, θ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0
    let k0 := betaMarkovKernel (α 0) (β 0) (hα 0) (hβ 0)
    let kRest := betaBlockKernel G (fun g => α g.succ) (fun g => β g.succ)
      (fun g => hα g.succ) (fun g => hβ g.succ)
    have : IsMarkovKernel k0 := isMarkovKernel_betaMarkovKernel (α 0) (β 0) (hα 0) (hβ 0)
      (hαpos 0) (hβpos 0)
    have : IsMarkovKernel kRest := isMarkovKernel_betaBlockKernel G
      (fun g => α g.succ) (fun g => β g.succ)
      (fun g => hα g.succ) (fun g => hβ g.succ)
      (fun g => hαpos g.succ) (fun g => hβpos g.succ)
    have : ∀ g : Fin (G + 1),
        IsProbabilityMeasure (ProbabilityTheory.betaMeasure (α g θ) (β g θ)) :=
      fun g => ProbabilityTheory.isProbabilityMeasureBeta (hαpos g θ) (hβpos g θ)
    change ((k0 ×ₖ kRest).map e.symm) θ = _
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, betaMarkovKernel_apply,
      betaBlockKernel_apply G (fun g => α g.succ) (fun g => β g.succ)
        (fun g => hα g.succ) (fun g => hβ g.succ)
        (fun g => hαpos g.succ) (fun g => hβpos g.succ) θ]
    exact (measurePreserving_piFinSuccAbove
      (fun g : Fin (G + 1) => ProbabilityTheory.betaMeasure (α g θ) (β g θ)) 0).symm.map_eq

/-- Product of `withDensity` measures on `Fin G` equals `withDensity` of the product density
on `Measure.pi`. -/
private lemma pi_withDensity_eq_withDensity_prod {G : ℕ}
    (μ : Fin G → Measure ℝ) [∀ g, SigmaFinite (μ g)]
    (f : Fin G → ℝ → ℝ≥0∞) (hf : ∀ g, Measurable (f g))
    (hsf : ∀ g, SigmaFinite ((μ g).withDensity (f g))) :
    Measure.pi (fun g => (μ g).withDensity (f g)) =
      (Measure.pi μ).withDensity (fun x => ∏ g : Fin G, f g (x g)) := by
  refine @Measure.pi_eq (Fin G) (fun _ => ℝ) _ _ (fun g => (μ g).withDensity (f g)) hsf
    ((Measure.pi μ).withDensity (fun x => ∏ g : Fin G, f g (x g))) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin G → ℝ,
      (Set.univ.pi s).indicator (fun x => ∏ g : Fin G, f g (x g)) x =
        ∏ g : Fin G, (s g).indicator (f g) (x g) := fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun g _ => ?_
      rw [Set.indicator_of_mem (hx g (Set.mem_univ g))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
      rcases hx with ⟨g₀, hg₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ g₀) (Set.indicator_of_notMem hg₀ _)).symm
  simp_rw [hind]
  rw [lintegral_pi_fin_prod μ _ (fun g => (hf g).indicator (hs g))]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [lintegral_indicator (hs g), withDensity_apply _ (hs g)]

/-- **Plated `G`-Group Beta–Binomial `FiberwiseSoundRewrite`:**
Eliminating `G` independent `p[g] | θ ~ Beta(α g θ, β g θ)` latent probabilities under
`y[g] | p[g] ~ Binomial(n g, p[g])` (`∀ g, y g ≤ n g`, `∀ g θ, 0 < α g θ ∧ 0 < β g θ`)
produces the exact `Beta-Binomial` marginal density on `Θ` and exact fiberwise posterior
redraw kernel `p[g] | θ, y ~ Beta(α g θ + y g, β g θ + (n g - y g))`. -/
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
  intro kPrior kPost lik marg
  have hα'pos : ∀ g θ, 0 < α g θ + (y g : ℝ) := fun g θ => by have := hαpos g θ; positivity
  have hβ'pos : ∀ g θ, 0 < β g θ + ((n g - y g : ℕ) : ℝ) := fun g θ => by
    have := hβpos g θ; positivity
  have : IsMarkovKernel kPrior :=
    isMarkovKernel_betaBlockKernel G α β hα hβ hαpos hβpos
  have : IsMarkovKernel kPost :=
    isMarkovKernel_betaBlockKernel G
      (fun g θ => α g θ + (y g : ℝ))
      (fun g θ => β g θ + ((n g - y g : ℕ) : ℝ))
      (fun g => (hα g).add measurable_const)
      (fun g => (hβ g).add measurable_const)
      hα'pos hβ'pos
  have hmarg_meas : Measurable marg := by
    unfold marg betaBinomPmf
    refine (Finset.measurable_prod Finset.univ fun g _ => ?_).ennreal_ofReal
    have h1 : Measurable (fun θ => Real.Gamma (α g θ + β g θ)) :=
      measurable_real_Gamma.comp ((hα g).add (hβ g))
    have h2 : Measurable (fun θ => Real.Gamma (α g θ)) := measurable_real_Gamma.comp (hα g)
    have h3 : Measurable (fun θ => Real.Gamma (β g θ)) := measurable_real_Gamma.comp (hβ g)
    have h4 : Measurable (fun θ => Real.Gamma (α g θ + (y g : ℝ))) :=
      measurable_real_Gamma.comp ((hα g).add measurable_const)
    have h5 : Measurable (fun θ => Real.Gamma (β g θ + ((n g - y g : ℕ) : ℝ))) :=
      measurable_real_Gamma.comp ((hβ g).add measurable_const)
    have h6 : Measurable (fun θ => Real.Gamma (α g θ + β g θ + (n g : ℝ))) :=
      measurable_real_Gamma.comp (((hα g).add (hβ g)).add measurable_const)
    exact (measurable_const.mul (h1.div (h2.mul h3))).mul ((h4.mul h5).div h6)
  have hlik_meas : Measurable lik := by
    unfold lik binomPmf
    refine Finset.measurable_prod Finset.univ fun g _ => ?_
    have hp : Measurable (fun x : Θ × (Fin G → ℝ) => x.2 g) :=
      (measurable_pi_apply g).comp measurable_snd
    exact ((measurable_const.mul (hp.pow_const _)).mul
      ((measurable_const.sub hp).pow_const _)).ennreal_ofReal
  refine ⟨⟨inferInstance, ?_⟩, isFiberwiseKernel_id_prod kPost⟩
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hmarg_meas ((Kernel.id ×ₖ kPost).measurable_coe hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hlik_meas.indicator hs)]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply]
  rw [Kernel.id_prod_apply' kPost θ hs]
  dsimp only [kPrior, kPost]
  rw [betaBlockKernel_apply G _ _ _ _ hα'pos hβ'pos θ,
    betaBlockKernel_apply G α β hα hβ hαpos hβpos θ]
  have hsfPrior : ∀ g, SigmaFinite (ProbabilityTheory.betaMeasure (α g θ) (β g θ)) := fun g =>
    have := ProbabilityTheory.isProbabilityMeasureBeta (hαpos g θ) (hβpos g θ); inferInstance
  have hsfPost : ∀ g, SigmaFinite (ProbabilityTheory.betaMeasure
      (α g θ + (y g : ℝ)) (β g θ + ((n g - y g : ℕ) : ℝ))) := fun g =>
    have := ProbabilityTheory.isProbabilityMeasureBeta (hα'pos g θ) (hβ'pos g θ); inferInstance
  have hpiPost :
      Measure.pi (fun g => ProbabilityTheory.betaMeasure
        (α g θ + (y g : ℝ)) (β g θ + ((n g - y g : ℕ) : ℝ))) =
      (Measure.pi fun _ : Fin G => (volume : Measure ℝ)).withDensity
        (fun p => ∏ g : Fin G,
          ProbabilityTheory.betaPDF (α g θ + (y g : ℝ)) (β g θ + ((n g - y g : ℕ) : ℝ)) (p g)) :=
    pi_withDensity_eq_withDensity_prod _ _
      (fun g => (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal) hsfPost
  have hpiPrior :
      Measure.pi (fun g => ProbabilityTheory.betaMeasure (α g θ) (β g θ)) =
      (Measure.pi fun _ : Fin G => (volume : Measure ℝ)).withDensity
        (fun p => ∏ g : Fin G, ProbabilityTheory.betaPDF (α g θ) (β g θ) (p g)) :=
    pi_withDensity_eq_withDensity_prod _ _
      (fun g => (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal) hsfPrior
  have hpre : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
  have hpost_dens_meas :
      Measurable (fun p : Fin G → ℝ => ∏ g : Fin G,
        ProbabilityTheory.betaPDF (α g θ + (y g : ℝ)) (β g θ + ((n g - y g : ℕ) : ℝ)) (p g)) :=
    Finset.measurable_prod Finset.univ fun g _ =>
      ((ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal).comp (measurable_pi_apply g)
  have hprior_dens_meas :
      Measurable (fun p : Fin G → ℝ => ∏ g : Fin G,
        ProbabilityTheory.betaPDF (α g θ) (β g θ) (p g)) :=
    Finset.measurable_prod Finset.univ fun g _ =>
      ((ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal).comp (measurable_pi_apply g)
  have hlik_θ : Measurable (fun p : Fin G → ℝ => s.indicator lik (θ, p)) :=
    (hlik_meas.indicator hs).comp measurable_prodMk_left
  rw [hpiPost, hpiPrior, withDensity_apply _ hpre, ← lintegral_indicator hpre,
    ← lintegral_const_mul _ (hpost_dens_meas.indicator hpre),
    lintegral_withDensity_eq_lintegral_mul _ hprior_dens_meas hlik_θ]
  refine lintegral_congr fun p => ?_
  by_cases hp : (θ, p) ∈ s
  · have hp' : p ∈ Prod.mk θ ⁻¹' s := hp
    simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hp', Pi.mul_apply, lik, marg]
    rw [ENNReal.ofReal_prod_of_nonneg
        (fun g _ => betaBinomPmf_nonneg (n g) (y g) (hαpos g θ) (hβpos g θ)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    change ENNReal.ofReal (betaBinomPmf (n g) (α g θ) (β g θ) (y g)) *
        ENNReal.ofReal (betaPdf (α g θ + (y g : ℝ)) (β g θ + ((n g - y g : ℕ) : ℝ)) (p g)) =
      ENNReal.ofReal (betaPdf (α g θ) (β g θ) (p g)) *
        ENNReal.ofReal (binomPmf (n g) (y g) (p g))
    rw [← ENNReal.ofReal_mul (betaBinomPmf_nonneg (n g) (y g) (hαpos g θ) (hβpos g θ))]
    by_cases hpg : 0 < p g ∧ p g < 1
    · have hbeta_nn : 0 ≤ betaPdf (α g θ) (β g θ) (p g) :=
        (ProbabilityTheory.betaPDFReal_pos hpg.1 hpg.2 (hαpos g θ) (hβpos g θ)).le
      rw [← ENNReal.ofReal_mul hbeta_nn,
        betaBinom_bayes_factorization (hαpos g θ) (hβpos g θ) (hy g) hpg]
    · unfold betaPdf ProbabilityTheory.betaPDFReal
      simp [hpg]
  · have hp' : p ∉ Prod.mk θ ⁻¹' s := hp
    simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']

/-! ### 1.2 Gamma–Poisson (`NegBin`) Conjugacy -/

/-- `Gamma(α, β)` (shape `α`, rate `β`) probability density on `ℝ`. -/
def gammaPdf (α β lam : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal α β lam

/-- `Poisson(E * lam)` probability mass function at count `y` with exposure `E`. -/
def poissonRatePmf (E : ℝ) (y : ℕ) (lam : ℝ) : ℝ :=
  (E * lam) ^ y * Real.exp (-(E * lam)) / (y.factorial : ℝ)

/-- Plated `k`-observation Poisson product likelihood `∏ i, Poisson(e i * lam)(ys i)`. -/
def poissonProdPmf {k : ℕ} (e : Fin k → ℝ) (ys : Fin k → ℕ) (lam : ℝ) : ℝ :=
  ∏ i : Fin k, poissonRatePmf (e i) (ys i) lam

/-- Exact Negative-Binomial marginal likelihood for `lam ~ Gamma(α, β)` and
`y | lam ~ Poisson(E * lam)`. -/
def negBinMarginal (α β E : ℝ) (y : ℕ) : ℝ :=
  (E ^ y / (y.factorial : ℝ)) * (β ^ α / Real.Gamma α) *
    (Real.Gamma (α + (y : ℝ)) / (β + E) ^ (α + (y : ℝ)))

/-- Exact Negative-Binomial marginal likelihood for `lam ~ Gamma(α, β)` and `k` independent
observations `ys i | lam ~ Poisson(e i * lam)`. -/
def negBinProdMarginal {k : ℕ} (α β : ℝ) (e : Fin k → ℝ) (ys : Fin k → ℕ) : ℝ :=
  (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) *
    (β ^ α / Real.Gamma α) *
    (Real.Gamma (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)) /
      (β + ∑ i : Fin k, e i) ^ (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)))

theorem negBinMarginal_nonneg {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E) (y : ℕ) :
    0 ≤ negBinMarginal α β E y := by
  unfold negBinMarginal
  have h1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h2 : 0 < Real.Gamma (α + (y : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < β + E := by linarith
  positivity

theorem negBinProdMarginal_nonneg {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) :
    0 ≤ negBinProdMarginal α β e ys := by
  unfold negBinProdMarginal
  have h1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h2 : 0 < Real.Gamma (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hsum_e : 0 ≤ ∑ i : Fin k, e i := Finset.sum_nonneg fun i _ => he i
  have h3 : 0 < β + ∑ i : Fin k, e i := by linarith
  have hprod : 0 ≤ ∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ) :=
    Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (he i) _) (by positivity)
  positivity

/-- Sufficient-statistic reduction of a plated `k`-observation Poisson product likelihood. -/
theorem poissonProdPmf_eq {k : ℕ} (e : Fin k → ℝ) (ys : Fin k → ℕ) (lam : ℝ) :
    poissonProdPmf e ys lam =
      (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) *
        lam ^ (∑ i : Fin k, ys i) *
        Real.exp (-((∑ i : Fin k, e i) * lam)) := by
  unfold poissonProdPmf poissonRatePmf
  have hrew : ∀ i : Fin k,
      (e i * lam) ^ (ys i) * Real.exp (-(e i * lam)) / ((ys i).factorial : ℝ) =
        ((e i) ^ (ys i) / ((ys i).factorial : ℝ)) * lam ^ (ys i) * Real.exp (-(e i * lam)) :=
    fun i => by rw [mul_pow]; ring
  simp_rw [hrew, Finset.prod_mul_distrib]
  rw [← Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]

/-- Exact Gamma–Poisson Bayes factorization for `lam > 0`. -/
theorem gammaPoisson_bayes_factorization {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E)
    (y : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    gammaPdf α β lam * poissonRatePmf E y lam =
      negBinMarginal α β E y * gammaPdf (α + (y : ℝ)) (β + E) lam := by
  have hβE : 0 < β + E := by linarith
  have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGay : Real.Gamma (α + (y : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (β + E) ^ (α + (y : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hβE _).ne'
  have hlam_pow : lam ^ (α - 1) * lam ^ y = lam ^ (α + (y : ℝ) - 1) := by
    rw [← Real.rpow_natCast lam y, ← Real.rpow_add hlam]
    congr 1; ring
  have hexp : Real.exp (-(β * lam)) * Real.exp (-(E * lam)) = Real.exp (-((β + E) * lam)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold gammaPdf poissonRatePmf negBinMarginal ProbabilityTheory.gammaPDFReal
  rw [ite_eq_left hlam.le, ite_eq_left hlam.le, mul_pow]
  calc
    β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam)) *
        (E ^ y * lam ^ y * Real.exp (-(E * lam)) / (y.factorial : ℝ))
        = (E ^ y / (y.factorial : ℝ)) * (β ^ α / Real.Gamma α) *
            (lam ^ (α - 1) * lam ^ y) * (Real.exp (-(β * lam)) * Real.exp (-(E * lam))) := by
          ring
    _ = (E ^ y / (y.factorial : ℝ)) * (β ^ α / Real.Gamma α) *
          lam ^ (α + (y : ℝ) - 1) * Real.exp (-((β + E) * lam)) := by
          rw [hlam_pow, hexp]
    _ = (E ^ y / (y.factorial : ℝ)) * (β ^ α / Real.Gamma α) *
          (Real.Gamma (α + (y : ℝ)) / (β + E) ^ (α + (y : ℝ))) *
          ((β + E) ^ (α + (y : ℝ)) / Real.Gamma (α + (y : ℝ)) *
            lam ^ (α + (y : ℝ) - 1) * Real.exp (-((β + E) * lam))) := by
          field_simp [hGa, hGay, hpow]

/-- Exact plated `k`-observation Gamma–Poisson Bayes factorization for `lam > 0`. -/
theorem gammaPoisson_prod_bayes_factorization {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    gammaPdf α β lam * poissonProdPmf e ys lam =
      negBinProdMarginal α β e ys *
        gammaPdf (α + ((∑ i : Fin k, ys i : ℕ) : ℝ)) (β + ∑ i : Fin k, e i) lam := by
  set S : ℕ := ∑ i : Fin k, ys i
  set E : ℝ := ∑ i : Fin k, e i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => he i
  have hβE : 0 < β + E := by linarith
  have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGaS : Real.Gamma (α + (S : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (β + E) ^ (α + (S : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hβE _).ne'
  have hlam_pow : lam ^ (α - 1) * lam ^ S = lam ^ (α + (S : ℝ) - 1) := by
    rw [← Real.rpow_natCast lam S, ← Real.rpow_add hlam]
    congr 1; ring
  have hexp : Real.exp (-(β * lam)) * Real.exp (-(E * lam)) = Real.exp (-((β + E) * lam)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [poissonProdPmf_eq]
  unfold gammaPdf negBinProdMarginal ProbabilityTheory.gammaPDFReal
  rw [ite_eq_left hlam.le, ite_eq_left hlam.le]
  calc
    β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam)) *
        ((∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) * lam ^ S * Real.exp (-(E * lam)))
        = (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) * (β ^ α / Real.Gamma α) *
            (lam ^ (α - 1) * lam ^ S) * (Real.exp (-(β * lam)) * Real.exp (-(E * lam))) := by
          ring
    _ = (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) * (β ^ α / Real.Gamma α) *
          lam ^ (α + (S : ℝ) - 1) * Real.exp (-((β + E) * lam)) := by
          rw [hlam_pow, hexp]
    _ = (∏ i : Fin k, (e i) ^ (ys i) / ((ys i).factorial : ℝ)) * (β ^ α / Real.Gamma α) *
          (Real.Gamma (α + (S : ℝ)) / (β + E) ^ (α + (S : ℝ))) *
          ((β + E) ^ (α + (S : ℝ)) / Real.Gamma (α + (S : ℝ)) *
            lam ^ (α + (S : ℝ) - 1) * Real.exp (-((β + E) * lam))) := by
          field_simp [hGa, hGaS, hpow]

private lemma integral_Ioi_gammaPdf_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ lam in Ioi (0 : ℝ), gammaPdf α β lam = 1 := by
  have hlin_zero : ∫⁻ lam in Iic (0 : ℝ), ProbabilityTheory.gammaPDF α β lam = 0 := by
    have hIio : ∫⁻ lam in Iio (0 : ℝ), ProbabilityTheory.gammaPDF α β lam = 0 :=
      ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
    have hae : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
    rw [← Measure.restrict_congr_set hae, hIio]
  have hlin_Ioi : ∫⁻ lam in Ioi (0 : ℝ), ProbabilityTheory.gammaPDF α β lam = 1 := by
    have h1 := ProbabilityTheory.lintegral_gammaPDF_eq_one hα hβ
    rw [← lintegral_add_compl _ measurableSet_Iic, hlin_zero, zero_add, compl_Iic] at h1
    exact h1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] gammaPdf α β :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x _ =>
      ProbabilityTheory.gammaPDFReal_nonneg hα hβ x
  have hmeas : AEStronglyMeasurable (gammaPdf α β) (volume.restrict (Ioi (0 : ℝ))) :=
    (ProbabilityTheory.measurable_gammaPDFReal α β).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  change (∫⁻ lam in Ioi (0 : ℝ), ProbabilityTheory.gammaPDF α β lam).toReal = 1
  rw [hlin_Ioi, ENNReal.toReal_one]

/-- Exact Gamma–Poisson marginalization integral over `(0, ∞)` (single observation with exposure `E ≥ 0`). -/
theorem gammaPoisson_integral_eq {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 ≤ E) (y : ℕ) :
    ∫ lam in Ioi (0 : ℝ), gammaPdf α β lam * poissonRatePmf E y lam = negBinMarginal α β E y := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun lam hlam => gammaPoisson_bayes_factorization hα hβ hE y hlam),
    integral_const_mul,
    integral_Ioi_gammaPdf_eq_one (by positivity) (by linarith), mul_one]

/-- Exact plated `k`-observation Gamma–Poisson marginalization integral over `(0, ∞)`. -/
theorem gammaPoisson_prod_integral_eq {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {e : Fin k → ℝ} (he : ∀ i, 0 ≤ e i) (ys : Fin k → ℕ) :
    ∫ lam in Ioi (0 : ℝ), gammaPdf α β lam * poissonProdPmf e ys lam =
      negBinProdMarginal α β e ys := by
  have hsum_e : 0 ≤ ∑ i : Fin k, e i := Finset.sum_nonneg fun i _ => he i
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun lam hlam => gammaPoisson_prod_bayes_factorization hα hβ he ys hlam),
    integral_const_mul,
    integral_Ioi_gammaPdf_eq_one (by positivity) (by linarith), mul_one]

private lemma measurable_gammaPDF_joint {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) :
    Measurable (Function.uncurry fun (θ : Θ) (lam : ℝ) =>
      ProbabilityTheory.gammaPDF (α θ) (β θ) lam) := by
  have hreal : Measurable (fun x : Θ × ℝ => ProbabilityTheory.gammaPDFReal (α x.1) (β x.1) x.2) := by
    unfold ProbabilityTheory.gammaPDFReal
    have hset : MeasurableSet {x : Θ × ℝ | 0 ≤ x.2} :=
      (measurableSet_Ici (a := (0 : ℝ))).preimage measurable_snd
    refine Measurable.ite hset ?_ measurable_const
    have hba : Measurable (fun x : Θ × ℝ => (β x.1) ^ (α x.1)) :=
      (hβ.comp measurable_fst).pow (hα.comp measurable_fst)
    have hGa : Measurable (fun x : Θ × ℝ => Real.Gamma (α x.1)) :=
      measurable_real_Gamma.comp (hα.comp measurable_fst)
    have hxa : Measurable (fun x : Θ × ℝ => x.2 ^ (α x.1 - 1)) :=
      measurable_snd.pow ((hα.comp measurable_fst).sub measurable_const)
    have hexp : Measurable (fun x : Θ × ℝ => Real.exp (-(β x.1 * x.2))) :=
      Real.measurable_exp.comp (((hβ.comp measurable_fst).mul measurable_snd).neg)
    exact ((hba.div hGa).mul hxa).mul hexp
  exact hreal.ennreal_ofReal

/-- Parametric 1D `Gamma(α θ, β θ)` Markov kernel. -/
def gammaKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (_hα : Measurable α) (_hβ : Measurable β) : Kernel Θ ℝ :=
  (Kernel.const Θ (volume : Measure ℝ)).withDensity
    (fun θ lam => ProbabilityTheory.gammaPDF (α θ) (β θ) lam)

theorem gammaKernel_apply {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β) (θ : Θ) :
    gammaKernel α β hα hβ θ = ProbabilityTheory.gammaMeasure (α θ) (β θ) := by
  unfold gammaKernel ProbabilityTheory.gammaMeasure
  rw [Kernel.withDensity_apply _ (measurable_gammaPDF_joint α β hα hβ)]
  rfl

theorem isMarkovKernel_gammaKernel {Θ : Type*} [MeasurableSpace Θ]
    (α β : Θ → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαpos : ∀ θ, 0 < α θ) (hβpos : ∀ θ, 0 < β θ) :
    IsMarkovKernel (gammaKernel α β hα hβ) := by
  refine ⟨fun θ => ?_⟩
  rw [gammaKernel_apply]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (hαpos θ) (hβpos θ)

/-- **Plated `k`-Observation Gamma–Poisson `FiberwiseSoundRewrite`:**
Eliminating `lam | θ ~ Gamma(α θ, β θ)` under `k` independent observations
`ys i | lam ~ Poisson(e i * lam)` (`∀ i, 0 ≤ e i`) produces the exact Negative-Multinomial
joint marginal density on `Θ` (with Negative-Binomial marginal for the aggregate count
`∑ i, ys i`) and exact fiberwise redraw kernel
`lam | θ, ys ~ Gamma(α θ + ∑ i, ys i, β θ + ∑ i, e i)`. -/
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
  intro kPrior kPost lik marg
  have hsum_e : 0 ≤ ∑ i : Fin k, e i := Finset.sum_nonneg fun i _ => he i
  have hα'pos : ∀ θ, 0 < α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ) := fun θ => by
    have := hαpos θ; positivity
  have hβ'pos : ∀ θ, 0 < β θ + ∑ i : Fin k, e i := fun θ => by
    have := hβpos θ; linarith
  have : IsMarkovKernel kPrior := isMarkovKernel_gammaKernel α β hα hβ hαpos hβpos
  have : IsMarkovKernel kPost := isMarkovKernel_gammaKernel _ _
    (hα.add measurable_const) (hβ.add measurable_const) hα'pos hβ'pos
  have hmarg_meas : Measurable marg := by
    unfold marg negBinProdMarginal
    have h1 : Measurable (fun θ => (β θ) ^ (α θ)) := hβ.pow hα
    have h2 : Measurable (fun θ => Real.Gamma (α θ)) := measurable_real_Gamma.comp hα
    have h3 : Measurable (fun θ => Real.Gamma (α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ))) :=
      measurable_real_Gamma.comp (hα.add measurable_const)
    have h4 : Measurable (fun θ => (β θ + ∑ i : Fin k, e i) ^ (α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ))) :=
      (hβ.add measurable_const).pow (hα.add measurable_const)
    exact ((measurable_const.mul (h1.div h2)).mul (h3.div h4)).ennreal_ofReal
  have hlik_meas : Measurable lik := by
    unfold lik poissonProdPmf poissonRatePmf
    refine (Finset.measurable_prod Finset.univ fun i _ => ?_).ennreal_ofReal
    have hm : Measurable (fun x : Θ × ℝ => e i * x.2) := measurable_const.mul measurable_snd
    exact ((hm.pow_const _).mul (Real.measurable_exp.comp hm.neg)).div measurable_const
  refine ⟨⟨inferInstance, ?_⟩, isFiberwiseKernel_id_prod kPost⟩
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hmarg_meas ((Kernel.id ×ₖ kPost).measurable_coe hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hlik_meas.indicator hs)]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply]
  rw [Kernel.id_prod_apply' kPost θ hs]
  dsimp only [kPrior, kPost]
  rw [gammaKernel_apply, gammaKernel_apply]
  unfold ProbabilityTheory.gammaMeasure
  have hpre : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
  have hmeas_gPost : Measurable
      (ProbabilityTheory.gammaPDF (α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ)) (β θ + ∑ i : Fin k, e i)) :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  have hmeas_gPrior : Measurable (ProbabilityTheory.gammaPDF (α θ) (β θ)) :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  have hlik_θ : Measurable (fun b : ℝ => s.indicator lik (θ, b)) :=
    (hlik_meas.indicator hs).comp measurable_prodMk_left
  rw [withDensity_apply _ hpre, ← lintegral_indicator hpre,
    ← lintegral_const_mul _ (hmeas_gPost.indicator hpre),
    lintegral_withDensity_eq_lintegral_mul _ hmeas_gPrior hlik_θ]
  refine lintegral_congr_ae ?_
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with lam hlam_ne
  by_cases hp : (θ, lam) ∈ s
  · have hp' : lam ∈ Prod.mk θ ⁻¹' s := hp
    simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hp', Pi.mul_apply, lik, marg]
    rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
    · simp only [ProbabilityTheory.gammaPDF_of_neg hneg, mul_zero, zero_mul]
    · change ENNReal.ofReal (negBinProdMarginal (α θ) (β θ) e ys) *
          ENNReal.ofReal (gammaPdf (α θ + ((∑ i : Fin k, ys i : ℕ) : ℝ)) (β θ + ∑ i : Fin k, e i) lam) =
        ENNReal.ofReal (gammaPdf (α θ) (β θ) lam) * ENNReal.ofReal (poissonProdPmf e ys lam)
      have hgnn : 0 ≤ gammaPdf (α θ) (β θ) lam :=
        ProbabilityTheory.gammaPDFReal_nonneg (hαpos θ) (hβpos θ) lam
      rw [← ENNReal.ofReal_mul (negBinProdMarginal_nonneg (hαpos θ) (hβpos θ) he ys),
        ← ENNReal.ofReal_mul hgnn,
        gammaPoisson_prod_bayes_factorization (hαpos θ) (hβpos θ) he ys hpos]
  · have hp' : lam ∉ Prod.mk θ ⁻¹' s := hp
    simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']

/-- Single-observation Gamma–Poisson `FiberwiseSoundRewrite` (specialization of
`gammaPoisson_prod_fiberwise_sound` to `k = 1`). -/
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
  have h := gammaPoisson_prod_fiberwise_sound μΘ α β hα hβ hαpos hβpos
    (fun _ : Fin 1 => E) (fun _ => hE) (fun _ : Fin 1 => y)
  simpa only [poissonProdPmf, negBinProdMarginal, negBinMarginal,
    Fin.sum_univ_one, Fin.prod_univ_one] using h

/-! ### 1.3 Dirichlet–Multinomial (`K` categories) Conjugacy -/

/-- Unnormalized `Dirichlet(α)` kernel `∏ k, (p k)^(α k - 1)`. -/
def dirichletUnnorm {K : ℕ} (α p : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, (p k) ^ (α k - 1)

/-- Multivariate Beta normalizing constant `B(α) = (∏ k, Γ(α k)) / Γ(∑ k, α k)`. -/
def dirichletNorm {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  (∏ k : Fin K, Real.Gamma (α k)) / Real.Gamma (∑ k : Fin K, α k)

/-- Multinomial combinatorial coefficient `(∑ k, y k)! / ∏ k, (y k)!`. -/
def multinomCoeff {K : ℕ} (y : Fin K → ℕ) : ℝ :=
  ((∑ k : Fin K, y k).factorial : ℝ) / ∏ k : Fin K, ((y k).factorial : ℝ)

/-- Multinomial probability mass function `multinomCoeff y * ∏ k, (p k)^(y k)`. -/
def multinomPmf {K : ℕ} (y : Fin K → ℕ) (p : Fin K → ℝ) : ℝ :=
  multinomCoeff y * ∏ k : Fin K, (p k) ^ (y k)

/-- Exact Dirichlet–Multinomial marginal PMF `multinomCoeff y * B(α + y) / B(α)`. -/
def dirichletMultinomRatio {K : ℕ} (α : Fin K → ℝ) (y : Fin K → ℕ) : ℝ :=
  multinomCoeff y * (dirichletNorm (fun k => α k + (y k : ℝ)) / dirichletNorm α)

theorem dirichletNorm_pos {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    0 < dirichletNorm α := by
  unfold dirichletNorm
  have hsum : 0 < ∑ k : Fin K, α k :=
    Finset.sum_pos (fun k _ => hα k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact div_pos (Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (hα k))
    (Real.Gamma_pos_of_pos hsum)

/-- Exact multivariate-Beta normalizing-constant ratio identity matching the standard
Dirichlet–Multinomial marginal PMF formula. -/
theorem dirichletNorm_ratio_eq {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (y : Fin K → ℕ) :
    dirichletNorm (fun k => α k + (y k : ℝ)) / dirichletNorm α =
      (Real.Gamma (∑ k : Fin K, α k) /
          Real.Gamma ((∑ k : Fin K, α k) + ((∑ k : Fin K, y k : ℕ) : ℝ))) *
        (∏ k : Fin K, Real.Gamma (α k + (y k : ℝ)) / Real.Gamma (α k)) := by
  have hsum : (∑ k : Fin K, (α k + (y k : ℝ))) =
      (∑ k : Fin K, α k) + ((∑ k : Fin K, y k : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Nat.cast_sum]
  have hsum_pos : 0 < ∑ k : Fin K, α k :=
    Finset.sum_pos (fun k _ => hα k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hGsum : Real.Gamma (∑ k : Fin K, α k) ≠ 0 := (Real.Gamma_pos_of_pos hsum_pos).ne'
  have hGsumY : Real.Gamma ((∑ k : Fin K, α k) + ((∑ k : Fin K, y k : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGprod : (∏ k : Fin K, Real.Gamma (α k)) ≠ 0 :=
    (Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (hα k)).ne'
  unfold dirichletNorm
  rw [hsum, Finset.prod_div_distrib]
  field_simp [hGsum, hGsumY, hGprod]

/-- Unnormalized Dirichlet–Multinomial product identity on the positive orthant
(and in particular on the open simplex `{p | (∀ k, 0 < p k) ∧ ∑ k, p k = 1}`). -/
theorem dirichletMultinom_unnorm_factorization {K : ℕ} (α : Fin K → ℝ) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    dirichletUnnorm α p * multinomPmf y p =
      multinomCoeff y * dirichletUnnorm (fun k => α k + (y k : ℝ)) p := by
  unfold dirichletUnnorm multinomPmf
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.rpow_natCast (p k) (y k), ← Real.rpow_add (hp k)]
  congr 1
  ring

/-- Exact normalized Dirichlet–Multinomial Bayes factorization on the positive orthant
(including the open simplex `{p | (∀ k, 0 < p k) ∧ ∑ k, p k = 1}`). -/
theorem dirichletMultinom_bayes_factorization {K : ℕ} (hK : 0 < K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    (dirichletUnnorm α p / dirichletNorm α) * multinomPmf y p =
      dirichletMultinomRatio α y *
        (dirichletUnnorm (fun k => α k + (y k : ℝ)) p /
          dirichletNorm (fun k => α k + (y k : ℝ))) := by
  have hBα : dirichletNorm α ≠ 0 := (dirichletNorm_pos hK hα).ne'
  have hBαy : dirichletNorm (fun k => α k + (y k : ℝ)) ≠ 0 :=
    (dirichletNorm_pos hK fun k => by have := hα k; positivity).ne'
  unfold dirichletMultinomRatio
  calc
    (dirichletUnnorm α p / dirichletNorm α) * multinomPmf y p
        = (dirichletUnnorm α p * multinomPmf y p) / dirichletNorm α := by ring
    _ = (multinomCoeff y * dirichletUnnorm (fun k => α k + (y k : ℝ)) p) / dirichletNorm α := by
          rw [dirichletMultinom_unnorm_factorization α y hp]
    _ = multinomCoeff y * (dirichletNorm (fun k => α k + (y k : ℝ)) / dirichletNorm α) *
          (dirichletUnnorm (fun k => α k + (y k : ℝ)) p /
            dirichletNorm (fun k => α k + (y k : ℝ))) := by
          field_simp [hBα, hBαy]

/-- Exact log-density Dirichlet–Multinomial Bayes factorization on the open simplex
`{p | (∀ k, 0 < p k) ∧ ∑ k, p k = 1}`. -/
theorem dirichletMultinom_logDensity_factorization {K : ℕ} (hK : 0 < K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (y : Fin K → ℕ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (_hsimp : ∑ k : Fin K, p k = 1) :
    Real.log (dirichletUnnorm α p / dirichletNorm α) + Real.log (multinomPmf y p) =
      Real.log (dirichletMultinomRatio α y) +
        Real.log (dirichletUnnorm (fun k => α k + (y k : ℝ)) p /
          dirichletNorm (fun k => α k + (y k : ℝ))) := by
  have hU1 : 0 < dirichletUnnorm α p :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hp k) _
  have hU2 : 0 < dirichletUnnorm (fun k => α k + (y k : ℝ)) p :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hp k) _
  have hB1 : 0 < dirichletNorm α := dirichletNorm_pos hK hα
  have hB2 : 0 < dirichletNorm (fun k => α k + (y k : ℝ)) :=
    dirichletNorm_pos hK fun k => by have := hα k; positivity
  have hC : 0 < multinomCoeff y := by
    unfold multinomCoeff
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hM : 0 < multinomPmf y p :=
    mul_pos hC (Finset.prod_pos fun k _ => pow_pos (hp k) _)
  have hR : 0 < dirichletMultinomRatio α y := mul_pos hC (div_pos hB2 hB1)
  rw [← Real.log_mul (div_pos hU1 hB1).ne' hM.ne',
    ← Real.log_mul hR.ne' (div_pos hU2 hB2).ne',
    dirichletMultinom_bayes_factorization hK hα y hp]

/-! ## Section 2: Automatic Thin-QR Orthogonalization (`X = Q * R`) -/

/-- Exact linear-predictor invariance under thin-QR reparameterization `X = Q * R`:
`X *ᵥ (R⁻¹ *ᵥ θ) = Q *ᵥ θ` whenever `R.det ≠ 0`. -/
theorem thinQR_linearPredictor_eq {N P : ℕ}
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0) (θ : Fin P → ℝ) :
    X *ᵥ (R⁻¹ *ᵥ θ) = Q *ᵥ θ := by
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  rw [hQR, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hu, Matrix.mul_one]

/-- Exact Stan scaled-QR identity: for `N ≥ 2` and `c = √(N - 1) > 0`, setting
`Q_ast = c • Q` and `R_ast = c⁻¹ • R` preserves `Q_ast * R_ast = X` with
`det R_ast = (c ^ P)⁻¹ * det R ≠ 0`. -/
theorem stanScaledQR_eq {N P : ℕ} (hN : 2 ≤ N)
    (X Q : Matrix (Fin N) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ)
    (hQR : X = Q * R) (hR : R.det ≠ 0) :
    let c : ℝ := Real.sqrt ((N : ℝ) - 1)
    let Q_ast : Matrix (Fin N) (Fin P) ℝ := c • Q
    let R_ast : Matrix (Fin P) (Fin P) ℝ := c⁻¹ • R
    0 < c ∧ Q_ast * R_ast = X ∧ R_ast.det = (c ^ P)⁻¹ * R.det ∧ R_ast.det ≠ 0 := by
  intro c Q_ast R_ast
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc : 0 < c := Real.sqrt_pos.mpr hNm1
  have hprod : Q_ast * R_ast = X := by
    simp only [Q_ast, R_ast, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul, hQR]
  have hdet : R_ast.det = (c ^ P)⁻¹ * R.det := by
    simp only [R_ast, Matrix.det_smul, Fintype.card_fin, inv_pow]
  have hdet_ne : R_ast.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero P hc.ne')) hR
  exact ⟨hc, hprod, hdet, hdet_ne⟩

/-- Determinant of an upper-triangular `P × P` real matrix equals the product of its diagonal. -/
theorem upperTriangular_det_eq_prod {P : ℕ} (R : Matrix (Fin P) (Fin P) ℝ)
    (hup : ∀ i j : Fin P, j < i → R i j = 0) :
    R.det = ∏ i : Fin P, R i i := by
  have hlow : ∀ i j : Fin P, i < j → Rᵀ i j = 0 := fun i j hij => hup j i hij
  rw [← Matrix.det_transpose, lower_triangular_det_eq_prod Rᵀ hlow]
  rfl

/-- For an upper-triangular `P × P` matrix `R` with nonzero diagonal, `R.det ≠ 0` and
`log |det (R⁻¹)| = -∑ i, log |R i i|`. -/
theorem upperTriangular_inv_log_abs_det {P : ℕ} (R : Matrix (Fin P) (Fin P) ℝ)
    (hup : ∀ i j : Fin P, j < i → R i j = 0)
    (hdiag : ∀ i : Fin P, R i i ≠ 0) :
    R.det ≠ 0 ∧ Real.log |R⁻¹.det| = -∑ i : Fin P, Real.log |R i i| := by
  have hdet : R.det = ∏ i : Fin P, R i i := upperTriangular_det_eq_prod R hup
  have hdet_ne : R.det ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  refine ⟨hdet_ne, ?_⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, Real.log_inv, hdet,
    Finset.abs_prod, Real.log_prod fun i _ => abs_ne_zero.mpr (hdiag i)]

/-- Exact measure-preserving change of variables under thin-QR reparameterization `β = R⁻¹ *ᵥ θ`:
pushing forward `(volume.withDensity (fun θ => pβ (R⁻¹ *ᵥ θ) * lik (Q *ᵥ θ) * |det R|⁻¹))`
along `θ ↦ R⁻¹ *ᵥ θ` recovers `volume.withDensity (fun β => pβ β * lik (X *ᵥ β))`. -/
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
  let fLin : (Fin P → ℝ) →ₗ[ℝ] (Fin P → ℝ) := Matrix.mulVecLin R⁻¹
  have hfLin_det : LinearMap.det fLin = R.det⁻¹ := by
    dsimp only [fLin]
    rw [Matrix.det_mulVecLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hfLin_ne : LinearMap.det fLin ≠ 0 := by
    rw [hfLin_det]
    exact inv_ne_zero hR
  have hf_meas : Measurable (fun θ : Fin P → ℝ => R⁻¹ *ᵥ θ) :=
    (LinearMap.continuous_of_finiteDimensional fLin).measurable
  have hX_meas : Measurable (fun β : Fin P → ℝ => X *ᵥ β) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin X)).measurable
  have hmap_vol :
      (volume : Measure (Fin P → ℝ)).map (fun θ => R⁻¹ *ᵥ θ) =
        ENNReal.ofReal |R.det| • (volume : Measure (Fin P → ℝ)) := by
    have h := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hfLin_ne
      (volume : Measure (Fin P → ℝ))
    rw [hfLin_det, inv_inv] at h
    exact h
  ext s hs
  rw [Measure.map_apply hf_meas hs,
    withDensity_apply _ (hf_meas hs), ← lintegral_indicator (hf_meas hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hind_eq : ∀ θ : Fin P → ℝ,
      ((fun θ => R⁻¹ *ᵥ θ) ⁻¹' s).indicator
          (fun θ => pβ (R⁻¹ *ᵥ θ) * lik (Q *ᵥ θ) * ENNReal.ofReal |R.det|⁻¹) θ =
        (s.indicator (fun β => pβ β * lik (X *ᵥ β) * ENNReal.ofReal |R.det|⁻¹))
          (R⁻¹ *ᵥ θ) := fun θ => by
    by_cases hθ : R⁻¹ *ᵥ θ ∈ s
    · have hθ' : θ ∈ (fun θ => R⁻¹ *ᵥ θ) ⁻¹' s := hθ
      rw [Set.indicator_of_mem hθ', Set.indicator_of_mem hθ,
        thinQR_linearPredictor_eq X Q R hQR hR θ]
    · have hθ' : θ ∉ (fun θ => R⁻¹ *ᵥ θ) ⁻¹' s := hθ
      rw [Set.indicator_of_notMem hθ', Set.indicator_of_notMem hθ]
  simp_rw [hind_eq]
  have hg_meas : Measurable (s.indicator (fun β => pβ β * lik (X *ᵥ β) * ENNReal.ofReal |R.det|⁻¹)) :=
    ((hpβ.mul (hlik.comp hX_meas)).mul measurable_const).indicator hs
  rw [← lintegral_map hg_meas hf_meas, hmap_vol, lintegral_smul_measure]
  simp only [smul_eq_mul]
  have hcancel : ENNReal.ofReal |R.det| * ENNReal.ofReal |R.det|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hR),
      ENNReal.ofReal_one]
  rw [← lintegral_const_mul _ hg_meas]
  refine lintegral_congr fun β => ?_
  by_cases hβ : β ∈ s
  · simp only [Set.indicator_of_mem hβ]
    calc
      ENNReal.ofReal |R.det| * (pβ β * lik (X *ᵥ β) * ENNReal.ofReal |R.det|⁻¹)
          = (ENNReal.ofReal |R.det| * ENNReal.ofReal |R.det|⁻¹) * (pβ β * lik (X *ᵥ β)) := by ring
      _ = pβ β * lik (X *ᵥ β) := by rw [hcancel, one_mul]
  · simp [Set.indicator_of_notMem hβ]

/-- **`SoundRewrite` for Automatic Thin-QR Orthogonalization (`X = Q * R`):**
Reparameterizing `β = R⁻¹ *ᵥ θ` with density Jacobian `|det R|⁻¹` is an exact
`SoundRewrite` for any measurable prior `pβ` and any measurable likelihood `lik`. -/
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
        (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin R⁻¹)).measurable) :=
  SoundRewrite.ofDeterministic _ _
    (thinQR_changeOfVariables_map X Q R hQR hR pβ hpβ lik hlik)

/-! ## Section 3: Helmert Intercept-Mean Collapse & Data-Informed Partial Centering -/

/-! ### 3.1 Helmert Intercept-Mean Collapse -/

/-- Augmented `(G + 1) × (G + 1)` orthogonal Helmert matrix whose column `0` is the
constant unit vector `1 / √(G + 1)` and whose remaining `G` columns are
`BijectorsV010.helmertMatrix G`. -/
def helmertAug (G : ℕ) : Matrix (Fin (G + 1)) (Fin (G + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (1 / Real.sqrt ((G : ℝ) + 1)) (fun k => helmertMatrix G i k) j

theorem helmertAug_transpose_mul_self (G : ℕ) :
    (helmertAug G)ᵀ * helmertAug G = 1 := by
  have hH := helmertMatrix_orthonormal G
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · simp only [Matrix.transpose_apply, helmertAug, Matrix.of_apply, Fin.cases_zero, ↓reduceIte]
    have hpos : (0 : ℝ) < (G : ℝ) + 1 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    push_cast
    field_simp [hpos.ne']
  · have hne : (0 : Fin (G + 1)) ≠ b'.succ := (Fin.succ_ne_zero b').symm
    simp only [Matrix.transpose_apply, helmertAug, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      hne, ↓reduceIte, ← Finset.mul_sum, helmertMatrix_col_sum_zero, mul_zero]
  · simp only [Matrix.transpose_apply, helmertAug, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_ne_zero, ↓reduceIte, ← Finset.sum_mul, helmertMatrix_col_sum_zero, zero_mul]
  · simp only [Matrix.transpose_apply, helmertAug, Matrix.of_apply, Fin.cases_succ,
      Fin.succ_inj]
    have hEntry := congrFun (congrFun hH a') b'
    rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
    simpa only [Matrix.transpose_apply] using hEntry

theorem helmertAug_mul_transpose (G : ℕ) :
    helmertAug G * (helmertAug G)ᵀ = 1 :=
  mul_eq_one_comm.mp (helmertAug_transpose_mul_self G)

theorem helmertAug_abs_det (G : ℕ) :
    |(helmertAug G).det| = 1 := by
  have hsq : ((helmertAug G).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det (helmertAug_transpose_mul_self G)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]

/-- Action of `helmertAug G` on `Fin.cons (√(G + 1) * m) v` reproduces `m • 1 + H *ᵥ v`. -/
theorem helmertAug_mulVec_cons (G : ℕ) (m : ℝ) (v : Fin G → ℝ) :
    helmertAug G *ᵥ Fin.cons (Real.sqrt ((G : ℝ) + 1) * m) v =
      (fun _ => m) + helmertMatrix G *ᵥ v := by
  have hpos : (0 : ℝ) < (G : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt ((G : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  funext i
  change ∑ j : Fin (G + 1),
      helmertAug G i j * Fin.cons (α := fun _ => ℝ) (Real.sqrt ((G : ℝ) + 1) * m) v j =
    m + ∑ k : Fin G, helmertMatrix G i k * v k
  rw [Fin.sum_univ_succ]
  simp only [helmertAug, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  field_simp [hsqrt]

/-- Exact orthogonal sum-of-squares split:
`∑ i, (m + (helmertMatrix G *ᵥ v) i)^2 = (G + 1) * m^2 + ∑ j, (v j)^2`. -/
theorem helmert_intercept_sum_sq_split (G : ℕ) (m : ℝ) (v : Fin G → ℝ) :
    ∑ i : Fin (G + 1), (m + (helmertMatrix G *ᵥ v) i) ^ 2 =
      ((G : ℝ) + 1) * m ^ 2 + ∑ j : Fin G, (v j) ^ 2 := by
  have hcross : ∑ i : Fin (G + 1), m * (helmertMatrix G *ᵥ v) i = 0 := by
    rw [← Finset.mul_sum, helmertMatrix_mulVec_sum_zero, mul_zero]
  have hexp : ∀ i : Fin (G + 1),
      (m + (helmertMatrix G *ᵥ v) i) ^ 2 =
        m ^ 2 + 2 * (m * (helmertMatrix G *ᵥ v) i) + ((helmertMatrix G *ᵥ v) i) ^ 2 :=
    fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hcross, mul_zero, add_zero, helmertMatrix_isometry]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Any orthogonal `n × n` matrix `Q` (`Qᵀ * Q = 1`) preserves the isotropic Gaussian
product measure `N(0, σ² I_n)` (`σ > 0`). -/
theorem orthogonal_preserves_isoGaussian {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).map
        (fun x => Q *ᵥ x) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvσ_coe : (vσ : ℝ) = σ ^ 2 := rfl
  have hv_ne : vσ ≠ 0 := by
    intro h0
    have : (vσ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hvσ_coe] at this
    exact (sq_pos_of_pos hσ).ne' this
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have hQ_abs_det : |Q.det| = 1 := by
    rcases sq_eq_one_iff.mp hQ_det_sq with h1 | h1 <;> simp [h1]
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hQ_abs_det; exact zero_ne_one hQ_abs_det
  have hnorm : ∀ x : Fin n → ℝ, ∑ i : Fin n, ((Q *ᵥ x) i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    intro x
    have hdot : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
    simpa only [dotProduct, sq] using hdot
  have hpi :
      (Measure.pi fun _ : Fin n => gaussianReal 0 vσ) =
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
          (fun x => ∏ i : Fin n, gaussianPDF 0 vσ (x i)) := by
    have h1 : (fun _ : Fin n => gaussianReal 0 vσ) =
        fun _ : Fin n => (volume : Measure ℝ).withDensity (gaussianPDF 0 vσ) := by
      funext _; exact gaussianReal_of_var_ne_zero 0 hv_ne
    rw [h1]
    have hsfG : ∀ _ : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 vσ)) :=
      fun _ => by rw [← gaussianReal_of_var_ne_zero 0 hv_ne]; infer_instance
    exact pi_withDensity_eq_withDensity_prod _ _
      (fun _ => measurable_gaussianPDF 0 vσ) hsfG
  have hdens_eq : ∀ x : Fin n → ℝ,
      (∏ i : Fin n, gaussianPDF 0 vσ ((Q *ᵥ x) i)) =
        ∏ i : Fin n, gaussianPDF 0 vσ (x i) := by
    intro x
    have hterm : ∀ y : Fin n → ℝ,
        (∏ i : Fin n, gaussianPDF 0 vσ (y i)) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ n *
            Real.exp (-(∑ i : Fin n, (y i) ^ 2) / (2 * σ ^ 2))) := by
      intro y
      unfold gaussianPDF gaussianPDFReal
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      simp only [sub_zero, hvσ_coe, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hterm (Q *ᵥ x), hterm x, hnorm x]
  have hQ_meas : Measurable (fun x : Fin n → ℝ => Q *ᵥ x) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin Q)).measurable
  have hQ_mp : MeasurePreserving (fun x : Fin n → ℝ => Q *ᵥ x)
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) := by
    refine ⟨hQ_meas, ?_⟩
    have hlin : LinearMap.det (Matrix.mulVecLin Q) ≠ 0 := by
      rwa [Matrix.det_mulVecLin]
    have h := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hlin
      (volume : Measure (Fin n → ℝ))
    rw [Matrix.det_mulVecLin, abs_inv, hQ_abs_det, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hvol_eq : (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
      (volume : Measure (Fin n → ℝ)) := rfl
  change (Measure.pi fun _ : Fin n => gaussianReal 0 vσ).map (fun x => Q *ᵥ x) =
    Measure.pi fun _ : Fin n => gaussianReal 0 vσ
  rw [hpi, hvol_eq]
  ext s hs
  rw [Measure.map_apply hQ_meas hs, withDensity_apply _ (hQ_meas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hQ_meas hs), ← lintegral_indicator hs]
  have hcongr : ∀ x : Fin n → ℝ,
      ((fun x => Q *ᵥ x) ⁻¹' s).indicator
          (fun x => ∏ i : Fin n, gaussianPDF 0 vσ (x i)) x =
        (s.indicator (fun y => ∏ i : Fin n, gaussianPDF 0 vσ (y i)))
          (Q *ᵥ x) := fun x => by
    by_cases hx : Q *ᵥ x ∈ s
    · have hx' : x ∈ (fun x => Q *ᵥ x) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hdens_eq x]
    · have hx' : x ∉ (fun x => Q *ᵥ x) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  simp_rw [hcongr]
  have hg_meas : Measurable
      (s.indicator (fun y : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 vσ (y i))) :=
    (Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_gaussianPDF 0 vσ).comp (measurable_pi_apply i)).indicator hs
  rw [← lintegral_map hg_meas hQ_meas, hQ_mp.map_eq]

/-- **Exact Helmert Gaussian Distribution Factorization:**
For `0 < σ`, pushing forward independent `m ~ N(0, σ² / (G + 1))` and `v ~ N(0, σ² I_G)` along
`(m, v) ↦ m • 1 + helmertMatrix G *ᵥ v` produces the exact isotropic Gaussian `N(0, σ² I_{G+1})`. -/
theorem helmert_isoGaussian_factorization (G : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianReal 0 (⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0)).prod
        (Measure.pi fun _ : Fin G => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))).map
        (fun p : ℝ × (Fin G → ℝ) => (fun _ => p.1) + helmertMatrix G *ᵥ p.2) =
      Measure.pi fun _ : Fin (G + 1) => gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  let vm : ℝ≥0 := ⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change ((gaussianReal 0 vm).prod (Measure.pi fun _ : Fin G => gaussianReal 0 vσ)).map _ =
    Measure.pi fun _ : Fin (G + 1) => gaussianReal 0 vσ
  have hG1 : (0 : ℝ) < (G : ℝ) + 1 := by positivity
  let c : ℝ := Real.sqrt ((G : ℝ) + 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0
  let f1 : ℝ × (Fin G → ℝ) → ℝ × (Fin G → ℝ) := fun p => (c * p.1, p.2)
  let f2 : ℝ × (Fin G → ℝ) → (Fin (G + 1) → ℝ) := e.symm
  let f3 : (Fin (G + 1) → ℝ) → (Fin (G + 1) → ℝ) := fun w => helmertAug G *ᵥ w
  have hf1_meas : Measurable f1 := (measurable_const_mul c).prodMap measurable_id
  have hf2_meas : Measurable f2 := e.symm.measurable
  have hf3_meas : Measurable f3 :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (helmertAug G))).measurable
  have hcomp :
      (fun p : ℝ × (Fin G → ℝ) => (fun _ => p.1) + helmertMatrix G *ᵥ p.2) =
        f3 ∘ f2 ∘ f1 := by
    funext ⟨m, v⟩
    simp only [Function.comp_apply, f1, f2, f3, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hcons : (Fin.insertNthEquiv (fun _ : Fin (G + 1) => ℝ) 0) (c * m, v) =
        Fin.cons (c * m) v := by
      funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.insertNthEquiv]
    rw [hcons]
    exact (helmertAug_mulVec_cons G m v).symm
  have hscale :
      (gaussianReal 0 vm).map (fun m => c * m) = gaussianReal 0 vσ := by
    rw [gaussianReal_map_const_mul c]
    congr 1
    · simp
    · ext
      change c ^ 2 * (σ ^ 2 / ((G : ℝ) + 1)) = σ ^ 2
      rw [show c ^ 2 = (G : ℝ) + 1 from Real.sq_sqrt hG1.le]
      field_simp [hG1.ne']
  rw [hcomp, ← Measure.map_map hf3_meas (hf2_meas.comp hf1_meas),
    ← Measure.map_map hf2_meas hf1_meas]
  have hmap1 :
      ((gaussianReal 0 vm).prod (Measure.pi fun _ : Fin G => gaussianReal 0 vσ)).map f1 =
        (gaussianReal 0 vσ).prod (Measure.pi fun _ : Fin G => gaussianReal 0 vσ) := by
    have hf1_eq : f1 = Prod.map (fun m => c * m) id := rfl
    rw [hf1_eq, ← Measure.map_prod_map _ _ (measurable_const_mul c) measurable_id,
      hscale, Measure.map_id]
  rw [hmap1]
  have hmap2 :
      ((gaussianReal 0 vσ).prod (Measure.pi fun _ : Fin G => gaussianReal 0 vσ)).map f2 =
        Measure.pi fun _ : Fin (G + 1) => gaussianReal 0 vσ :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (G + 1) => gaussianReal 0 vσ) 0).symm.map_eq
  rw [hmap2]
  exact orthogonal_preserves_isoGaussian (helmertAug G) (helmertAug_transpose_mul_self G) hσ

/-- **Helmert Intercept-Mean Marginal Distribution:**
For `μ ~ N(μ₀, τ₀²)` independent of `m ~ N(0, σ² / (G + 1))`, the collapsed effective
intercept `μ_eff = μ + m` has exact marginal distribution `N(μ₀, τ₀² + σ² / (G + 1))`. -/
theorem helmert_interceptMean_marginal (G : ℕ) (μ₀ τ₀ σ : ℝ) :
    ((gaussianReal μ₀ (⟨τ₀ ^ 2, sq_nonneg τ₀⟩ : ℝ≥0)).prod
        (gaussianReal 0 (⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0))).map
        (fun p : ℝ × ℝ => p.1 + p.2) =
      gaussianReal μ₀ (⟨τ₀ ^ 2 + σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0) := by
  let v₁ : ℝ≥0 := ⟨τ₀ ^ 2, sq_nonneg τ₀⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / ((G : ℝ) + 1), by positivity⟩
  have hconv := ProbabilityTheory.gaussianReal_conv_gaussianReal
    (m₁ := μ₀) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)
  rw [add_zero] at hconv
  have hv : v₁ + v₂ = (⟨τ₀ ^ 2 + σ ^ 2 / ((G : ℝ) + 1), by positivity⟩ : ℝ≥0) := by
    ext; rfl
  rw [hv] at hconv
  exact hconv

/-- **Helmert Intercept-Mean Collapse (`FiberwiseSoundRewrite`):**
For `μ ~ N(μ₀, τ₀²)` independent of the Helmert group-mean component `m ~ N(0, σ² / (G + 1))`
(`0 < τ₀`, `0 < σ`), transforming `(μ, m) ↦ (μ_eff, m) = (μ + m, m)` and eliminating `m`
yields the exact collapsed marginal `μ_eff ~ N(μ₀, τ₀² + σ² / (G + 1))` and exact fiberwise
conditional redraw kernel `m | μ_eff ~ N(w * (μ_eff - μ₀), v_post)`, where
`w = (σ² / (G + 1)) / (τ₀² + σ² / (G + 1))` and
`v_post = τ₀² * (σ² / (G + 1)) / (τ₀² + σ² / (G + 1))`. -/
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
  intro vμ vm vTot w vPost joint kCond
  have : IsMarkovKernel kCond := instIsMarkovKernelGaussKernel _ _ _ _
  have hvμ_eq : (vμ : ℝ) = τ₀ ^ 2 := Real.coe_toNNReal _ (sq_nonneg τ₀)
  have hvm_eq : (vm : ℝ) = σ ^ 2 / ((G : ℝ) + 1) := Real.coe_toNNReal _ (by positivity)
  have hvμ_pos : (0 : ℝ) < (vμ : ℝ) := by rw [hvμ_eq]; exact sq_pos_of_pos hτ₀
  have hvm_pos : (0 : ℝ) < (vm : ℝ) := by rw [hvm_eq]; exact div_pos (sq_pos_of_pos hσ) (by positivity)
  have hvTot_pos : (0 : ℝ) < (vTot : ℝ) := add_pos hvμ_pos hvm_pos
  have hvPost_eq : (vPost : ℝ) = (vμ : ℝ) * (vm : ℝ) / (vTot : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hvPost_pos : (0 : ℝ) < (vPost : ℝ) := by
    rw [hvPost_eq]; exact div_pos (mul_pos hvμ_pos hvm_pos) hvTot_pos
  have hvμ_ne : vμ ≠ 0 := fun h => hvμ_pos.ne' (congrArg NNReal.toReal h)
  have hvm_ne : vm ≠ 0 := fun h => hvm_pos.ne' (congrArg NNReal.toReal h)
  have hvTot_ne : vTot ≠ 0 := fun h => hvTot_pos.ne' (congrArg NNReal.toReal h)
  have hvPost_ne : vPost ≠ 0 := fun h => hvPost_pos.ne' (congrArg NNReal.toReal h)
  have hpdf_fac : ∀ μ_eff m : ℝ,
      gaussianPDFReal μ₀ vTot μ_eff * gaussianPDFReal (w * (μ_eff - μ₀)) vPost m =
        gaussianPDFReal μ₀ vμ (μ_eff - m) * gaussianPDFReal 0 vm m := by
    intro μ_eff m
    unfold gaussianPDFReal
    have hsqrt :
        (Real.sqrt (2 * Real.pi * (vTot : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹ =
          (Real.sqrt (2 * Real.pi * (vμ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (vm : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      rw [hvPost_eq]
      field_simp [hvTot_pos.ne']
    have hexp :
        -(μ_eff - μ₀) ^ 2 / (2 * (vTot : ℝ)) +
            -(m - w * (μ_eff - μ₀)) ^ 2 / (2 * (vPost : ℝ)) =
          -(μ_eff - m - μ₀) ^ 2 / (2 * (vμ : ℝ)) + -(m - 0) ^ 2 / (2 * (vm : ℝ)) := by
      have hvTot_val : (vTot : ℝ) = (vμ : ℝ) + (vm : ℝ) := rfl
      rw [hvPost_eq]
      dsimp only [w]
      rw [hvTot_val]
      have hvTot_sum : (vμ : ℝ) + (vm : ℝ) ≠ 0 := hvTot_pos.ne'
      field_simp [hvμ_pos.ne', hvm_pos.ne', hvTot_sum]
      ring
    calc
      (Real.sqrt (2 * Real.pi * (vTot : ℝ)))⁻¹ * Real.exp (-(μ_eff - μ₀) ^ 2 / (2 * (vTot : ℝ))) *
          ((Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹ *
            Real.exp (-(m - w * (μ_eff - μ₀)) ^ 2 / (2 * (vPost : ℝ))))
          = ((Real.sqrt (2 * Real.pi * (vTot : ℝ)))⁻¹ *
              (Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹) *
            Real.exp (-(μ_eff - μ₀) ^ 2 / (2 * (vTot : ℝ)) +
              -(m - w * (μ_eff - μ₀)) ^ 2 / (2 * (vPost : ℝ))) := by
            rw [Real.exp_add]; ring
      _ = ((Real.sqrt (2 * Real.pi * (vμ : ℝ)))⁻¹ *
            (Real.sqrt (2 * Real.pi * (vm : ℝ)))⁻¹) *
          Real.exp (-(μ_eff - m - μ₀) ^ 2 / (2 * (vμ : ℝ)) +
            -(m - 0) ^ 2 / (2 * (vm : ℝ))) := by rw [hsqrt, hexp]
      _ = (Real.sqrt (2 * Real.pi * (vμ : ℝ)))⁻¹ *
            Real.exp (-(μ_eff - m - μ₀) ^ 2 / (2 * (vμ : ℝ))) *
          ((Real.sqrt (2 * Real.pi * (vm : ℝ)))⁻¹ *
            Real.exp (-(m - 0) ^ 2 / (2 * (vm : ℝ)))) := by
          rw [Real.exp_add]; ring
  refine ⟨⟨inferInstance, ?_⟩, isFiberwiseKernel_id_prod kCond⟩
  have hshear_meas : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.map_apply hshear_meas hs,
    gaussianReal_of_var_ne_zero μ₀ hvTot_ne,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ₀ vTot)
      ((Kernel.id ×ₖ kCond).measurable_coe hs),
    Measure.prod_apply_symm (hshear_meas hs)]
  simp only [Pi.mul_apply]
  have hLHS :
      ∫⁻ μ_eff : ℝ, gaussianPDF μ₀ vTot μ_eff * (Kernel.id ×ₖ kCond) μ_eff s =
        ∫⁻ m : ℝ, ∫⁻ μ_eff : ℝ,
          s.indicator (fun p : ℝ × ℝ =>
            gaussianPDF μ₀ vμ (p.1 - p.2) * gaussianPDF 0 vm p.2) (μ_eff, m) := by
    have hstep1 :
        (∫⁻ μ_eff : ℝ, gaussianPDF μ₀ vTot μ_eff * (Kernel.id ×ₖ kCond) μ_eff s) =
          ∫⁻ μ_eff : ℝ, ∫⁻ m : ℝ,
            s.indicator (fun p : ℝ × ℝ =>
              gaussianPDF μ₀ vμ (p.1 - p.2) * gaussianPDF 0 vm p.2) (μ_eff, m) := by
      refine lintegral_congr fun μ_eff => ?_
      rw [Kernel.id_prod_apply' kCond μ_eff hs]
      change gaussianPDF μ₀ vTot μ_eff *
          gaussianReal (w * (μ_eff - μ₀)) vPost (Prod.mk μ_eff ⁻¹' s) = _
      have hpre : MeasurableSet (Prod.mk μ_eff ⁻¹' s) := measurable_prodMk_left hs
      rw [gaussianReal_of_var_ne_zero _ hvPost_ne, withDensity_apply _ hpre,
        ← lintegral_indicator hpre,
        ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).indicator hpre)]
      refine lintegral_congr fun m => ?_
      by_cases hm : (μ_eff, m) ∈ s
      · have hm' : m ∈ Prod.mk μ_eff ⁻¹' s := hm
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        unfold gaussianPDF
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hpdf_fac]
      · have hm' : m ∉ Prod.mk μ_eff ⁻¹' s := hm
        simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
    rw [hstep1]
    have hmeas_prod :
        Measurable (s.indicator (fun p : ℝ × ℝ =>
          gaussianPDF μ₀ vμ (p.1 - p.2) * gaussianPDF 0 vm p.2)) :=
      (((measurable_gaussianPDF μ₀ vμ).comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_gaussianPDF 0 vm).comp measurable_snd)).indicator hs
    exact lintegral_lintegral_swap hmeas_prod.aemeasurable
  rw [hLHS, gaussianReal_of_var_ne_zero 0 hvm_ne,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vm)
      (measurable_measure_prodMk_right (hshear_meas hs))]
  refine lintegral_congr fun m => ?_
  simp only [Pi.mul_apply]
  have hpre_m : MeasurableSet ((fun μ => (μ, m)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 + p.2, p.2)) ⁻¹' s)) :=
    measurable_prodMk_right (hshear_meas hs)
  rw [gaussianReal_of_var_ne_zero μ₀ hvμ_ne, withDensity_apply _ hpre_m,
    ← lintegral_indicator hpre_m,
    ← lintegral_const_mul _ ((measurable_gaussianPDF μ₀ vμ).indicator hpre_m)]
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun μ : ℝ => s.indicator (fun p : ℝ × ℝ =>
      gaussianPDF μ₀ vμ (p.1 - p.2) * gaussianPDF 0 vm p.2) (μ, m)) m
  rw [← hshift]
  refine lintegral_congr fun μ => ?_
  have hadd_sub : μ + m - m = μ := add_sub_cancel_right μ m
  by_cases hmem : (μ + m, m) ∈ s
  · have hmem' : μ ∈ (fun μ => (μ, m)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 + p.2, p.2)) ⁻¹' s) := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hadd_sub, mul_comm]
  · have hmem' : μ ∉ (fun μ => (μ, m)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 + p.2, p.2)) ⁻¹' s) := hmem
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-! ### 3.2 Data-Informed Partial Centering (`α : ℝ`, specializing to `α ∈ [0, 1]`) -/

/-- Forward partial-centering diffeomorphism `z ↦ μ + σ ^ α * z`. -/
def partialCenterFwd (μ σ α z : ℝ) : ℝ :=
  μ + σ ^ α * z

/-- Inverse partial-centering diffeomorphism `θ ↦ (θ - μ) / σ ^ α`. -/
def partialCenterInv (μ σ α θ : ℝ) : ℝ :=
  (θ - μ) / σ ^ α

theorem partialCenter_left_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α z : ℝ) :
    partialCenterInv μ σ α (partialCenterFwd μ σ α z) = z := by
  have hpow : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ α).ne'
  unfold partialCenterFwd partialCenterInv
  field_simp [hpow]
  ring

theorem partialCenter_right_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α θ : ℝ) :
    partialCenterFwd μ σ α (partialCenterInv μ σ α θ) = θ := by
  have hpow : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ α).ne'
  unfold partialCenterFwd partialCenterInv
  field_simp [hpow]
  ring

theorem hasDerivAt_partialCenterFwd (μ σ α z : ℝ) :
    HasDerivAt (partialCenterFwd μ σ α) (σ ^ α) z := by
  unfold partialCenterFwd
  simpa using (hasDerivAt_id z |>.const_mul (σ ^ α)).const_add μ

theorem partialCenter_log_abs_jac {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    Real.log |σ ^ α| = α * Real.log σ := by
  rw [abs_of_pos (Real.rpow_pos_of_pos hσ α), Real.log_rpow hσ]

/-- Exact Gaussian pushforward under partial centering: for `0 < σ` and ANY `α : ℝ`,
pushing forward `N(0, σ^(2 * (1 - α)))` along `z ↦ μ + σ^α * z` yields `N(μ, σ²)`. -/
theorem partialCenter_pushforward_normal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    (gaussianReal 0 (⟨σ ^ (2 * (1 - α)), (Real.rpow_pos_of_pos hσ _).le⟩ : ℝ≥0)).map
        (partialCenterFwd μ σ α) =
      gaussianReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
  let vz : ℝ≥0 := ⟨σ ^ (2 * (1 - α)), (Real.rpow_pos_of_pos hσ _).le⟩
  let vθ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (gaussianReal 0 vz).map (partialCenterFwd μ σ α) = gaussianReal μ vθ
  have hcomp : partialCenterFwd μ σ α =
      (fun x : ℝ => μ + x) ∘ (fun z : ℝ => σ ^ α * z) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul (σ ^ α)),
    gaussianReal_map_const_mul (σ ^ α), gaussianReal_map_const_add μ]
  congr 1
  · simp
  · ext
    change (σ ^ α) ^ 2 * σ ^ (2 * (1 - α)) = σ ^ 2
    have hsq : (σ ^ α) ^ 2 = σ ^ (2 * α) := by
      rw [← Real.rpow_natCast (σ ^ α) 2, ← Real.rpow_mul hσ.le]
      congr 1; norm_num; ring
    rw [hsq, ← Real.rpow_add hσ]
    have hexp : 2 * α + 2 * (1 - α) = (2 : ℕ) := by norm_num; ring
    rw [hexp, Real.rpow_natCast]

/-- Boundary specialization at `α = 0` (centered shift `z ↦ μ + z` with `z ~ N(0, σ²)`). -/
theorem partialCenter_zero_eq (μ σ z : ℝ) :
    partialCenterFwd μ σ 0 z = μ + z ∧ σ ^ (2 * (1 - (0 : ℝ))) = σ ^ 2 := by
  refine ⟨by simp [partialCenterFwd], ?_⟩
  have h : (2 : ℝ) * (1 - 0) = (2 : ℕ) := by norm_num
  rw [h, Real.rpow_natCast]

/-- Boundary specialization at `α = 1` (non-centered `z ↦ μ + σ * z` with `z ~ N(0, 1)`). -/
theorem partialCenter_one_eq (μ σ z : ℝ) :
    partialCenterFwd μ σ 1 z = μ + σ * z ∧ σ ^ (2 * (1 - (1 : ℝ))) = 1 := by
  refine ⟨by simp [partialCenterFwd], ?_⟩
  have h : (2 : ℝ) * (1 - 1) = 0 := by norm_num
  rw [h, Real.rpow_zero]

/-- Measurability of the plated partial-centering map `z ↦ fun g => μ g + (σ g)^(α g) * z g`. -/
lemma measurable_partialCenterPlateMap (G : ℕ) (μ σ α : Fin G → ℝ) :
    Measurable (fun (z : Fin G → ℝ) (g : Fin G) => partialCenterFwd (μ g) (σ g) (α g) (z g)) :=
  measurable_pi_iff.mpr fun g =>
    ((measurable_const_add (μ g)).comp (measurable_const_mul ((σ g) ^ (α g)))).comp
      (measurable_pi_apply g)

/-- Plated `G`-group partial-centering Gaussian pushforward (`α : Fin G → ℝ`). -/
theorem partialCenter_pushforward_normal_plate (G : ℕ) (μ σ α : Fin G → ℝ)
    (hσ : ∀ g, 0 < σ g) :
    (Measure.pi fun g : Fin G =>
        gaussianReal 0 (⟨(σ g) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσ g) _).le⟩ : ℝ≥0)).map
        (fun z g => partialCenterFwd (μ g) (σ g) (α g) (z g)) =
      Measure.pi fun g : Fin G => gaussianReal (μ g) (⟨(σ g) ^ 2, sq_nonneg (σ g)⟩ : ℝ≥0) := by
  let vz : Fin G → ℝ≥0 := fun g => ⟨(σ g) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσ g) _).le⟩
  let vθ : Fin G → ℝ≥0 := fun g => ⟨(σ g) ^ 2, sq_nonneg (σ g)⟩
  change (Measure.pi fun g => gaussianReal 0 (vz g)).map _ =
    Measure.pi fun g => gaussianReal (μ g) (vθ g)
  have hf : ∀ g : Fin G,
      AEMeasurable (partialCenterFwd (μ g) (σ g) (α g)) (gaussianReal 0 (vz g)) :=
    fun g => ((measurable_const_add (μ g)).comp (measurable_const_mul ((σ g) ^ (α g)))).aemeasurable
  have : ∀ g : Fin G,
      SigmaFinite ((gaussianReal 0 (vz g)).map (partialCenterFwd (μ g) (σ g) (α g))) := fun g =>
    have : IsFiniteMeasure ((gaussianReal 0 (vz g)).map (partialCenterFwd (μ g) (σ g) (α g))) :=
      Measure.isFiniteMeasure_map (gaussianReal 0 (vz g)) _
    inferInstance
  rw [Measure.pi_map_pi hf]
  congr 1
  funext g
  exact partialCenter_pushforward_normal (μ g) (hσ g) (α g)

/-- **`SoundRewrite` for Plated `G`-Group Partial Centering (`α : Fin G → ℝ`):** -/
theorem partialCenter_plate_sound (G : ℕ) (μ σ α : Fin G → ℝ) (hσ : ∀ g, 0 < σ g) :
    SoundRewrite
      (Measure.pi fun g : Fin G => gaussianReal (μ g) (⟨(σ g) ^ 2, sq_nonneg (σ g)⟩ : ℝ≥0))
      (Measure.pi fun g : Fin G =>
        gaussianReal 0 (⟨(σ g) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσ g) _).le⟩ : ℝ≥0))
      (Kernel.deterministic (fun z g => partialCenterFwd (μ g) (σ g) (α g) (z g))
        (measurable_partialCenterPlateMap G μ σ α)) :=
  SoundRewrite.ofDeterministic _ (measurable_partialCenterPlateMap G μ σ α)
    (partialCenter_pushforward_normal_plate G μ σ α hσ)

private lemma measurable_rpow_nnreal {Θ : Type*} [MeasurableSpace Θ]
    {σ : Θ → ℝ} (hσ : Measurable σ) (hσpos : ∀ θ, 0 < σ θ) (c : ℝ) :
    Measurable (fun θ => (⟨(σ θ) ^ c, (Real.rpow_pos_of_pos (hσpos θ) c).le⟩ : ℝ≥0)) := by
  have heq : (fun θ => (⟨(σ θ) ^ c, (Real.rpow_pos_of_pos (hσpos θ) c).le⟩ : ℝ≥0)) =
      fun θ => Real.toNNReal ((σ θ) ^ c) := by
    funext θ; ext; exact (Real.coe_toNNReal _ (Real.rpow_pos_of_pos (hσpos θ) c).le).symm
  rw [heq]
  exact measurable_real_toNNReal.comp (hσ.pow_const c)

private lemma measurable_sq_nnreal_pc {Θ : Type*} [MeasurableSpace Θ]
    {σ : Θ → ℝ} (hσ : Measurable σ) :
    Measurable (fun θ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0)) := by
  have heq : (fun θ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0)) =
      fun θ => Real.toNNReal ((σ θ) ^ 2) := by
    funext θ; ext; exact (Real.coe_toNNReal _ (sq_nonneg (σ θ))).symm
  rw [heq]
  exact measurable_real_toNNReal.comp (hσ.pow_const 2)

/-- Measurability of the hierarchical partial-centering map
`(θ, z) ↦ (θ, fun g => μ θ + (σ θ)^(α g) * z g)`. -/
lemma measurable_partialCenterMap {Θ : Type*} [MeasurableSpace Θ] (G : ℕ)
    (μ σ : Θ → ℝ) (α : Fin G → ℝ) (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable (fun p : Θ × (Fin G → ℝ) =>
      (p.1, fun g => partialCenterFwd (μ p.1) (σ p.1) (α g) (p.2 g))) :=
  measurable_fst.prodMk
    (measurable_pi_iff.mpr fun g =>
      (hμ.comp measurable_fst).add
        (((hσ.comp measurable_fst).pow_const (α g)).mul
          ((measurable_pi_apply g).comp measurable_snd)))

/-- **Hierarchical Data-Informed Partial-Centering `SoundRewrite` (extending `NonCenter.lean`):**
For any parent space `Θ` with `SFinite` measure `μΘ`, measurable location and strictly positive
scale `μ σ : Θ → ℝ`, any per-group centering exponent vector `α : Fin G → ℝ` (e.g. `α g ∈ [0, 1]`),
and ANY measurable likelihood `lik : Θ × (Fin G → ℝ) → ℝ≥0∞`, replacing the centered block
`θ[g] ~ N(μ, σ²)` with `z[g] ~ N(0, σ^(2*(1 - α g)))` and deterministic reconstruction
`θ[g] = μ + σ^(α g) * z[g]` is an exact `SoundRewrite`. -/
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
  intro kCentered kPartial f
  have : IsMarkovKernel kCentered := instIsMarkovKernelGaussBlockKernel G _ _ _ _
  have : IsMarkovKernel kPartial := instIsMarkovKernelGaussBlockKernel G _ _ _ _
  have hf : Measurable f := measurable_partialCenterMap G μ σ α hμ hσ
  have hmap_prior : (μΘ ⊗ₘ kPartial).map f = μΘ ⊗ₘ kCentered := by
    ext s hs
    have hind : Measurable ((f ⁻¹' s).indicator (1 : Θ × (Fin G → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator (hf hs)
    rw [Measure.map_apply hf hs, ← lintegral_indicator_one (hf hs),
      Measure.lintegral_compProd hind, Measure.compProd_apply hs]
    refine lintegral_congr fun θ => ?_
    dsimp only [kPartial, kCentered]
    rw [gaussBlockKernel_apply, gaussBlockKernel_apply]
    let gθ : (Fin G → ℝ) → (Fin G → ℝ) := fun z g => partialCenterFwd (μ θ) (σ θ) (α g) (z g)
    have hgθ : Measurable gθ := measurable_partialCenterPlateMap G (fun _ => μ θ) (fun _ => σ θ) α
    have hpre : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
    have hv1 : (fun g : Fin G => Real.toNNReal ((σ θ) ^ (2 * (1 - α g)))) =
        fun g => (⟨(σ θ) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσpos θ) _).le⟩ : ℝ≥0) := by
      funext g; ext; exact Real.coe_toNNReal _ (Real.rpow_pos_of_pos (hσpos θ) _).le
    have hv2 : (fun _ : Fin G => Real.toNNReal ((σ θ) ^ 2)) =
        fun _ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0) := by
      funext g; ext; exact Real.coe_toNNReal _ (sq_nonneg (σ θ))
    have hpush :
        (Measure.pi fun g : Fin G => gaussianReal 0 (Real.toNNReal ((σ θ) ^ (2 * (1 - α g))))).map
            gθ =
          Measure.pi fun _ : Fin G => gaussianReal (μ θ) (Real.toNNReal ((σ θ) ^ 2)) := by
      have h := partialCenter_pushforward_normal_plate G (fun _ => μ θ) (fun _ => σ θ) α
        (fun _ => hσpos θ)
      have h1 : (fun g : Fin G => gaussianReal 0 (Real.toNNReal ((σ θ) ^ (2 * (1 - α g))))) =
          fun g : Fin G =>
            gaussianReal 0 (⟨(σ θ) ^ (2 * (1 - α g)), (Real.rpow_pos_of_pos (hσpos θ) _).le⟩ : ℝ≥0) := by
        funext g; congr 1; ext; exact Real.coe_toNNReal _ (Real.rpow_pos_of_pos (hσpos θ) _).le
      have h2 : (fun _ : Fin G => gaussianReal (μ θ) (Real.toNNReal ((σ θ) ^ 2))) =
          fun _ : Fin G => gaussianReal (μ θ) (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0) := by
        funext g; congr 1; ext; exact Real.coe_toNNReal _ (sq_nonneg (σ θ))
      rw [h1, h2]
      exact h
    rw [← hpush, Measure.map_apply hgθ hpre, ← lintegral_indicator_one (hgθ hpre)]
    refine lintegral_congr fun z => ?_
    by_cases hz : (θ, gθ z) ∈ s <;> simp [f, gθ, hz]
  refine SoundRewrite.ofDeterministic f hf ?_
  ext s hs
  rw [Measure.map_apply hf hs,
    withDensity_apply _ (hf hs), ← lintegral_indicator (hf hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    ← hmap_prior, lintegral_map (hlik.indicator hs) hf]
  refine lintegral_congr fun p => ?_
  by_cases hp : f p ∈ s <;> simp [hp, f]

end NumenomicsPPL
