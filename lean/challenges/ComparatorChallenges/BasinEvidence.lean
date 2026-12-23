import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
Statement-only comparator challenge for `Cascade.Transforms.BasinEvidence`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Cascade.Transforms.BasinEvidence

/-! ## 1. The per-coordinate score -/

/-- Expected log-density of a Gaussian basin of mass `exp logZ` and covariance `S` over its own
draws. -/
def typicalLogDensity {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  logZ - (d : ℝ) / 2 * log (2 * π) - 1 / 2 * log S.det - (d : ℝ) / 2

/-- The score of v0.7: typical log-density plus the logs of the diagonal Fisher scales `s_j`, where
`s_j ^ 4 = S_jj / (S⁻¹)_jj` is the ratio of the variances of position and gradient. -/
def basinScore {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  typicalLogDensity logZ S + ∑ j, 1 / 4 * (log (S j j) - log (S⁻¹ j j))

/-- What the score adds to the log mass, apart from a constant of the dimension. -/
def scoreBias {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ j, 1 / 4 * (log (S j j) - log (S⁻¹ j j)) - 1 / 2 * log S.det

theorem basinScore_eq {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    basinScore logZ S = logZ - (d : ℝ) / 2 * (log (2 * π) + 1) + scoreBias S := by
  sorry

/-- Axis-aligned basins are scored correctly, whatever their scales. -/
theorem scoreBias_diagonal {d : ℕ} (v : Fin d → ℝ) (hv : ∀ j, 0 < v j) :
    scoreBias (Matrix.diagonal v) = 0 := by
  sorry

/-- In the plane the score is right for every covariance. Tests in two dimensions cannot reveal
the defect. -/
theorem scoreBias_two (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hdet : 0 < a * c - b * b) :
    scoreBias !![a, b; b, c] = 0 := by
  sorry

/-- `I + c 1 1ᵀ` in three dimensions: a ridge along the diagonal of the cube. -/
def ridge (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + c, c, c; c, 1 + c, c; c, c, 1 + c]

theorem ridge_det (c : ℝ) : (ridge c).det = 1 + 3 * c := by
  sorry

theorem scoreBias_ridge {c : ℝ} (hc : 0 < c) :
    scoreBias (ridge c) = 1 / 4 * log ((1 + c) ^ 3 * (1 + 3 * c) / (1 + 2 * c) ^ 3) := by
  sorry

/-- No constant bounds the error of the score over positive definite covariances. -/
theorem scoreBias_unbounded (B : ℝ) : ∃ c : ℝ, 0 < c ∧ B < scoreBias (ridge c) := by
  sorry

/-- For every lead `G` in log mass there is a pair of Gaussian basins in which the score ranks the
lighter one first. -/
theorem basinScore_misorders (G : ℝ) :
    ∃ (heavy light : ℝ) (S T : Matrix (Fin 3) (Fin 3) ℝ),
      light + G ≤ heavy ∧ basinScore heavy S < basinScore light T := by
  sorry

/-! ## 2. The bridge identity -/

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The term averaged over the reference: `r / (r + c)` with `r = p / q`. -/
def referenceTerm (p q : Ω → ℝ) (c : ℝ) (x : Ω) : ℝ := p x / q x / (p x / q x + c)

/-- The term averaged over the basin: `c / (r + c)` with `r = p / q`. -/
def basinTerm (p q : Ω → ℝ) (c : ℝ) (x : Ω) : ℝ := c / (p x / q x + c)

omit [MeasurableSpace Ω] in
theorem referenceTerm_mem_Icc {p q : Ω → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (x : Ω) : referenceTerm p q c x ∈ Set.Icc 0 1 := by
  sorry

omit [MeasurableSpace Ω] in
theorem basinTerm_mem_Icc {p q : Ω → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (x : Ω) : basinTerm p q c x ∈ Set.Icc 0 1 := by
  sorry

/-- Bridge identity for an unnormalized basin density `p` and a reference density `q`: the two
expectations differ by the factor `Z / c`. -/
theorem bridge_identity (μ : Measure Ω) {p q : Ω → ℝ} {c Z : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hc : 0 < c) (hZ : 0 < Z) :
    ∫ x, referenceTerm p q c x * q x ∂μ = Z / c * ∫ x, basinTerm p q c x * (p x / Z) ∂μ := by
  sorry

/-- The log mass from the two expectations, for any `c > 0`. -/
theorem log_mass_eq_bridge (μ : Measure Ω) {p q : Ω → ℝ} {c Z : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (hc : 0 < c) (hZ : 0 < Z)
    (hB : 0 < ∫ x, basinTerm p q c x * (p x / Z) ∂μ) :
    log Z = log c + log (∫ x, referenceTerm p q c x * q x ∂μ)
      - log (∫ x, basinTerm p q c x * (p x / Z) ∂μ) := by
  sorry

/-- The estimate that the code computes from the ratios `r` at the reference's draws and `s` at
the basin's. -/
def bridgeEstimate {m n : ℕ} (r : Fin m → ℝ) (s : Fin n → ℝ) (c : ℝ) : ℝ :=
  log c + log ((∑ i, r i / (r i + c)) / m) - log ((∑ j, c / (s j + c)) / n)

/-- An affine map of the parameters multiplies all ratios by one factor `k`, the inverse of its
determinant. The estimate then moves by `log k`, the same for every basin, so that no comparison
between basins depends on the coordinates. -/
theorem bridgeEstimate_scale {m n : ℕ} (r : Fin m → ℝ) (s : Fin n → ℝ) {c k : ℝ} (hc : 0 < c)
    (hk : 0 < k) :
    bridgeEstimate (fun i => k * r i) (fun j => k * s j) (k * c) =
      bridgeEstimate r s c + log k := by
  sorry

end Bridge

section Global

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) {p q : S → ℝ}

/-- At a draw from the full-support reference the expected ratio is the total mass. -/
theorem reference_mean_eq (hq : ∀ x, 0 < q x) :
    (∫ x, p x / q x * q x ∂ν) = ∫ x, p x ∂ν := by
  sorry

/-- The reference sees the whole target, but the chain sees only its basin. The omitted
contribution has the right sign for an upper bound on basin mass. -/
theorem basin_bridge_le (B : Set S) {c Z : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hc : 0 < c) (hZ : 0 < Z) (hpi : Integrable p ν) (hqm : Measurable q) :
    Z / c * (∫ x in B, basinTerm p q c x * (p x / Z) ∂ν) ≤
      ∫ x, referenceTerm p q c x * q x ∂ν := by
  sorry

end Global

/-! ## 3. Product tests of total and basin mass -/

section Evidence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At the true mass, a nonnegative test statistic with expectation at most one. -/
structure EValue (μ : Measure Ω) (E : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ E ω
  integrable : Integrable E μ
  expectation : μ[E] ≤ 1

/-- Average the bets before testing. No independence between bets is required. -/
theorem EValue.average {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Ω → ℝ}
    (h : ∀ i, EValue μ (E i)) :
    EValue μ (fun ω => (∑ i, E i ω) / Fintype.card ι) := by
  sorry

/-- Rejecting at `1 / α` costs at most `α`. -/
theorem EValue.reject [IsProbabilityMeasure μ] {E : Ω → ℝ} (h : EValue μ E) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | 1 / α ≤ E ω} ≤ α := by
  sorry

/-- Evidence from a window that the draws themselves chose. Each window that could be chosen is
tested at a level of its own, and the levels add up. Nothing is said about how the choice was made. -/
theorem selected_window_evidence [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {E : ι → Ω → ℝ} (h : ∀ k, EValue μ (E k)) {α : ι → ℝ} (hα : ∀ k, 0 < α k) (chosen : Ω → ι) :
    μ.real {ω | 1 / α (chosen ω) ≤ E (chosen ω) ω} ≤ ∑ k, α k := by
  sorry

/-- Levels that fall by the factor `q` with every cut add up to at most `δ`, however many cuts there
could be. -/
theorem geometric_levels_le {q δ : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ k : Fin n, δ * ((1 - q) * q ^ (k : ℕ)) ≤ δ := by
  sorry

/-- Ratios at the draws of one reference or chain. -/
structure Ratios (Ω : Type*) [MeasurableSpace Ω] where
  n : ℕ
  pos : 0 < n
  r : Fin n → Ω → ℝ
  nonneg : ∀ i ω, 0 ≤ r i ω
  meas : ∀ i, Measurable (r i)

namespace Ratios

/-- The expected product factors for independent draws. A positive product of means also
certifies integrability, since Lean's integral is zero on nonintegrable functions. -/
theorem product (s : Ratios Ω) (hi : iIndepFun s.r μ) {f : ℝ → ℝ} (hf : Measurable f)
    {e : ℝ} (he : 0 < e) (hm : ∀ i, ∫ ω, f (s.r i ω) ∂μ = e) :
    Integrable (fun ω => ∏ i, f (s.r i ω)) μ ∧ (∫ ω, ∏ i, f (s.r i ω) ∂μ) = e ^ s.n := by
  sorry

/-- The importance ratio has mean equal to total mass under a full-support reference. -/
def Reference (s : Ratios Ω) (μ : Measure Ω) (Z : ℝ) : Prop :=
  iIndepFun s.r μ ∧ ∀ i, μ[s.r i] = Z

/-- Bet a fraction `t` on each importance ratio. -/
def lowerBet (s : Ratios Ω) (t Z : ℝ) (ω : Ω) : ℝ :=
  ∏ i, (1 - t + t * s.r i ω / Z)

/-- At the true total mass each product has mean one. -/
theorem lowerBet_valid [IsProbabilityMeasure μ] (s : Ratios Ω) {Z t : ℝ} (href : s.Reference μ Z)
    (hZ : 0 < Z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : EValue μ (s.lowerBet t Z) := by
  sorry

/-- Decreasing the proposed total mass increases the evidence against it. -/
theorem lowerBet_anti (s : Ratios Ω) {Z W t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hZ : 0 < Z) (hle : Z ≤ W) (ω : Ω) : s.lowerBet t W ω ≤ s.lowerBet t Z ω := by
  sorry

end Ratios
/-- For unequal chain lengths use a common fixed count `n` no larger than any length.
Betting `n` times the average log factor is dominated by shrinking each bet by `n / N`. -/
theorem geometric_bet_le {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    {n : ℝ} (hn : 0 < n) (hle : n ≤ N) :
    exp (n / N * ∑ i, log (1 + x i)) ≤ ∏ i, (1 + n / N * x i) := by
  sorry

/-- Use a common scale `c = a Z m / n` for all chains. Here `a = exp(-b)` is below one. -/
def qFactor (a c r : ℝ) : ℝ := 1 - (1 - a) * (r / (r + c))

def pGain (a c r : ℝ) : ℝ := (1 / a - 1) * (c / (r + c))

variable {a c : ℝ}

/-- A reference draw multiplies the product by a factor between `a` and one. -/
theorem qFactor_bounds (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {r : ℝ} (hr : 0 ≤ r) : qFactor a c r ∈ Set.Icc a 1 := by
  sorry

/-- A chain draw can only increase the product. -/
theorem pGain_nonneg (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pGain a c r := by
  sorry

/-- The two factors as evaluated in log space, with `a = exp(-b)` and `h = Z m / n`. -/
theorem bridge_factors {r h a : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (ha : 0 < a) :
    qFactor a (a * h) r = (1 + r / h) / (1 + 1 / a * (r / h)) ∧
    1 + pGain a (a * h) r = (1 + r / h) / (a + r / h) := by
  sorry

/-- Repeating each independent draw the same number of times leaves the chain's average
log factor unchanged. Count the independent draws only. -/
theorem repeat_mean_eq {N L : ℕ} (hL : 0 < L) (x : Fin N → ℝ) :
    (∑ i, ∑ _j : Fin L, x i) / ((N : ℝ) * L) = (∑ i, x i) / N := by
  sorry

/-- Each chain contributes the common count times its own mean log factor. -/
def chainBet (s : Ratios Ω) (a c n : ℝ) (ω : Ω) : ℝ :=
  exp (n / s.n * ∑ i, log (1 + pGain a c (s.r i ω)))

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Minimize over chains separately for each bet, before averaging over the bets. -/
def upperBet (Q : Ratios Ω) (P : κ → Ratios Ω) (n a Z : ℝ) (ω : Ω) : ℝ :=
  let c := a * Z * Q.n / n
  (∏ i, qFactor a c (Q.r i ω)) * ⨅ k, chainBet (P k) a c n ω

/-- Only the basin under test needs representative chains. The mixture weights need not be
known. The last inequality follows from `basin_bridge_le` for a mixture giving its basin law. -/
structure BasinSample (μ : Measure Ω) (Q : Ratios Ω) (P : κ → Ratios Ω) (Z n : ℝ) where
  pos : 0 < n
  count : ∀ k, n ≤ (P k).n
  qIndep : iIndepFun Q.r μ
  pIndep : ∀ k, iIndepFun (P k).r μ
  separate : ∀ k, IndepFun (fun ω i => Q.r i ω) (fun ω i => (P k).r i ω) μ
  w : κ → ℝ
  nonneg : ∀ k, 0 ≤ w k
  total : ∑ k, w k = 1
  A : ℝ → ℝ
  B : κ → ℝ → ℝ
  qMean : ∀ c, 0 < c → ∀ i, (∫ ω, Q.r i ω / (Q.r i ω + c) ∂μ) = A c
  pMean : ∀ c, 0 < c → ∀ k i, (∫ ω, c / ((P k).r i ω + c) ∂μ) = B k c
  bridge : ∀ c, 0 < c → Z / c * (∑ k, w k * B k c) ≤ A c

/-- The upper test is increasing in candidate mass. -/
theorem upperBet_mono (Q : Ratios Ω) (P : κ → Ratios Ω) {Z W n : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hn : 0 < n) (hZ : 0 < Z) (hle : Z ≤ W) (ω : Ω) :
    upperBet Q P n a Z ω ≤ upperBet Q P n a W ω := by
  sorry

variable [IsProbabilityMeasure μ] {Q : Ratios Ω} {P : κ → Ratios Ω} {Z n : ℝ}

omit [Nonempty κ] in
/-- The product of reference factors has expectation `(1 - (1-a) A)^m`. -/
theorem BasinSample.qProduct (s : BasinSample μ Q P Z n) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    Integrable (fun ω => ∏ i, qFactor a c (Q.r i ω)) μ ∧
      (∫ ω, ∏ i, qFactor a c (Q.r i ω) ∂μ) = (1 - (1 - a) * s.A c) ^ Q.n ∧
      0 < 1 - (1 - a) * s.A c := by
  sorry

/-- Shrink the gains by the fraction of the chain counted in the test. -/
def adjusted (p : Ratios Ω) (a c n : ℝ) (ω : Ω) : ℝ :=
  ∏ i, (1 + n / p.n * pGain a c (p.r i ω))

omit [Nonempty κ] in
/-- The expected product for one chain after shrinking its gains. -/
theorem BasinSample.pProduct (s : BasinSample μ Q P Z n) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (k : κ) :
    Integrable (adjusted (P k) a c n) μ ∧
      μ[adjusted (P k) a c n] = (1 + n / (P k).n * ((1 / a - 1) * s.B k c)) ^ (P k).n ∧
      0 < 1 + n / (P k).n * ((1 / a - 1) * s.B k c) := by
  sorry

/-- The expected gains cancel the losses in the exponential bound. -/
theorem bridge_product_le {A B Z n : ℝ} {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hZ : 0 < Z) (hn : 0 < n)
    (hB : Z / (a * Z * m / n) * B ≤ A) (hq0 : 0 < 1 - (1 - a) * A)
    (hp0 : 0 < 1 + n / l * ((1 / a - 1) * B)) :
    (1 - (1 - a) * A) ^ m * (1 + n / l * ((1 / a - 1) * B)) ^ l ≤ 1 := by
  sorry

omit [Nonempty κ] in
/-- The minimum over chains is measurable, so the test can be conditioned on the fit. -/
theorem upperBet_measurable (Q : Ratios Ω) (P : κ → Ratios Ω) (n a Z : ℝ) :
    Measurable (upperBet Q P n a Z) := by
  sorry

omit [Nonempty κ] in
/-- Independence of the reference and the chain lets us multiply their expectations. -/
theorem BasinSample.joint (s : BasinSample μ Q P Z n) (hZ : 0 < Z)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (k : κ) (hcdef : c = a * Z * Q.n / n)
    (hB : Z / c * s.B k c ≤ s.A c) :
    let q := fun ω => ∏ i, qFactor a c (Q.r i ω)
    let p := adjusted (P k) a c n
    Integrable (q * p) μ ∧ μ[q * p] ≤ 1 := by
  sorry

/-- The expected losses on reference draws pay for the expected gains on one chain.
The chain can depend on the bet, but is chosen from true means, before seeing the draws. -/
theorem upperBet_valid (s : BasinSample μ Q P Z n) (hZ : 0 < Z)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : EValue μ (upperBet Q P n a Z) := by
  sorry

end Evidence

/-! ## 4. The cost of dropping basins -/

section Dropping

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Each upper bound is compared to the same lower bound on total mass. -/
theorem dropped_mass_le {Z upper : ι → ℝ} {dropped : Finset ι} {τ T lower : ℝ}
    (hZ : ∀ i, 0 < Z i) (hT : 0 < T) (hlower : lower ≤ log T)
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    ∑ i ∈ dropped, Z i ≤ dropped.card * exp (-τ) * T := by
  sorry

omit [DecidableEq ι] in
/-- The dropped basins hold at most the share `K exp(-τ)` of the whole mass. -/
theorem dropped_share_le {Z upper : ι → ℝ} {dropped : Finset ι} {τ T lower : ℝ}
    (hZ : ∀ i, 0 < Z i) (hT : 0 < T) (hlower : lower ≤ log T)
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    (∑ i ∈ dropped, Z i) / T ≤ dropped.card * exp (-τ) := by
  sorry

/-- Sampling only the kept basins moves the posterior mean of a function bounded by `M`, with
means `f i` within the basins, by at most `2 M` times the dropped share. -/
theorem dropped_expectation_error {Z f : ι → ℝ} {all dropped : Finset ι} {M : ℝ}
    (hsub : dropped ⊆ all) (hkept : (all \ dropped).Nonempty) (hZ : ∀ i, 0 < Z i)
    (hf : ∀ i, |f i| ≤ M) :
    |(∑ i ∈ all, Z i * f i) / ∑ i ∈ all, Z i -
        (∑ i ∈ all \ dropped, Z i * f i) / ∑ i ∈ all \ dropped, Z i| ≤
      2 * M * ((∑ i ∈ dropped, Z i) / ∑ i ∈ all, Z i) := by
  sorry

/-- What the rule costs in total. -/
theorem dropped_expectation_error_le {Z f upper : ι → ℝ} {all dropped : Finset ι} {b : ι}
    {τ M lower : ℝ} (hsub : dropped ⊆ all) (hb : b ∈ all \ dropped) (hZ : ∀ i, 0 < Z i)
    (hf : ∀ i, |f i| ≤ M) (hlower : lower ≤ log (∑ i ∈ all, Z i))
    (hupper : ∀ i ∈ dropped, log (Z i) ≤ upper i) (hrule : ∀ i ∈ dropped, upper i + τ < lower) :
    |(∑ i ∈ all, Z i * f i) / ∑ i ∈ all, Z i -
        (∑ i ∈ all \ dropped, Z i * f i) / ∑ i ∈ all \ dropped, Z i| ≤
      2 * M * (dropped.card * exp (-τ)) := by
  sorry

end Dropping

/-- `numenomics_kernels::basin_evidence::basin_evidence_excludes`, whose compiled MIR is verified
against the same definition with `cargo anneal`. -/
def basinEvidenceExcludes (gap margin threshold : ℕ) : ℕ :=
  if threshold + margin < gap then 1 else 0

/-- The integer rule implies the log gap needed for a drop. The gap is clamped at zero,
and the margin covers any upward rounding in milli-nats. -/
theorem basinEvidenceExcludes_sound {lower upper τ : ℝ} {gap margin threshold : ℕ}
    (hgap : (gap : ℝ) ≤ max 0 (1000 * (lower - upper) + margin))
    (hthreshold : 1000 * τ ≤ threshold)
    (hrule : basinEvidenceExcludes gap margin threshold = 1) :
    upper + τ < lower := by
  sorry

/-! ## 5. The probability of a wrong drop -/

section WrongDrop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {κ : Type*} [Fintype κ] [Nonempty κ] {Q : Ratios Ω} {P : κ → Ratios Ω} {Z n : ℝ}

/-- The sampling assumptions can hold conditional on the fit. Each test can condition on
a different part of the experiment. A constant kernel covers a fixed reference. -/
def GivenFit (μ : Measure Ω) (H : Measure Ω → Prop) : Prop :=
  ∃ K : Ω → Measure Ω, AEMeasurable K μ ∧ μ.bind K = μ ∧
    ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧ H (K ω)

/-- Integrate a conditional test bound over its own fitting data. -/
theorem GivenFit.reject {H : Measure Ω → Prop} (fit : GivenFit μ H) {E : Ω → ℝ}
    (hm : Measurable E) (hv : ∀ ν : Measure Ω, IsProbabilityMeasure ν → H ν → EValue ν E)
    {α : ℝ} (hα : 0 < α) : μ.real {ω | 1 / α ≤ E ω} ≤ α := by
  sorry

variable {ι T J : Type*} [Fintype ι] [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]

/-- At the lower endpoint the average product reaches `1 / α`. The point estimate is unused. -/
def lowerTest (R : Ratios Ω) (t : T → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, R.lowerBet (t j) Z ω) / Fintype.card T

/-- At the upper endpoint the average product reaches `1 / β`. -/
def upperTest (Q : Ratios Ω) (P : κ → Ratios Ω) (n : ℝ) (a : J → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  (∑ j, upperBet Q P n (a j) Z ω) / Fintype.card J

/-- The probability of dropping a basin above the share threshold. Charge each fitted reference
its own `α i` for the total mass and one half of the tested basin `β` for its upper bound.
The upper endpoint can be widened to the maximum over halves. Other basins need no chain model.
The endpoint conditions are required only on a drop, so failed fits can abstain. -/
theorem wrong_drop_measure_le {W δ τ β : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (R : ι → Ratios Ω) (href : ∀ i, GivenFit μ (fun ν => (R i).Reference ν Z))
    (hbasin : GivenFit μ (fun ν => Nonempty (BasinSample ν Q P W n))) (hn : 0 < n)
    {t : T → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    {a : J → ℝ} (ha : ∀ j, a j ∈ Set.Ioo (0 : ℝ) 1)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hδ : (∑ i, α i) + β ≤ δ)
    {lower upper : Ω → ℝ}
    (hl : ∀ ω, upper ω + τ < lower ω → ∃ i, 1 / α i ≤ lowerTest (R i) t (exp (lower ω)) ω)
    (hu : ∀ ω, upper ω + τ < lower ω → 1 / β ≤ upperTest Q P n a (exp (upper ω)) ω) :
    μ.real {ω | upper ω + τ < lower ω ∧ exp (-τ) * Z < W} ≤ δ := by
  sorry

end WrongDrop

/-- Averaging the draws of all chains is no substitute. If two chains sit in parts of a basin that
differ, the mean of their draws can exceed the expectation over the basin by any factor, so that
the mass comes out too small by any number of nats, however many draws there are. -/
theorem pooled_mean_unbounded (B : ℝ) :
    ∃ w e : Fin 2 → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ (∀ k, 0 < e k ∧ e k < 1) ∧
      B < log ((∑ k, e k) / 2) - log (∑ k, w k * e k) := by
  sorry

/-! ## 6. Overlap and divergence -/

section Overlap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The share of mass that basin and reference have in common, in the sense that sets the
variance of the optimal bridge: the harmonic mean of the two densities, integrated. -/
def overlap (μ : Measure Ω) (p q : Ω → ℝ) : ℝ := ∫ x, 2 * p x * q x / (p x + q x) ∂μ

/-- `2 p q / (p + q) ≥ 2 u √(p q) - u² (p + q) / 2` for every `u`, by completing the square. -/
theorem overlap_ge_affinity_sq {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (ho : Integrable (fun x => 2 * p x * q x / (p x + q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    (∫ x, √(p x * q x) ∂μ) ^ 2 ≤ overlap μ p q := by
  sorry

/-- `∫ √(p q) ≥ exp(-KL(p ‖ q) / 2)`. -/
theorem exp_neg_half_kl_le_affinity {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hp1 : ∫ x, p x ∂μ = 1)
    (hkl : Integrable (fun x => p x * log (p x / q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    exp (-(∫ x, p x * log (p x / q x) ∂μ) / 2) ≤ ∫ x, √(p x * q x) ∂μ := by
  sorry

/-- The overlap is at least `exp(-KL)`. For a Gaussian basin and the reference fitted to `n` of
its draws, the divergence is a function of `n` and the dimension only, which tells how many draws
to plan for. -/
theorem exp_neg_kl_le_overlap {p q : Ω → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hkl : Integrable (fun x => p x * log (p x / q x)) μ)
    (ho : Integrable (fun x => 2 * p x * q x / (p x + q x)) μ)
    (hs : Integrable (fun x => √(p x * q x)) μ) :
    exp (-∫ x, p x * log (p x / q x) ∂μ) ≤ overlap μ p q := by
  sorry

end Overlap

end Cascade.Transforms.BasinEvidence
