/-
  Cascade vNext — Prior-Fitted Network (PFN) Frozen Mathematical Specification
  ============================================================================

  First-principles mathematical foundations for `DeFinettiEpistemicPFN`
  (`numenomics-sbi/src/{pfn,pfn_kernels}.rs` and `apin_eval/pfn_ppd.py`),
  comprising fifteen public targets (PFN-1 through PFN-15):

    1. `conditional_log_score`: Multi-context predictive cross-entropy equals
       conditional Shannon entropy plus expected forward KL; strict propriety.
    2. `set_predict_equivariant`: Context row-permutation invariance, query
       reindexing equivariance, single-query marginal non-interference, and
       joint product density equivariance.
    3. `epistemic_projective`: Projectivity and exact coordinate/subset
       marginalization of the R-state De Finetti epistemic mixture.
    4. `epistemic_covariance_sum`: Off-diagonal cross-query covariance and
       O(mR) linear-functional variance decomposition (cumulative lift & ROAS).
    5. `bar_law`: Continuous shared-grid Riemann-bar + Lomax power-law heavy-tail
       density normalization, CDF integral, strict monotonicity, and exact
       closed-form quantile inversion.
    6. `partition_log_regret`: Partition cross-entropy and KL decomposition into
       discrete cell-mass KL plus within-cell conditional resolution KL.
    7. `crps_linear_piece`: Closed-form CRPS integral on a piecewise-linear
       interior Riemann-bar segment.
    8. `crps_lomax_wing`: Closed-form CRPS integral on a heavy-tailed Lomax
       power-law exterior wing.
    9. `positive_affine_predictive`: Context-only positive affine pushforward
       density normalization, CDF/quantile equivariance, +log B NLL Jacobian
       shift, KL invariance, and CRPS linear scaling.
   10. `dyadic_anchor_simplex`: Division-free M = 2^24 dyadic anchor strict
       monotonicity, cell positivity (d_i >= 1), exact mass conservation, and
       sub-ticket rounding bound (matching `pfn_kernels::positive_endpoint`).
   11. `unique_ticket`: Unique cell ticket ownership and exact cell ticket
       cardinality (matching `pfn_kernels::owns_ticket` & `mass_delta`).
   12. `dyadic_order_rank`: Exact agreement between integer shift-based conformal
       rank and `CascadeVNext.Conformal.orderRank` (matching `conformal_rank`).
   13. `integer_tv_iff`: Exact division-free integer Total Variation certificate
       equivalence `B * D <= 2 * A * S * Z <-> TV(N/Z, Q/S) <= A / B`
       (matching `pfn_kernels::{tv_term, tv_accept}`).
   14. `omitted_family_tv`: Certified omitted-family posterior mixture Total
       Variation bound `TV(p, q) <= eps + (1 - eps) * U / (L + U)`.
   15. `balanced_coupling_preserves_marginals`: Exact ticket-level positivity,
       row conservation, and marginal preservation of `BalancedCoupling`.

  FROZEN SPEC: Proofs live in `CascadeVNext.PriorFittedNetwork`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Cascade.Specs.EnginePhase1Spec

noncomputable section

namespace CascadeVNext.PriorFittedNetworkSpec

open Real MeasureTheory
open scoped BigOperators

/-- Dyadic probability ticket denominator `M = 2^24 = 16_777_216`. -/
def dyadicM : ℕ := 2 ^ 24

/-- Finite total variation distance `1/2 ∑_i |p_i - q_i|`. -/
def finiteTv {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, |p i - q i|

/-- Discrete cross-entropy `∑_i p_i (-log q_i)` (automatically `0` on `p_i = 0`). -/
def discreteCE {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * (-Real.log (q i))

/-- Discrete Shannon entropy `∑_i p_i (-log p_i)`. -/
def discreteEntropy {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * (-Real.log (p i))

/-- Discrete forward KL divergence `∑_i p_i log(p_i / q_i)`. -/
def discreteKL {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * Real.log (p i / q i)

/-- PFN-1: Multi-context predictive cross-entropy KL decomposition and strict propriety.
Across a finite/discrete distribution `ρ` over contexts `c : Fin C`, the expected predictive
cross-entropy equals conditional Shannon entropy plus expected forward KL divergence,
is minimized by the true posterior predictive `p`, and attains equality iff `q c = p c`
at every positive-weight context `ρ c > 0`. -/
def conditional_log_score : Prop :=
  ∀ {C K : ℕ} (ρ : Fin C → ℝ) (p q : Fin C → Fin K → ℝ),
    (∀ c, 0 ≤ ρ c) →
    (∑ c, ρ c = 1) →
    (∀ c i, 0 ≤ p c i) →
    (∀ c, ∑ i, p c i = 1) →
    (∀ c i, 0 < q c i) →
    (∀ c, ∑ i, q c i = 1) →
    let risk (r : Fin C → Fin K → ℝ) : ℝ := ∑ c, ρ c * discreteCE (p c) (r c)
    let baseEntropy : ℝ := ∑ c, ρ c * discreteEntropy (p c)
    let expectedKL : ℝ := ∑ c, ρ c * discreteKL (p c) (q c)
    risk q = baseEntropy + expectedKL ∧
    baseEntropy ≤ risk q ∧
    (risk q = baseEntropy ↔ ∀ c, 0 < ρ c → ∀ i, p c i = q c i)

/-- PFN-2: Set-equivariant context aggregation, attention, query equivariance, and
zero query-to-query marginal leakage. -/
def set_predict_equivariant : Prop :=
  ∀ {Row X Out : Type} {n R m : ℕ}
    (embed : Row → ℝ)
    (score : ℝ → X → Row → ℝ)
    (val : ℝ → X → Row → ℝ)
    (gate : ℝ → Fin R → ℝ)
    (emit : ℝ → X → ℝ → Fin R → Out),
    let summary (D : Fin n → Row) : ℝ := ∑ i : Fin n, embed (D i)
    let attn (D : Fin n → Row) (x : X) : ℝ :=
      if n = 0 then 0
      else
        (∑ i : Fin n, Real.exp (score (summary D) x (D i)) * val (summary D) x (D i)) /
        (∑ i : Fin n, Real.exp (score (summary D) x (D i)))
    let predictOne (D : Fin n → Row) (x : X) (r : Fin R) : Out :=
      emit (summary D) x (attn D x) r
    let predictBatch {k : ℕ} (D : Fin n → Row) (xs : Fin k → X) : Fin k → Fin R → Out :=
      fun j r => predictOne D (xs j) r
    -- (a) Context row-permutation invariance of gate and every query emission
    (∀ (D : Fin n → Row) (σ : Equiv.Perm (Fin n)) (x : X) (r : Fin R),
      gate (summary (D ∘ σ)) r = gate (summary D) r ∧
      predictOne (D ∘ σ) x r = predictOne D x r) ∧
    -- (b) Query reindexing / subset selection equivariance (zero query-to-query leakage)
    (∀ {k : ℕ} (D : Fin n → Row) (xs : Fin m → X) (e : Fin k → Fin m),
      predictBatch D (xs ∘ e) = (predictBatch D xs) ∘ e) ∧
    -- (c) Simultaneous permutation invariance of the joint conditional mixture density
    (∀ (α : Fin R → ℝ) (q : Fin R → X → ℝ → ℝ) (xs : Fin m → X) (ys : Fin m → ℝ)
       (τ : Equiv.Perm (Fin m)),
      (∑ r : Fin R, α r * ∏ j : Fin m, q r (xs (τ j)) (ys (τ j))) =
      (∑ r : Fin R, α r * ∏ j : Fin m, q r (xs j) (ys j)))

/-- PFN-3: Projectivity and exact subset marginalization of the R-state De Finetti
epistemic mixture over discrete/binned or measurable event cylinder sets. -/
def epistemic_projective : Prop :=
  ∀ {R m K : ℕ} (α : Fin R → ℝ) (q : Fin R → Fin m → Fin K → ℝ),
    (∀ r, 0 ≤ α r) →
    (∑ r, α r = 1) →
    (∀ r j i, 0 ≤ q r j i) →
    (∀ r j, ∑ i, q r j i = 1) →
    let joint (y : Fin m → Fin K) : ℝ := ∑ r : Fin R, α r * ∏ j : Fin m, q r j (y j)
    -- (a) Nonnegativity and exact normalization over the full Cartesian product `(Fin m → Fin K)`
    ((∀ y, 0 ≤ joint y) ∧ (∑ y : Fin m → Fin K, joint y = 1)) ∧
    -- (b) Exact cylinder marginalization for any subset `S : Finset (Fin m)` and events `E j`
    (∀ (S : Finset (Fin m)) (E : Fin m → Finset (Fin K)),
      (∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K => ∀ j ∈ S, y j ∈ E j), joint y) =
      ∑ r : Fin R, α r * ∏ j ∈ S, (∑ i ∈ E j, q r j i)) ∧
    -- (c) Exact single-coordinate marginal collapse `q_j(i) = ∑_r α_r q_{r,j}(i)`
    (∀ (j₀ : Fin m) (i₀ : Fin K),
      (∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K => y j₀ = i₀), joint y) =
      ∑ r : Fin R, α r * q r j₀ i₀)

/-- PFN-4: Off-diagonal cross-query covariance and exact `O(mR)` linear-functional variance
decomposition for `DeFinettiEpistemicPFN` (governing cumulative causal lift and spend contrasts). -/
def epistemic_covariance_sum : Prop :=
  ∀ {R m : ℕ} (α : Fin R → ℝ) (μ v : Fin R → Fin m → ℝ) (a : Fin m → ℝ),
    (∀ r, 0 ≤ α r) →
    (∑ r, α r = 1) →
    (∀ r j, 0 ≤ v r j) →
    let μBar (j : Fin m) : ℝ := ∑ r : Fin R, α r * μ r j
    let varCoord (j : Fin m) : ℝ :=
      (∑ r : Fin R, α r * (v r j + (μ r j) ^ 2)) - (μBar j) ^ 2
    let crossMoment (j k : Fin m) : ℝ :=
      if j = k then ∑ r : Fin R, α r * (v r j + (μ r j) ^ 2)
      else ∑ r : Fin R, α r * (μ r j * μ r k)
    let covCoord (j k : Fin m) : ℝ := crossMoment j k - μBar j * μBar k
    let varLinear : ℝ :=
      (∑ j : Fin m, ∑ k : Fin m, a j * a k * crossMoment j k) -
      (∑ j : Fin m, a j * μBar j) ^ 2
    -- (a) Off-diagonal covariance equals `Cov_α(μ_{r,j}, μ_{r,k})`
    (∀ j k : Fin m, j ≠ k →
      covCoord j k = (∑ r : Fin R, α r * (μ r j * μ r k)) - μBar j * μBar k ∧
      covCoord j k = ∑ r : Fin R, α r * ((μ r j - μBar j) * (μ r k - μBar k))) ∧
    -- (b) Fast `O(mR)` linear-functional variance formula
    (varLinear =
      (∑ j : Fin m, (a j) ^ 2 * (∑ r : Fin R, α r * v r j)) +
      (∑ r : Fin R, α r * (∑ j : Fin m, a j * (μ r j - μBar j)) ^ 2)) ∧
    -- (c) Equivalent decomposition into marginal variances plus off-diagonal epistemic covariances
    (varLinear =
      (∑ j : Fin m, (a j) ^ 2 * varCoord j) +
      (∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, a j * a k * covCoord j k))

/-- Shared-grid continuous Riemann-Bar + Lomax power-law heavy-tail parameters. -/
structure BarSpec (J : ℕ) where
  hJ : 0 < J
  b : Fin (J + 1) → ℝ
  hb : StrictMono b
  w : Fin (J + 2) → ℝ
  hw_pos : ∀ i, 0 < w i
  hw_sum : ∑ i : Fin (J + 2), w i = 1
  lamL : ℝ
  lamR : ℝ
  hlamL : 0 < lamL
  hlamR : 0 < lamR
  nuL : ℕ
  nuR : ℕ
  hnuL : 2 ≤ nuL
  hnuR : 2 ≤ nuR

/-- Lomax survival `T(d) = ((1 + d / λ)^ν)⁻¹` for `d ≥ 0`. -/
def lomaxSurv (lam : ℝ) (nu : ℕ) (d : ℝ) : ℝ :=
  ((1 + d / lam) ^ nu)⁻¹

/-- Lomax tail density `g(d) = (ν / λ) ((1 + d / λ)^(ν + 1))⁻¹` for `d ≥ 0`. -/
def lomaxPdf (lam : ℝ) (nu : ℕ) (d : ℝ) : ℝ :=
  ((nu : ℝ) / lam) * ((1 + d / lam) ^ (nu + 1))⁻¹

/-- Prefix cumulative cell probability `P_k = ∑_{i < k} w_i` for `k ≤ J + 2`. -/
def barPrefix {J : ℕ} (B : BarSpec J) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (J + 2) => (i : ℕ) < k), B.w i

/-- Continuous Riemann-bar + Lomax heavy-tail density `f_B(u)` on `ℝ`. -/
def barDensity {J : ℕ} (B : BarSpec J) (u : ℝ) : ℝ :=
  let L := B.b ⟨0, Nat.zero_lt_succ J⟩
  let U := B.b ⟨J, Nat.lt_succ_self J⟩
  if u < L then
    B.w ⟨0, by omega⟩ * lomaxPdf B.lamL B.nuL (L - u)
  else if hU : U ≤ u then
    B.w ⟨J + 1, by omega⟩ * lomaxPdf B.lamR B.nuR (u - U)
  else
    ∑ i : Fin J,
      if B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ u ∧ u < B.b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then
        B.w ⟨i.1 + 1, by omega⟩ /
          (B.b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      else 0

/-- Continuous Riemann-bar + Lomax heavy-tail CDF `F_B(u)` on `ℝ`. -/
def barCdf {J : ℕ} (B : BarSpec J) (u : ℝ) : ℝ :=
  let L := B.b ⟨0, Nat.zero_lt_succ J⟩
  let U := B.b ⟨J, Nat.lt_succ_self J⟩
  if u < L then
    B.w ⟨0, by omega⟩ * lomaxSurv B.lamL B.nuL (L - u)
  else if U ≤ u then
    1 - B.w ⟨J + 1, by omega⟩ * lomaxSurv B.lamR B.nuR (u - U)
  else
    ∑ i : Fin J,
      if B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ u ∧ u < B.b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then
        barPrefix B (i.1 + 1) +
          B.w ⟨i.1 + 1, by omega⟩ *
            (u - B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩) /
            (B.b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      else 0

/-- Closed-form inverse CDF `Q_B(p)` on `(0, 1)`. -/
def barQuantile {J : ℕ} (B : BarSpec J) (p : ℝ) : ℝ :=
  let L := B.b ⟨0, Nat.zero_lt_succ J⟩
  let U := B.b ⟨J, Nat.lt_succ_self J⟩
  let pL := B.w ⟨0, by omega⟩
  let pR := B.w ⟨J + 1, by omega⟩
  if p < pL then
    L - B.lamL * ((pL / p) ^ ((1 : ℝ) / (B.nuL : ℝ)) - 1)
  else if 1 - pR ≤ p then
    U + B.lamR * ((pR / (1 - p)) ^ ((1 : ℝ) / (B.nuR : ℝ)) - 1)
  else
    ∑ i : Fin J,
      if barPrefix B (i.1 + 1) ≤ p ∧ p < barPrefix B (i.1 + 2) then
        B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
          (B.b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - B.b ⟨i.1, Nat.lt_succ_of_lt i.2⟩) *
            (p - barPrefix B (i.1 + 1)) / B.w ⟨i.1 + 1, by omega⟩
      else 0

/-- Disjoint cell sets `B_0 = (-∞, b_0)`, `B_{i+1} = [b_i, b_{i+1})`, `B_{J+1} = [b_J, ∞)`. -/
def barCell {J : ℕ} (B : BarSpec J) (k : Fin (J + 2)) : Set ℝ :=
  if hk0 : k.1 = 0 then
    Set.Iio (B.b ⟨0, Nat.zero_lt_succ J⟩)
  else if hkR : k.1 = J + 1 then
    Set.Ici (B.b ⟨J, Nat.lt_succ_self J⟩)
  else
    have hi : k.1 - 1 < J := by omega
    Set.Ico (B.b ⟨k.1 - 1, Nat.lt_succ_of_lt hi⟩) (B.b ⟨k.1, by omega⟩)

/-- PFN-5: Full continuous law of the shared-grid Riemann-Bar + Lomax heavy-tail head:
unique cell partition, strict positivity, integrability, exact cell masses `∫_{B_k} f = w_k`,
unit total integral, `F(u) = ∫_{(-∞, u]} f`, strict increase and continuity of `F`,
and exact quantile inversion `F(Q(p)) = p` and `Q(p) ≤ u ↔ p ≤ F(u)` on `(0, 1)`. -/
def bar_law : Prop :=
  ∀ {J : ℕ} (B : BarSpec J),
    (∀ u : ℝ, ∃! k : Fin (J + 2), u ∈ barCell B k) ∧
    (∀ u : ℝ, 0 < barDensity B u) ∧
    Integrable (barDensity B) ∧
    (∀ k : Fin (J + 2), ∫ u in barCell B k, barDensity B u = B.w k) ∧
    (∫ u : ℝ, barDensity B u = 1) ∧
    (∀ u : ℝ, barCdf B u = ∫ t in Set.Iic u, barDensity B t) ∧
    StrictMono (barCdf B) ∧
    Continuous (barCdf B) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      barCdf B (barQuantile B p) = p ∧
      ∀ u : ℝ, (barQuantile B p ≤ u ↔ p ≤ barCdf B u))

/-- PFN-6: Partition cross-entropy and KL regret decomposition into discrete cell-mass KL
plus within-cell conditional resolution KL over an arbitrary measurable space. -/
def partition_log_regret : Prop :=
  ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) {K : ℕ}
    (cell : Fin K → Set E) (f : E → ℝ) (w : Fin K → ℝ) (g : Fin K → E → ℝ),
    (∀ i, MeasurableSet (cell i)) →
    Pairwise (fun i j => Disjoint (cell i) (cell j)) →
    (⋃ i : Fin K, cell i) = Set.univ →
    (∀ x, 0 ≤ f x) →
    Integrable f μ →
    (∫ x, f x ∂μ = 1) →
    (∀ i, 0 < w i) →
    (∑ i, w i = 1) →
    (∀ i x, 0 ≤ g i x) →
    (∀ i x, x ∉ cell i → g i x = 0) →
    (∀ i, Integrable (g i) μ) →
    (∀ i, ∫ x in cell i, g i x ∂μ = 1) →
    let p (i : Fin K) : ℝ := ∫ x in cell i, f x ∂μ
    let q (x : E) : ℝ := ∑ i : Fin K, w i * g i x
    (∀ i, IntegrableOn (fun x => f x * (-Real.log (g i x))) (cell i) μ) →
    Integrable (fun x => f x * (-Real.log (f x))) μ →
    Integrable (fun x => f x * (-Real.log (q x))) μ →
    Integrable (fun x => f x * Real.log (f x / q x)) μ →
    (∀ i x, x ∈ cell i → f x ≠ 0 → g i x ≠ 0) →
    (∫ x, f x * (-Real.log (q x)) ∂μ =
      (∑ i : Fin K, p i * (-Real.log (p i))) +
      (∑ i : Fin K, p i * Real.log (p i / w i)) +
      (∑ i : Fin K, ∫ x in cell i, f x * (-Real.log (g i x)) ∂μ)) ∧
    (∫ x, f x * Real.log (f x / q x) ∂μ =
      (∑ i : Fin K, p i * Real.log (p i / w i)) +
      (∑ i : Fin K,
        if p i = 0 then 0
        else p i * ∫ x in cell i, (f x / p i) * Real.log ((f x / p i) / g i x) ∂μ))

/-- PFN-7: Closed-form CRPS integral on a piecewise-linear interior Riemann-bar segment. -/
def crps_linear_piece : Prop :=
  ∀ (a b uF vF ind : ℝ),
    a ≤ b →
    let F (z : ℝ) : ℝ := if a = b then uF else uF + (vF - uF) * (z - a) / (b - a)
    ∫ z in a..b, (F z - ind) ^ 2 =
      (b - a) * ((uF - ind) ^ 2 + (uF - ind) * (vF - ind) + (vF - ind) ^ 2) / 3

/-- Closed-form Lomax wing CRPS value `W(p, λ, ν, x)`. -/
def crpsLomaxWingVal (p lam : ℝ) (nu : ℕ) (x : ℝ) : ℝ :=
  (p ^ 2 * lam) / ((2 * (nu : ℝ)) - 1) + x -
    (2 * p * lam / ((nu : ℝ) - 1)) * (1 - ((1 + x / lam) ^ (nu - 1))⁻¹)

/-- PFN-8: Closed-form CRPS integral on a heavy-tailed Lomax exterior wing `(0, ∞)`. -/
def crps_lomax_wing : Prop :=
  ∀ (p lam : ℝ) (nu : ℕ) (x : ℝ),
    0 ≤ p →
    p ≤ 1 →
    0 < lam →
    2 ≤ nu →
    0 ≤ x →
    let integrand (d : ℝ) : ℝ := (p * lomaxSurv lam nu d - if d < x then 1 else 0) ^ 2
    IntegrableOn integrand (Set.Ioi 0) ∧
    ∫ d in Set.Ioi 0, integrand d = crpsLomaxWingVal p lam nu x

/-- PFN-9: Context-only positive affine response standardization pushforward `T(u) = A + B u`
(`B > 0`): inverse identities, density normalization, CDF invariance, quantile equivariance,
`+log B` NLL shift, KL invariance, and CRPS linear scaling. -/
def positive_affine_predictive : Prop :=
  ∀ (A B : ℝ),
    0 < B →
    let T (u : ℝ) : ℝ := A + B * u
    let Tinv (y : ℝ) : ℝ := (y - A) / B
    let push (f : ℝ → ℝ) (y : ℝ) : ℝ := f (Tinv y) / B
    (∀ u, Tinv (T u) = u) ∧
    (∀ y, T (Tinv y) = y) ∧
    (∀ f : ℝ → ℝ, Integrable f → (∫ u, f u = 1) →
      Integrable (push f) ∧ ∫ y, push f y = 1) ∧
    (∀ (f : ℝ → ℝ) (u : ℝ), Integrable f →
      ∫ y in Set.Iic (T u), push f y = ∫ t in Set.Iic u, f t) ∧
    (∀ (F : ℝ → ℝ) (q p u : ℝ),
      (q ≤ u ↔ p ≤ F u) → (T q ≤ T u ↔ p ≤ F (Tinv (T u)))) ∧
    (∀ (f : ℝ → ℝ) (u : ℝ), 0 < f u →
      -Real.log (push f (T u)) = -Real.log (f u) + Real.log B) ∧
    (∀ (f g : ℝ → ℝ),
      Integrable (fun u => f u * Real.log (f u / g u)) →
      ∫ y, push f y * Real.log (push f y / push g y) =
        ∫ u, f u * Real.log (f u / g u)) ∧
    (∀ (F : ℝ → ℝ) (u : ℝ),
      let Fpush (y : ℝ) : ℝ := F (Tinv y)
      Integrable (fun z => (F z - if u ≤ z then 1 else 0) ^ 2) →
      ∫ y, (Fpush y - if T u ≤ y then 1 else 0) ^ 2 =
        B * ∫ z, (F z - if u ≤ z then 1 else 0) ^ 2)

/-- Dyadic anchor `A_i = i + ((M - K) * c) / M` matching `pfn_kernels::positive_endpoint`. -/
def dyadicAnchor (K i c : ℕ) : ℕ :=
  i + ((dyadicM - K) * c) / dyadicM

/-- PFN-10: Dyadic `M = 2^24` division-free strictly-positive simplex projection:
boundary exactness `A_0 = 0`, `A_K = M`, strict step `A_i + 1 ≤ A_{i+1} ≤ M`,
positivity `1 ≤ d_i`, exact mass conservation `∑_{i < K} d_i = M`, and sub-ticket error `< M`. -/
def dyadic_anchor_simplex : Prop :=
  ∀ (K : ℕ) (C : ℕ → ℕ),
    1 ≤ K →
    K ≤ dyadicM →
    C 0 = 0 →
    C K = dyadicM →
    (∀ i, i < K → C i ≤ C (i + 1)) →
    let A (i : ℕ) : ℕ := dyadicAnchor K i (C i)
    let d (i : ℕ) : ℕ := A (i + 1) - A i
    A 0 = 0 ∧
    A K = dyadicM ∧
    (∀ i, i < K → A i + 1 ≤ A (i + 1) ∧ A (i + 1) ≤ dyadicM) ∧
    (∀ i, i < K → 1 ≤ d i) ∧
    (∑ i ∈ Finset.range K, d i = dyadicM) ∧
    (∀ i, i < K →
      |((dyadicM : ℤ) * (d i : ℤ)) -
        ((dyadicM : ℤ) + ((dyadicM - K : ℕ) : ℤ) * ((C (i + 1) - C i : ℕ) : ℤ))| <
        (dyadicM : ℤ))

/-- PFN-11: Unique ticket ownership and exact ticket cardinality for any strictly increasing
anchor table with `A_0 = 0` and `A_K = M` (matching `pfn_kernels::owns_ticket`). -/
def unique_ticket : Prop :=
  ∀ {K : ℕ} (A : ℕ → ℕ),
    A 0 = 0 →
    A K = dyadicM →
    (∀ i, i < K → A i < A (i + 1)) →
    (∀ t, t < dyadicM → ∃! i : Fin K, A i.1 ≤ t ∧ t < A (i.1 + 1)) ∧
    (∀ i : Fin K, (Finset.Ico (A i.1) (A (i.1 + 1))).card = A (i.1 + 1) - A i.1)

/-- PFN-12: Exact identity between integer shift-based conformal rank
`(n + 1) - ((n + 1) * a) / M` and `CascadeVNext.Conformal.orderRank n (a / M)`. -/
def dyadic_order_rank : Prop :=
  ∀ (n a : ℕ),
    1 ≤ n →
    n < 2 ^ 32 →
    0 < a →
    a < dyadicM →
    let k : ℕ := (n + 1) - ((n + 1) * a) / dyadicM
    k = CascadeVNext.Conformal.orderRank n ((a : ℝ) / (dyadicM : ℝ)) ∧
    1 ≤ k ∧
    k ≤ n + 1

/-- PFN-13: Exact division-free integer Total Variation certificate equivalence
`B * D ≤ 2 * A * S * Z ↔ TV(N/Z, Q/S) ≤ A / B` (matching `pfn_kernels::{tv_term, tv_accept}`). -/
def integer_tv_iff : Prop :=
  ∀ {K : ℕ} (N Q : Fin K → ℕ) (A B : ℕ),
    let Z : ℕ := ∑ i : Fin K, N i
    let S : ℕ := ∑ i : Fin K, Q i
    let D : ℕ := ∑ i : Fin K, Nat.dist (S * N i) (Q i * Z)
    let p (i : Fin K) : ℝ := (N i : ℝ) / (Z : ℝ)
    let q (i : Fin K) : ℝ := (Q i : ℝ) / (S : ℝ)
    0 < Z →
    0 < S →
    0 < B →
    finiteTv p q = (D : ℝ) / (2 * (S : ℝ) * (Z : ℝ)) ∧
    (B * D ≤ 2 * A * S * Z ↔ finiteTv p q ≤ (A : ℝ) / (B : ℝ))

/-- PFN-14: Certified omitted-family posterior mixture Total Variation bound
`TV(p, p_R) ≤ U / (L + U)` and `TV(p, q) ≤ ε + (1 - ε) * U / (L + U)`. -/
def omitted_family_tv : Prop :=
  ∀ {K : ℕ} (pR pO q : Fin K → ℝ) (L U z u eps : ℝ),
    (∀ i, 0 ≤ pR i) →
    (∑ i, pR i = 1) →
    (∀ i, 0 ≤ pO i) →
    (∑ i, pO i = 1) →
    (∀ i, 0 ≤ q i) →
    (∑ i, q i = 1) →
    0 < L →
    L ≤ z →
    0 ≤ u →
    u ≤ U →
    0 ≤ eps →
    eps ≤ 1 →
    finiteTv pR q ≤ eps →
    let p (i : Fin K) : ℝ := (z * pR i + u * pO i) / (z + u)
    (∀ i, 0 ≤ p i) ∧
    (∑ i, p i = 1) ∧
    finiteTv p pR ≤ U / (L + U) ∧
    finiteTv p q ≤ eps + (1 - eps) * (U / (L + U))

/-- Interval overlap count `|[s * W, (s + 1) * W) ∩ [B_i, B_{i+1})|` for `BalancedCoupling`. -/
def balancedOverlap (W s lo hi : ℕ) : ℕ :=
  min ((s + 1) * W) hi - max (s * W) lo

/-- PFN-15: Exact ticket-level positivity, row conservation, and marginal preservation
of `BalancedCoupling` across `R > 0` ordered epistemic states. -/
def balanced_coupling_preserves_marginals : Prop :=
  ∀ {R K M : ℕ} (d w : Fin K → ℕ) (σ : Equiv.Perm (Fin R)),
    0 < R →
    (∀ i, 1 ≤ d i) →
    (∑ i : Fin K, d i = M) →
    (∀ i, w i ≤ d i - 1) →
    let W : ℕ := ∑ i : Fin K, w i
    let Bpref (k : ℕ) : ℕ :=
      R * ∑ i ∈ Finset.univ.filter (fun i : Fin K => (i : ℕ) < k), w i
    let D (r : Fin R) (i : Fin K) : ℕ :=
      d i - w i + balancedOverlap W (σ r).1 (Bpref i.1) (Bpref (i.1 + 1))
    (∀ r i, 1 ≤ D r i) ∧
    (∀ r, ∑ i : Fin K, D r i = M) ∧
    (∀ i, ∑ r : Fin R, D r i = R * d i)

end CascadeVNext.PriorFittedNetworkSpec
