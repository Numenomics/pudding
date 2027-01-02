/-!
# `NumenomicsPlan.SbiEscalationRef` — Layer 2 Zero-Mathlib Contracts for Self-Consistency Uniqueness, Defensive `TSNPE` Truncation Bounds, Frozen-Proposal Stationarity, and SBI-to-MCMC Escalation

Pure, computable Lean 4 discrete algebraic theorems and declared-metadata admission checkers with
**zero Mathlib dependencies** and zero module imports, formalizing four invariants for
diagnostic-gated SBI-to-MCMC/SMC escalation and multi-round sequential SBI:

1. **Part 1 — Finite-State Self-Consistency Uniqueness & Mode-Miss Counterexample:**
   Proves over exact positive natural-number distributions `(p, q)` with equal total mass that if
   the cross-multiplied density ratio `p_i / q_i` is constant across all states (`∀ i, p_i * q0 = p0 * q_i`),
   then `p_i = q_i` for every state (`sc_zero_spread_implies_exact_posterior`), AND exhibits an
   explicit 2-state bimodal counterexample where a unimodal proposal missing mode 2 has zero
   within-support log-ratio spread yet strictly positive L1 discrepancy (`sc_mode_miss_counterexample`).
2. **Part 2 — Exact Discrete `TSNPE` Truncation Error Identity & Defensive-Mixture Support Recovery:**
   Proves exact mass conservation (`tsnpe_mass_conservation`), proves the exact cross-multiplied
   L1 discrepancy between the HPD-truncated posterior `p_r` and the true posterior `p` equals
   `2 * keptMass * droppedMass` (`tsnpe_l1_exact`, corresponding under normalization by
   `2 * totalMass * keptMass` to `TV(p_r, p) = droppedMass / totalMass`), and proves that
   defensive prior mixing (`0 < beta ≤ scale`) preserves strictly positive support on every
   positive-prior state (`defensive_tsnpe_pos_support`) with bounded weight ratio `scale / beta`
   (`defensive_tsnpe_weight_bound`).
3. **Part 3 — Non-Frozen Adaptation Counterexample & Frozen Proposal Stationarity:**
   Exhibits an explicit 2-state finite Markov chain with uniform target `π` where a state-dependent
   (non-frozen) proposal without Metropolis correction breaks `π`-stationarity
   (`nonfrozen_imh_breaks_stationarity`), alongside exact stationarity when a frozen proposal
   matches `π` (`frozen_imh_preserves_stationarity`), plus the zero-error bound on escalated
   branches (`escalation_error_zero_when_escalated`).
4. **Part 4 — Declared Metadata Admission Checker for SBI Escalation (`checkSbiEscalationContract`):**
   Audits declared flags for Tier-1 OOD status, Tier-2 Vehtari PSIS `k_hat`, explicit likelihood
   availability, frozen-transport typestate, heavy-tail base dominance, cross-fitted bridge
   proposals, and positive defensive `TSNPE` mixing `beta`, proving `Except.ok () ↔ Prop`
   soundness (`checkSbiEscalationContract_sound`) and targeted rejection theorems.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiEscalationRef

/-! ## Part 1: Finite-State Self-Consistency Uniqueness & Mode-Miss Counterexample -/

/-- Sum of target weights `p_i` in a paired finite-state table `(p_i, q_i)`. -/
def pairSumFst : List (Nat × Nat) → Nat
  | [] => 0
  | (p, _) :: rest => p + pairSumFst rest

/-- Sum of proposal weights `q_i` in a paired finite-state table `(p_i, q_i)`. -/
def pairSumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | (_, q) :: rest => q + pairSumSnd rest

private theorem sc_sum_cross :
    ∀ (xs : List (Nat × Nat)) (p0 q0 : Nat),
      (∀ x ∈ xs, x.1 * q0 = p0 * x.2) →
      pairSumFst xs * q0 = p0 * pairSumSnd xs
  | [], _, _, _ => by simp [pairSumFst, pairSumSnd]
  | (p, q) :: rest, p0, q0, h => by
    have hHead : p * q0 = p0 * q := h (p, q) (by simp)
    have hTail := sc_sum_cross rest p0 q0 (fun x hx => h x (by simp [hx]))
    simp only [pairSumFst, pairSumSnd, Nat.add_mul, Nat.mul_add]
    omega

/-- Finite-state Self-Consistency uniqueness: if normalized finite distributions `(p, q)` have
equal positive total mass (`S > 0`) and constant cross-multiplied density ratio `p_i * q0 = p0 * q_i`
for every state `i` (with positive anchor `q0 > 0`), then `p_i = q_i` on every state. -/
theorem sc_zero_spread_implies_exact_posterior
    (xs : List (Nat × Nat)) (p0 q0 : Nat)
    (hQ0 : 0 < q0)
    (hNorm : pairSumFst xs = pairSumSnd xs)
    (hMassPos : 0 < pairSumSnd xs)
    (hConst : ∀ x ∈ xs, x.1 * q0 = p0 * x.2) :
    ∀ x ∈ xs, x.1 = x.2 := by
  have hSum := sc_sum_cross xs p0 q0 hConst
  rw [hNorm] at hSum
  have hEq0 : q0 = p0 := by
    have hmul : pairSumSnd xs * q0 = pairSumSnd xs * p0 := by
      rw [hSum, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hMassPos hmul
  intro x hx
  have hxi := hConst x hx
  rw [← hEq0, Nat.mul_comm q0 x.2] at hxi
  exact Nat.eq_of_mul_eq_mul_right hQ0 hxi

/-- Absolute difference of two natural numbers `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Total L1 discrepancy `∑ |p_i - q_i|` across a paired finite-state table. -/
def pairL1 : List (Nat × Nat) → Nat
  | [] => 0
  | (p, q) :: rest => natAbsDiff p q + pairL1 rest

/-- Mode-miss counterexample: on a 2-state bimodal target `p = [1, 1]` and unimodal proposal
`q = [2, 0]` (equal total mass `2`, missing mode 2), the cross-multiplied ratio `p_i / q_i` is
identically constant (`1/2`) on the proposal's support `{x | x.2 > 0}`, yet `pairL1 = 2 > 0`
(normalized `TV = 1/2`). -/
theorem sc_mode_miss_counterexample :
    let xs : List (Nat × Nat) := [(1, 2), (1, 0)]
    pairSumFst xs = pairSumSnd xs ∧
    (∀ x ∈ xs, 0 < x.2 → x.1 * 2 = 1 * x.2) ∧
    pairL1 xs = 2 := by
  decide

/-! ## Part 2: Exact Discrete `TSNPE` Truncation Error Identity & Defensive Mixing -/

/-- Total target mass `T = ∑ m_i`. -/
def totalMass : List (Bool × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m + totalMass rest

/-- Mass retained inside the HPD truncation region `K = ∑_{i ∈ S_r} m_i`. -/
def keptMass : List (Bool × Nat) → Nat
  | [] => 0
  | (true, m) :: rest => m + keptMass rest
  | (false, _) :: rest => keptMass rest

/-- Mass amputated outside the HPD truncation region `D = ∑_{i ∉ S_r} m_i`. -/
def droppedMass : List (Bool × Nat) → Nat
  | [] => 0
  | (true, _) :: rest => droppedMass rest
  | (false, m) :: rest => m + droppedMass rest

theorem tsnpe_mass_conservation :
    ∀ xs : List (Bool × Nat), keptMass xs + droppedMass xs = totalMass xs
  | [] => rfl
  | (true, m) :: rest => by
    have ih := tsnpe_mass_conservation rest
    simp only [keptMass, droppedMass, totalMass]; omega
  | (false, m) :: rest => by
    have ih := tsnpe_mass_conservation rest
    simp only [keptMass, droppedMass, totalMass]; omega

/-- Cross-multiplied L1 discrepancy `∑_i |(p_r,i - p_i) * T * K|` where `p_r,i = m_i / K` on
`S_r` and `0` outside, and `p_i = m_i / T` everywhere. -/
def tsnpeScaledL1Aux (T K : Nat) : List (Bool × Nat) → Nat
  | [] => 0
  | (true, m) :: rest => natAbsDiff (m * T) (m * K) + tsnpeScaledL1Aux T K rest
  | (false, m) :: rest => m * K + tsnpeScaledL1Aux T K rest

private theorem tsnpeScaledL1Aux_eq (T K : Nat) (hLe : K ≤ T) :
    ∀ xs : List (Bool × Nat),
      tsnpeScaledL1Aux T K xs = keptMass xs * (T - K) + droppedMass xs * K
  | [] => by simp [tsnpeScaledL1Aux, keptMass, droppedMass]
  | (true, m) :: rest => by
    have ih := tsnpeScaledL1Aux_eq T K hLe rest
    have hmulLe : m * K ≤ m * T := Nat.mul_le_mul_left m hLe
    have hdiff : natAbsDiff (m * T) (m * K) = m * (T - K) := by
      unfold natAbsDiff
      rw [Nat.mul_sub_left_distrib]
      split
      · omega
      · rfl
    simp only [tsnpeScaledL1Aux, keptMass, droppedMass, hdiff, ih, Nat.add_mul]
    omega
  | (false, m) :: rest => by
    have ih := tsnpeScaledL1Aux_eq T K hLe rest
    simp only [tsnpeScaledL1Aux, keptMass, droppedMass, ih, Nat.add_mul]
    omega

/-- Exact discrete `TSNPE` mode-amputation identity:
`∑_i |(p_{r,i} - p_i) * T * K| = 2 * K * D`, so dividing by `2 * T * K` yields exact
`TV(p_r, p) = D / T = p(S_r^c | y_o)`. -/
theorem tsnpe_l1_exact (xs : List (Bool × Nat)) :
    tsnpeScaledL1Aux (totalMass xs) (keptMass xs) xs = 2 * keptMass xs * droppedMass xs := by
  have hCons := tsnpe_mass_conservation xs
  have hLe : keptMass xs ≤ totalMass xs := by omega
  rw [tsnpeScaledL1Aux_eq (totalMass xs) (keptMass xs) hLe xs]
  have hSub : totalMass xs - keptMass xs = droppedMass xs := by omega
  rw [hSub, Nat.mul_comm (droppedMass xs) (keptMass xs), Nat.mul_assoc 2]
  omega

/-- Scaled defensive `TSNPE` proposal weight on a state with prior mass `m`:
`scale * m` inside `S_r` and `beta * m` outside `S_r` (`0 < beta ≤ scale`). -/
def defensiveTsnpeWeight (scale beta : Nat) (inTrunc : Bool) (m : Nat) : Nat :=
  (if inTrunc then scale else beta) * m

/-- Defensive prior mixing (`0 < beta ≤ scale`) guarantees strictly positive proposal weight on
every state with positive prior mass `m > 0`, preventing permanent mode amputation. -/
theorem defensive_tsnpe_pos_support (scale beta m : Nat) (inTrunc : Bool)
    (hBeta : 0 < beta) (hLe : beta ≤ scale) (hM : 0 < m) :
    0 < defensiveTsnpeWeight scale beta inTrunc m := by
  unfold defensiveTsnpeWeight
  cases inTrunc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_pos hBeta hM
  · simp only [↓reduceIte]
    exact Nat.mul_pos (by omega) hM

/-- Cross-multiplied importance-weight ceiling for defensive `TSNPE`: for every state,
`beta * (scale * m) ≤ scale * defensiveTsnpeWeight scale beta inTrunc m`, bounding the unnormalized
prior-to-proposal ratio by `scale / beta`. -/
theorem defensive_tsnpe_weight_bound (scale beta m : Nat) (inTrunc : Bool)
    (hLe : beta ≤ scale) :
    beta * (scale * m) ≤ scale * defensiveTsnpeWeight scale beta inTrunc m := by
  unfold defensiveTsnpeWeight
  cases inTrunc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcomm : beta * (scale * m) = scale * (beta * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm beta scale, Nat.mul_assoc]
    omega
  · simp only [↓reduceIte]
    exact Nat.mul_le_mul_right (scale * m) hLe

/-! ## Part 3: Non-Frozen Adaptation Counterexample, Frozen Stationarity & Escalation Error -/

/-- One step of a 2-state discrete Markov chain scaled by denominator `D` (row-stochastic kernel
`[[k00, k01], [k10, k11]]` acting on state weights `(pi0, pi1)`). -/
def markov2Step (pi0 pi1 k00 k01 k10 k11 : Nat) : Nat × Nat :=
  (pi0 * k00 + pi1 * k10, pi0 * k01 + pi1 * k11)

/-- Non-frozen adaptation counterexample: on uniform target `π = (1, 1)` (scaled by `D = 4`),
a state-dependent proposal `q(0, ·) = (3, 1)`, `q(1, ·) = (2, 2)` accepted without exact
state-dependent Metropolis-Hastings kernel correction produces `(5, 3) ≠ (4, 4)`, breaking
`π`-stationarity. -/
theorem nonfrozen_imh_breaks_stationarity :
    let k00 := 3; let k01 := 1
    let k10 := 2; let k11 := 2
    k00 + k01 = 4 ∧ k10 + k11 = 4 ∧
    markov2Step 1 1 k00 k01 k10 k11 ≠ (4 * 1, 4 * 1) := by
  decide

/-- Exact stationarity of a frozen independent proposal matching target `π = (a, b)`:
every row equals `(a, b)` (scaled by `D = a + b`), preserving `π K = D * π`. -/
theorem frozen_imh_preserves_stationarity (a b : Nat) :
    markov2Step a b a b a b = ((a + b) * a, (a + b) * b) := by
  unfold markov2Step
  rw [Nat.add_mul, Nat.add_mul]

/-- Two-tier escalation error decomposition: accepting amortized error `errAmort` on event
`accepted = true` and escalating to an exact oracle (`error = 0`) on `accepted = false` yields
zero error whenever escalated. -/
def twoTierError (accepted : Bool) (errAmort : Nat) : Nat :=
  if accepted then errAmort else 0

theorem escalation_error_zero_when_escalated (errAmort : Nat) :
    twoTierError false errAmort = 0 := rfl

/-! ## Part 4: Declared Metadata Admission Checker for SBI Escalation -/

inductive EscalationRoute where
  | acceptAmortized
  | psisReweight
  | escalateMcmcSmc
  | tsnpeDefensiveRound
  deriving DecidableEq, Repr, Inhabited

/-- Declared metadata descriptor for a diagnostic-gated SBI escalation decision. -/
structure SbiEscalationInput where
  oodRejected : Bool
  psisKHatX100 : Nat
  hasExplicitLikelihood : Bool
  transportFrozenBeforeSampling : Bool
  targetIsHeavyTailed : Bool
  baseIsHeavyTailed : Bool
  bridgeCrossFitted : Bool
  tsnpeDefensiveBetaX100 : Nat
  route : EscalationRoute
  deriving DecidableEq, Repr, Inhabited

def SbiEscalationValid (input : SbiEscalationInput) : Prop :=
  match input.route with
  | .acceptAmortized =>
      input.oodRejected = false ∧
      (input.hasExplicitLikelihood = true → input.psisKHatX100 ≤ 50)
  | .psisReweight =>
      input.hasExplicitLikelihood = true ∧
      input.oodRejected = false ∧
      input.psisKHatX100 ≤ 70
  | .escalateMcmcSmc =>
      input.hasExplicitLikelihood = true ∧
      input.transportFrozenBeforeSampling = true ∧
      input.bridgeCrossFitted = true ∧
      (input.targetIsHeavyTailed = true → input.baseIsHeavyTailed = true)
  | .tsnpeDefensiveRound =>
      1 ≤ input.tsnpeDefensiveBetaX100 ∧ input.tsnpeDefensiveBetaX100 ≤ 100

def checkSbiEscalationContract (input : SbiEscalationInput) : Except String Unit :=
  match input.route with
  | .acceptAmortized =>
      if input.oodRejected then
        .error "ESCALATION_ACCEPT_ON_OOD"
      else if input.hasExplicitLikelihood && input.psisKHatX100 > 50 then
        .error "ESCALATION_ACCEPT_HIGH_KHAT"
      else
        .ok ()
  | .psisReweight =>
      if !input.hasExplicitLikelihood then
        .error "ESCALATION_PSIS_REQUIRES_LIKELIHOOD"
      else if input.oodRejected then
        .error "ESCALATION_PSIS_ON_OOD"
      else if input.psisKHatX100 > 70 then
        .error "ESCALATION_PSIS_KHAT_EXCEEDS_70"
      else
        .ok ()
  | .escalateMcmcSmc =>
      if !input.hasExplicitLikelihood then
        .error "ESCALATION_MCMC_REQUIRES_LIKELIHOOD"
      else if !input.transportFrozenBeforeSampling then
        .error "ESCALATION_MCMC_UNFROZEN_TRANSPORT"
      else if !input.bridgeCrossFitted then
        .error "ESCALATION_BRIDGE_NOT_CROSS_FITTED"
      else if input.targetIsHeavyTailed && !input.baseIsHeavyTailed then
        .error "ESCALATION_LIPSCHITZ_BARRIER_LIGHT_BASE"
      else
        .ok ()
  | .tsnpeDefensiveRound =>
      if input.tsnpeDefensiveBetaX100 == 0 then
        .error "ESCALATION_TSNPE_ZERO_DEFENSIVE_BETA"
      else if input.tsnpeDefensiveBetaX100 > 100 then
        .error "ESCALATION_TSNPE_BETA_OVER_100"
      else
        .ok ()

theorem checkSbiEscalationContract_sound (input : SbiEscalationInput) :
    checkSbiEscalationContract input = .ok () ↔ SbiEscalationValid input := by
  unfold checkSbiEscalationContract SbiEscalationValid
  cases hr : input.route
  · cases hood : input.oodRejected <;> cases hlik : input.hasExplicitLikelihood <;>
      by_cases hk50 : input.psisKHatX100 ≤ 50 <;> simp [hk50] <;> omega
  · cases hlik : input.hasExplicitLikelihood <;> cases hood : input.oodRejected <;>
      by_cases hk70 : input.psisKHatX100 ≤ 70 <;> simp [hk70] <;> omega
  · cases hlik : input.hasExplicitLikelihood <;> cases hfrz : input.transportFrozenBeforeSampling <;>
      cases hbr : input.bridgeCrossFitted <;> cases htht : input.targetIsHeavyTailed <;>
      cases hbht : input.baseIsHeavyTailed <;> simp
  · by_cases hb0 : input.tsnpeDefensiveBetaX100 = 0 <;>
      by_cases hb100 : input.tsnpeDefensiveBetaX100 ≤ 100 <;>
      simp [hb0, hb100] <;> omega

theorem checkSbiEscalationContract_rejects_unfrozen_mcmc (input : SbiEscalationInput)
    (hr : input.route = .escalateMcmcSmc)
    (hUnf : input.transportFrozenBeforeSampling = false) :
    checkSbiEscalationContract input ≠ .ok () := by
  intro h
  have hv := (checkSbiEscalationContract_sound input).mp h
  unfold SbiEscalationValid at hv
  rw [hr, hUnf] at hv
  cases hv.2.1

theorem checkSbiEscalationContract_rejects_gaussian_base_heavy_target (input : SbiEscalationInput)
    (hr : input.route = .escalateMcmcSmc)
    (hT : input.targetIsHeavyTailed = true)
    (hB : input.baseIsHeavyTailed = false) :
    checkSbiEscalationContract input ≠ .ok () := by
  intro h
  have hv := (checkSbiEscalationContract_sound input).mp h
  unfold SbiEscalationValid at hv
  rw [hr, hT, hB] at hv
  have hbad := hv.2.2.2 rfl
  cases hbad

theorem checkSbiEscalationContract_rejects_high_khat_psis (input : SbiEscalationInput)
    (hr : input.route = .psisReweight)
    (hk : 70 < input.psisKHatX100) :
    checkSbiEscalationContract input ≠ .ok () := by
  intro h
  have hv := (checkSbiEscalationContract_sound input).mp h
  unfold SbiEscalationValid at hv
  rw [hr] at hv
  have hle := hv.2.2
  omega

theorem checkSbiEscalationContract_rejects_zero_beta_tsnpe (input : SbiEscalationInput)
    (hr : input.route = .tsnpeDefensiveRound)
    (hb : input.tsnpeDefensiveBetaX100 = 0) :
    checkSbiEscalationContract input ≠ .ok () := by
  intro h
  have hv := (checkSbiEscalationContract_sound input).mp h
  unfold SbiEscalationValid at hv
  rw [hr, hb] at hv
  have h1 := hv.1
  omega

end NumenomicsPlan.SbiEscalationRef
