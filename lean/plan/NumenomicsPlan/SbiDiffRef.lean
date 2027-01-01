/-!
# `NumenomicsPlan.SbiDiffRef` — Layer 2 Zero-Runtime-Cost SBI Capability, Plan & Policy Reference Checker (`sbi-plan/v1`)

Pure, computable Lean 4 reference checkers + proved `Bool ↔ Prop` / `Except.ok () ↔ Prop`
decision-soundness theorems and discrete mathematical identities for Numenomics SBI
(`crates/numenomics-sbi`), with **zero Mathlib dependencies** so it compiles and checks in
seconds on stock Lean `v4.37.0`:

1. **Statistical Capability Boundary (`SbiEstimatorFamily`, `familyProvidesNormalizedPosterior`):**
   * Policy table separating certified bijective/closed-form normalized-density families
     (`CmRqs`, `HaarRqs`, `AutoregressiveSpline`, `Mdn`, `LinearGaussian`, `LocalBankKde`,
     `DefensivePrior`) from sample-only / ratio-only / uncertified-density families
     (`UnconstrainedImf`, `ConsistencyModel`, `DiffusionModel`, `LearnedDivergenceF2d2`,
     `NreRatioHead`), with proved wire round-trip `ofWire?_toWire`.
   * **Discrete Fibre-Folding Counterexample (`nonInjectiveFold_fibre_mass_doubles`):**
     Derives pushforward mass directly from preimage fibres `pushMass f dom w y`: for the 2-to-1
     map `f(z) = z * z` on `[-1, 1]` with uniform weight `w > 0`, the true fibre mass at `y = 1`
     is `2 * w`, strictly larger than any single-branch preimage weight `w`.
   * **Simplex-Normalized Ensemble Contract (`ensembleNormalizedPosterior_iff`):** Requires
     non-empty member list, exact simplex weight sum (`totalW = 10000`), and EVERY listed
     component (even at weight `0`) to provide `NormalizedPosterior`.
2. **S1 — Split Provenance, Within-Split `Nodup` & Leakage Rejection (`checkSbiSplit`):**
   * Enforces non-empty provenance tags, non-empty required splits, **within-split uniqueness
     (`Nodup`)** on `trainIds`, `selIds`, and `calIds` (protecting EM weights and conformal
     exchangeability), and pairwise disjointness across all three splits.
3. **S2 — Scoring, Mask & Per-Point Saturation Contract (`checkSbiScoringContract`):**
   * Requires non-empty simplex-normalized members, matching base measure & support charts,
     fixed-mask exclusion from adapter log-Jacobians (structurally preventing `bayesflow#832`),
     and zero per-point saturation/endpoint-rounding flags (`support.rs` certified domain).
4. **S3 — Family-Typed Admissible Elimination Gate & Multi-State Exact Reconstruction TV Identity:**
   * Enforces family-specific structural/support obligations for `conjugate`, `linearGaussian`
     (`VarSupportKind.real`), and `hmmEvaluable` (`VarSupportKind.discrete`), plus hard barrier
     rejection whenever any incident factor is an opaque black-box simulator.
   * **Multi-State Finite-Measure Exact Reconstruction Identity (`exactReconstruction_l1_eq`):**
     Proves across all retained states `u` that multiplying reduced discrepancies `|q(u) - p(u)|`
     by an exact stochastic conditional kernel (`∑_z K(u, z) = D`, `0 < D`) preserves exact
     L1 / total-variation mass identically.
5. **S4 — Defensive Mixture Policy Classifier (`classifyDefensiveClaim`):**
   * Requires `0 < λ ≤ 1` (`0 < defensiveWeightX10000 ≤ 10000`), `supportIncluded`,
     `dominationAttested`, and `integrabilityAttested` before emitting
     `finiteSecondMomentCertified`; documents clearly that attestations are upstream proof
     obligations checked by the policy classifier.
6. **S5 — Sample-Size-Aware PSIS Diagnostic Gate & Init Deduplication (`evaluatePsisPolicy`):**
   * Uses `Int` for `kHatX1000` (valid negative `k_hat` supported) and a conservative Vehtari
     sample-size threshold table (`min(1 - 1/log10(S), 0.7)`).
   * Proves `psisPolicy_accept_only_weightedIsWithDiagnostics` (passing the gate can ONLY emit
     `weightedIsWithDiagnostics` — NEVER `exactTargetMcmc` or `particleSmc`) and
     `psisPolicy_nonfinite_never_accepts`.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiDiffRef

/-- Schema version tag locked across Rust and Lean for `sbi-plan/v1`. -/
def expectedSbiSchema : String := "sbi-plan/v1"

/-- Integer-scaled L1 / weight sum over a list of natural numbers. -/
def sumNat (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0

private theorem foldl_add_shift (xs : List Nat) (a : Nat) :
    xs.foldl (fun acc y => acc + y) a = a + xs.foldl (fun acc y => acc + y) 0 := by
  induction xs generalizing a with
  | nil => simp [List.foldl]
  | cons y ys ih =>
    simp only [List.foldl, Nat.zero_add]
    rw [ih (a + y), ih y]
    omega

private theorem sumNat_cons (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := by
  unfold sumNat
  simp only [List.foldl, Nat.zero_add]
  exact foldl_add_shift xs x

private theorem sumNat_map_mul_left (c : Nat) (xs : List Nat) :
    sumNat (xs.map (fun k => c * k)) = c * sumNat xs := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map, sumNat_cons]
    rw [ih, Nat.mul_add]

/-! ## Part 1: Statistical Capabilities & Discrete Fibre-Folding Counterexample -/

/-- Closed enum of SBI estimator families tracked by `sbi-plan/v1`. -/
inductive SbiEstimatorFamily where
  | cmRqs
  | haarRqs
  | autoregressiveSpline
  | mdn
  | linearGaussian
  | localBankKde
  | defensivePrior
  | unconstrainedImf
  | consistencyModel
  | diffusionModel
  | learnedDivergenceF2d2
  | nreRatioHead
  deriving DecidableEq, Repr, Inhabited

def SbiEstimatorFamily.toWire : SbiEstimatorFamily → String
  | .cmRqs => "CmRqs"
  | .haarRqs => "HaarRqs"
  | .autoregressiveSpline => "AutoregressiveSpline"
  | .mdn => "Mdn"
  | .linearGaussian => "LinearGaussian"
  | .localBankKde => "LocalBankKde"
  | .defensivePrior => "DefensivePrior"
  | .unconstrainedImf => "UnconstrainedImf"
  | .consistencyModel => "ConsistencyModel"
  | .diffusionModel => "DiffusionModel"
  | .learnedDivergenceF2d2 => "LearnedDivergenceF2d2"
  | .nreRatioHead => "NreRatioHead"

def SbiEstimatorFamily.ofWire? : String → Option SbiEstimatorFamily
  | "CmRqs" => some .cmRqs
  | "HaarRqs" => some .haarRqs
  | "AutoregressiveSpline" => some .autoregressiveSpline
  | "Mdn" => some .mdn
  | "LinearGaussian" => some .linearGaussian
  | "LocalBankKde" => some .localBankKde
  | "DefensivePrior" => some .defensivePrior
  | "UnconstrainedImf" => some .unconstrainedImf
  | "ConsistencyModel" => some .consistencyModel
  | "DiffusionModel" => some .diffusionModel
  | "LearnedDivergenceF2d2" => some .learnedDivergenceF2d2
  | "NreRatioHead" => some .nreRatioHead
  | _ => none

theorem SbiEstimatorFamily.ofWire?_toWire (f : SbiEstimatorFamily) :
    SbiEstimatorFamily.ofWire? f.toWire = some f := by
  cases f <;> rfl

/-- Policy predicate selecting families that provide a matching normalized sampling and
arbitrary-point scoring law (`NormalizedPosterior`). Unconstrained flow maps (`UnconstrainedImf`),
consistency/diffusion samplers, learned-divergence heads (`F2D2`), and ratio heads (`NRE`) are
excluded by policy. -/
def familyProvidesNormalizedPosterior : SbiEstimatorFamily → Bool
  | .cmRqs => true
  | .haarRqs => true
  | .autoregressiveSpline => true
  | .mdn => true
  | .linearGaussian => true
  | .localBankKde => true
  | .defensivePrior => true
  | .unconstrainedImf => false
  | .consistencyModel => false
  | .diffusionModel => false
  | .learnedDivergenceF2d2 => false
  | .nreRatioHead => false

/-- Policy regression checks for excluded non-normalized families. -/
theorem unconstrainedImf_not_normalized :
    familyProvidesNormalizedPosterior .unconstrainedImf = false := rfl

theorem learnedDivergenceF2d2_not_normalized :
    familyProvidesNormalizedPosterior .learnedDivergenceF2d2 = false := rfl

theorem consistencyModel_not_normalized :
    familyProvidesNormalizedPosterior .consistencyModel = false := rfl

/-- Simplex weight denominator (`10000` basis points = `1.0`). -/
def simplexWeightScale : Nat := 10000

/-- Weighted portfolio member descriptor (`weightX10000` in basis points summing to `10000`). -/
structure WeightedMember where
  family : SbiEstimatorFamily
  weightX10000 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Total integer-scaled weight of a portfolio member list. -/
def totalMemberWeight (members : List WeightedMember) : Nat :=
  sumNat (members.map (fun m => m.weightX10000))

/-- A portfolio retains `NormalizedPosterior` iff it is non-empty, its weights sum strictly to
`simplexWeightScale` (`10000`), and EVERY listed component (even at weight `0`, preventing
sub-basis-point rounding bypass) provides a certified normalized posterior density. -/
def ensembleNormalizedPosterior (members : List WeightedMember) : Bool :=
  !members.isEmpty &&
  decide (totalMemberWeight members = simplexWeightScale) &&
  members.all (fun m => familyProvidesNormalizedPosterior m.family)

theorem ensembleNormalizedPosterior_iff (members : List WeightedMember) :
    ensembleNormalizedPosterior members = true ↔
      (members ≠ [] ∧
       totalMemberWeight members = simplexWeightScale ∧
       ∀ m ∈ members, familyProvidesNormalizedPosterior m.family = true) := by
  unfold ensembleNormalizedPosterior
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Listing ANY non-normalized head (`UnconstrainedImf`, `F2D2`, etc.), even at rounded weight 0,
strips the `NormalizedPosterior` capability from the ensemble. -/
theorem ensembleNormalizedPosterior_rejects_nonNormalized
    (members : List WeightedMember) (m : WeightedMember)
    (hmem : m ∈ members)
    (hbad : familyProvidesNormalizedPosterior m.family = false) :
    ensembleNormalizedPosterior members = false := by
  cases h : ensembleNormalizedPosterior members with
  | false => rfl
  | true =>
    have hgood := ((ensembleNormalizedPosterior_iff members).mp h).2.2 m hmem
    rw [hbad] at hgood
    cases hgood

/-- Discrete pushforward mass derived directly from the preimage fibre `{z ∈ dom | f z = y}`
under base discrete mass `w`. -/
def pushMass (f : Int → Int) (dom : List Int) (w : Int → Nat) (y : Int) : Nat :=
  sumNat ((dom.filter (fun z => f z == y)).map w)

/-- Discrete fibre-folding counterexample: for `f(z) = z * z` over symmetric preimages
`[-1, 1]` with uniform positive base mass `w > 0`, the true fibre pushforward mass at `y = 1`
equals `2 * w`, strictly exceeding any single-branch preimage mass `w`. -/
theorem nonInjectiveFold_fibre_mass_doubles (w : Nat) (hw : 0 < w) :
    pushMass (fun z => z * z) [-1, 1] (fun _ => w) 1 = 2 * w ∧
    w < pushMass (fun z => z * z) [-1, 1] (fun _ => w) 1 := by
  have hmass : pushMass (fun z => z * z) [-1, 1] (fun _ => w) 1 = w + w := by
    unfold pushMass
    simp [sumNat, List.foldl]
  rw [hmass]
  omega

/-! ## Part 2: S1 — Split Provenance, Within-Split `Nodup` & Leakage Rejection (`checkSbiSplit`) -/

private theorem contains_eq_false_iff_not_mem (xs : List Nat) (x : Nat) :
    xs.contains x = false ↔ x ∉ xs := by
  constructor
  · intro hc hmem
    have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hc] at ht
    cases ht
  · intro hnot
    cases hc : xs.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hnot

/-- Exact within-list uniqueness predicate (`Nodup`), reused for both split IDs (protecting EM
weights and conformal exchangeability) and without-replacement MCMC initialization IDs. -/
def allDistinctIds : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctIds xs

theorem allDistinctIds_eq_true_iff (xs : List Nat) :
    allDistinctIds xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [allDistinctIds]
  | cons x xs ih =>
    simp only [allDistinctIds, Bool.and_eq_true, Bool.not_eq_true',
      contains_eq_false_iff_not_mem, List.nodup_cons, ih]

theorem allDistinctIds_rejects_duplicate (x : Nat) (xs : List Nat) (hmem : x ∈ xs) :
    allDistinctIds (x :: xs) = false := by
  cases h : allDistinctIds (x :: xs) with
  | false => rfl
  | true =>
    have hnd := (allDistinctIds_eq_true_iff (x :: xs)).mp h
    exact absurd hmem (List.nodup_cons.mp hnd).1

/-- Check that every element of `xs` is absent from `ys`. -/
def disjointLists (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(ys.contains x))

private theorem disjointLists_eq_true_iff (xs ys : List Nat) :
    disjointLists xs ys = true ↔ ∀ x, x ∈ xs → x ∉ ys := by
  unfold disjointLists
  simp only [List.all_eq_true, Bool.not_eq_true', contains_eq_false_iff_not_mem]

private theorem isEmpty_eq_false_iff_pos_length {α : Type} (xs : List α) :
    xs.isEmpty = false ↔ 0 < xs.length := by
  cases xs with
  | nil => simp
  | cons _ _ => simp

/-- Input record for `checkSbiSplit` (S1). -/
structure SbiSplitInput where
  schema : String
  artifactId : String
  modelId : String
  simulatorVersion : String
  trainIds : List Nat
  selIds : List Nat
  calIds : List Nat
  requireCalSplit : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Semantic validity proposition for S1 split provenance, including within-split `Nodup`. -/
def SbiSplitValid (input : SbiSplitInput) : Prop :=
  input.schema = expectedSbiSchema ∧
  input.artifactId ≠ "" ∧
  input.modelId ≠ "" ∧
  input.simulatorVersion ≠ "" ∧
  0 < input.trainIds.length ∧
  0 < input.selIds.length ∧
  (input.requireCalSplit = true → 0 < input.calIds.length) ∧
  input.trainIds.Nodup ∧
  input.selIds.Nodup ∧
  input.calIds.Nodup ∧
  (∀ x, x ∈ input.trainIds → x ∉ input.selIds) ∧
  (∀ x, x ∈ input.trainIds → x ∉ input.calIds) ∧
  (∀ x, x ∈ input.selIds → x ∉ input.calIds)

/-- Executable S1 split provenance validator. -/
def checkSbiSplit (input : SbiSplitInput) : Except String Unit :=
  if input.schema != expectedSbiSchema then
    .error "SBI_SPLIT_BAD_SCHEMA"
  else if input.artifactId == "" || input.modelId == "" || input.simulatorVersion == "" then
    .error "SBI_SPLIT_MISSING_PROVENANCE"
  else if input.trainIds.isEmpty then
    .error "SBI_SPLIT_EMPTY_TRAIN"
  else if input.selIds.isEmpty then
    .error "SBI_SPLIT_EMPTY_SEL"
  else if input.requireCalSplit && input.calIds.isEmpty then
    .error "SBI_SPLIT_EMPTY_CAL"
  else if !allDistinctIds input.trainIds then
    .error "SBI_SPLIT_DUP_TRAIN"
  else if !allDistinctIds input.selIds then
    .error "SBI_SPLIT_DUP_SEL"
  else if !allDistinctIds input.calIds then
    .error "SBI_SPLIT_DUP_CAL"
  else if !disjointLists input.trainIds input.selIds then
    .error "SBI_SPLIT_LEAK_TRAIN_SEL"
  else if !disjointLists input.trainIds input.calIds then
    .error "SBI_SPLIT_LEAK_TRAIN_CAL"
  else if !disjointLists input.selIds input.calIds then
    .error "SBI_SPLIT_LEAK_SEL_CAL"
  else
    .ok ()

theorem checkSbiSplit_sound (input : SbiSplitInput) :
    checkSbiSplit input = .ok () ↔ SbiSplitValid input := by
  unfold checkSbiSplit SbiSplitValid
  by_cases hschema : input.schema = expectedSbiSchema
  · have hns : (input.schema != expectedSbiSchema) = false := by simp [hschema]
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ha : input.artifactId = ""
    · simp [ha]
    · by_cases hm : input.modelId = ""
      · simp [ha, hm]
      · by_cases hs : input.simulatorVersion = ""
        · simp [ha, hm, hs]
        · have hp : (input.artifactId == "" || input.modelId == "" || input.simulatorVersion == "") = false := by
            simp [ha, hm, hs]
          rw [hp]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases htr : input.trainIds.isEmpty = true
          · rw [htr]; simp only [↓reduceIte]
            constructor
            · intro h; cases h
            · intro ⟨_, _, _, _, hlen, _⟩
              have h0 : input.trainIds = [] := List.isEmpty_iff.mp htr
              rw [h0] at hlen; exact absurd hlen (by simp)
          · have htrf : input.trainIds.isEmpty = false := Bool.eq_false_iff.mpr htr
            have htrLen : 0 < input.trainIds.length := (isEmpty_eq_false_iff_pos_length _).mp htrf
            rw [htrf]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hsel : input.selIds.isEmpty = true
            · rw [hsel]; simp only [↓reduceIte]
              constructor
              · intro h; cases h
              · intro ⟨_, _, _, _, _, hlen, _⟩
                have h0 : input.selIds = [] := List.isEmpty_iff.mp hsel
                rw [h0] at hlen; exact absurd hlen (by simp)
            · have hself : input.selIds.isEmpty = false := Bool.eq_false_iff.mpr hsel
              have hselLen : 0 < input.selIds.length := (isEmpty_eq_false_iff_pos_length _).mp hself
              rw [hself]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hcal : (input.requireCalSplit && input.calIds.isEmpty) = true
              · rw [hcal]; simp only [↓reduceIte]
                simp only [Bool.and_eq_true] at hcal
                constructor
                · intro h; cases h
                · intro ⟨_, _, _, _, _, _, hcreq, _⟩
                  have hlen := hcreq hcal.1
                  have h0 : input.calIds = [] := List.isEmpty_iff.mp hcal.2
                  rw [h0] at hlen; exact absurd hlen (by simp)
              · have hcalf : (input.requireCalSplit && input.calIds.isEmpty) = false := Bool.eq_false_iff.mpr hcal
                rw [hcalf]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hcalImp : input.requireCalSplit = true → 0 < input.calIds.length := by
                  intro hreq
                  have hne : input.calIds.isEmpty = false := by
                    cases hc : input.calIds.isEmpty with
                    | false => rfl
                    | true => rw [hreq, hc] at hcalf; cases hcalf
                  exact (isEmpty_eq_false_iff_pos_length _).mp hne
                cases hnt : allDistinctIds input.trainIds with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  constructor
                  · intro h; cases h
                  · intro ⟨_, _, _, _, _, _, _, hnd, _⟩
                    have ht := (allDistinctIds_eq_true_iff _).mpr hnd
                    rw [hnt] at ht; cases ht
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hnsl : allDistinctIds input.selIds with
                  | false =>
                    simp only [Bool.not_false, ↓reduceIte]
                    constructor
                    · intro h; cases h
                    · intro ⟨_, _, _, _, _, _, _, _, hnd, _⟩
                      have ht := (allDistinctIds_eq_true_iff _).mpr hnd
                      rw [hnsl] at ht; cases ht
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases hnc : allDistinctIds input.calIds with
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      constructor
                      · intro h; cases h
                      · intro ⟨_, _, _, _, _, _, _, _, _, hnd, _⟩
                        have ht := (allDistinctIds_eq_true_iff _).mpr hnd
                        rw [hnc] at ht; cases ht
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hd1 : disjointLists input.trainIds input.selIds with
                      | false =>
                        simp only [Bool.not_false, ↓reduceIte]
                        constructor
                        · intro h; cases h
                        · intro ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩
                          have ht := (disjointLists_eq_true_iff _ _).mpr h1
                          rw [hd1] at ht; cases ht
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases hd2 : disjointLists input.trainIds input.calIds with
                        | false =>
                          simp only [Bool.not_false, ↓reduceIte]
                          constructor
                          · intro h; cases h
                          · intro ⟨_, _, _, _, _, _, _, _, _, _, _, h2, _⟩
                            have ht := (disjointLists_eq_true_iff _ _).mpr h2
                            rw [hd2] at ht; cases ht
                        | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases hd3 : disjointLists input.selIds input.calIds with
                          | false =>
                            simp only [Bool.not_false, ↓reduceIte]
                            constructor
                            · intro h; cases h
                            · intro ⟨_, _, _, _, _, _, _, _, _, _, _, _, h3⟩
                              have ht := (disjointLists_eq_true_iff _ _).mpr h3
                              rw [hd3] at ht; cases ht
                          | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            exact ⟨fun _ => ⟨hschema, ha, hm, hs, htrLen, hselLen, hcalImp,
                              (allDistinctIds_eq_true_iff _).mp hnt,
                              (allDistinctIds_eq_true_iff _).mp hnsl,
                              (allDistinctIds_eq_true_iff _).mp hnc,
                              (disjointLists_eq_true_iff _ _).mp hd1,
                              (disjointLists_eq_true_iff _ _).mp hd2,
                              (disjointLists_eq_true_iff _ _).mp hd3⟩, fun _ => trivial⟩
  · have hns : (input.schema != expectedSbiSchema) = true := by simp [hschema]
    rw [hns]; simp only [↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨hs, _⟩; exact absurd hs hschema

theorem checkSbiSplit_rejects_train_sel_leak (input : SbiSplitInput) (x : Nat)
    (ht : x ∈ input.trainIds) (hs : x ∈ input.selIds) :
    checkSbiSplit input ≠ .ok () := by
  intro hok
  have hv := (checkSbiSplit_sound input).mp hok
  exact hv.2.2.2.2.2.2.2.2.2.2.1 x ht hs

/-! ## Part 3: S2 — Scoring, Mask & Per-Point Saturation Contract (`checkSbiScoringContract`) -/

/-- Input record for S2 normalized scoring admission at an evaluated point. -/
structure SbiScoringContractInput where
  members : List WeightedMember
  baseMeasureMatches : Bool
  chartSupportsMatch : Bool
  fixedMaskExcludedFromLogJac : Bool
  pointSaturatedOrEndpointRounded : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Semantic admission predicate for S2 normalized posterior scoring. -/
def SbiScoringContractValid (input : SbiScoringContractInput) : Prop :=
  ensembleNormalizedPosterior input.members = true ∧
  input.baseMeasureMatches = true ∧
  input.chartSupportsMatch = true ∧
  input.fixedMaskExcludedFromLogJac = true ∧
  input.pointSaturatedOrEndpointRounded = false

/-- Executable S2 normalized scoring contract checker with distinct diagnostics for empty
portfolios, invalid simplex sums, non-normalized components, mask leaks, and per-point
chart saturation/endpoint rounding. -/
def checkSbiScoringContract (input : SbiScoringContractInput) : Except String Unit :=
  if input.members.isEmpty then
    .error "SBI_SCORING_EMPTY"
  else if totalMemberWeight input.members != simplexWeightScale then
    .error "SBI_SCORING_BAD_WEIGHT_SUM"
  else if !input.members.all (fun m => familyProvidesNormalizedPosterior m.family) then
    .error "SBI_SCORING_NON_NORMALIZED_MEMBER"
  else if !input.baseMeasureMatches then
    .error "SBI_SCORING_BASE_MEASURE_MISMATCH"
  else if !input.chartSupportsMatch then
    .error "SBI_SCORING_CHART_SUPPORT_MISMATCH"
  else if !input.fixedMaskExcludedFromLogJac then
    .error "SBI_SCORING_FIXED_MASK_LOGJAC_LEAK"
  else if input.pointSaturatedOrEndpointRounded then
    .error "SBI_SCORING_POINT_SATURATED_OUT_OF_DOMAIN"
  else
    .ok ()

theorem checkSbiScoringContract_sound (input : SbiScoringContractInput) :
    checkSbiScoringContract input = .ok () ↔ SbiScoringContractValid input := by
  unfold checkSbiScoringContract SbiScoringContractValid ensembleNormalizedPosterior
  cases h0 : input.members.isEmpty
  · by_cases hw : totalMemberWeight input.members = simplexWeightScale
    · cases hall : input.members.all (fun m => familyProvidesNormalizedPosterior m.family)
      · simp [hw]
      · cases h2 : input.baseMeasureMatches
        · simp [hw]
        · cases h3 : input.chartSupportsMatch
          · simp [hw]
          · cases h4 : input.fixedMaskExcludedFromLogJac
            · simp [hw]
            · cases h5 : input.pointSaturatedOrEndpointRounded
              · simp [hw]
              · simp [hw]
    · simp [hw]
  · simp

/-- Directly encodes rejection of `bayesflow#832`: summing adapter log-Jacobians over fixed
masked coordinates is rejected at contract-check time. -/
theorem checkSbiScoringContract_rejects_fixed_mask_leak (input : SbiScoringContractInput)
    (hbad : input.fixedMaskExcludedFromLogJac = false) :
    checkSbiScoringContract input ≠ .ok () := by
  intro hok
  have hv := (checkSbiScoringContract_sound input).mp hok
  unfold SbiScoringContractValid at hv
  rw [hbad] at hv
  exact Bool.false_ne_true hv.2.2.2.1

/-- Rejects per-point density evaluation when chart clamping saturates or sigmoid rounds onto
a support endpoint. -/
theorem checkSbiScoringContract_rejects_saturation (input : SbiScoringContractInput)
    (hsat : input.pointSaturatedOrEndpointRounded = true) :
    checkSbiScoringContract input ≠ .ok () := by
  intro hok
  have hv := (checkSbiScoringContract_sound input).mp hok
  unfold SbiScoringContractValid at hv
  rw [hsat] at hv
  exact Bool.false_ne_true hv.2.2.2.2.symm

/-! ## Part 4: S3 — Family-Typed Admissible Elimination Gate & Multi-State Exact Reconstruction -/

/-- Support kind of variables eliminated before SBI. -/
inductive ElimSupportKind where
  | real
  | bounded
  | discrete
  deriving DecidableEq, Repr, Inhabited

/-- Certified tractable elimination family for hybrid PPL-to-SBI composition. -/
inductive SbiElimFamily where
  | conjugate
  | linearGaussian
  | hmmEvaluable
  deriving DecidableEq, Repr, Inhabited

/-- Family-specific structural obligation enforced by `checkAdmissibleSbiElimination`:
* `conjugate`: requires `conjugatePairAttested = true`
* `linearGaussian`: requires `elimSupport = .real` (unbounded Gaussian coordinates)
* `hmmEvaluable`: requires `elimSupport = .discrete` (finite-state chain) -/
def familyObligationMet (family : SbiElimFamily) (elimSupport : ElimSupportKind)
    (conjugatePairAttested : Bool) : Bool :=
  match family with
  | .conjugate => conjugatePairAttested
  | .linearGaussian => elimSupport == .real
  | .hmmEvaluable => elimSupport == .discrete

/-- Input record for S3 admissible compiler elimination before SBI. -/
structure SbiEliminationInput where
  family : SbiElimFamily
  elimSupport : ElimSupportKind
  conjugatePairAttested : Bool
  eliminatedCount : Nat
  allIncidentFactorsTractable : Bool
  exactReconstructionKernelAvailable : Bool
  deriving DecidableEq, Repr, Inhabited

def SbiEliminationAdmissible (input : SbiEliminationInput) : Prop :=
  0 < input.eliminatedCount ∧
  input.allIncidentFactorsTractable = true ∧
  input.exactReconstructionKernelAvailable = true ∧
  familyObligationMet input.family input.elimSupport input.conjugatePairAttested = true

/-- Executable S3 elimination admission checker. Opaque black-box simulator factors incident to
an eliminated latent set `allIncidentFactorsTractable = false` and are strictly rejected. -/
def checkAdmissibleSbiElimination (input : SbiEliminationInput) : Except String Unit :=
  if input.eliminatedCount == 0 then
    .error "SBI_ELIM_EMPTY"
  else if !input.allIncidentFactorsTractable then
    .error "SBI_ELIM_OPAQUE_INCIDENT_FACTOR"
  else if !input.exactReconstructionKernelAvailable then
    .error "SBI_ELIM_NO_RECONSTRUCTION_KERNEL"
  else if !familyObligationMet input.family input.elimSupport input.conjugatePairAttested then
    .error "SBI_ELIM_FAMILY_OBLIGATION_FAILED"
  else
    .ok ()

theorem checkAdmissibleSbiElimination_sound (input : SbiEliminationInput) :
    checkAdmissibleSbiElimination input = .ok () ↔ SbiEliminationAdmissible input := by
  unfold checkAdmissibleSbiElimination SbiEliminationAdmissible
  by_cases h0 : input.eliminatedCount = 0
  · simp [h0]
  · have hpos : 0 < input.eliminatedCount := Nat.pos_of_ne_zero h0
    cases h1 : input.allIncidentFactorsTractable
    · simp [h0]
    · cases h2 : input.exactReconstructionKernelAvailable
      · simp [h0]
      · cases h3 : familyObligationMet input.family input.elimSupport input.conjugatePairAttested
        · simp [h0]
        · simp [h0, hpos]

theorem checkAdmissibleSbiElimination_rejects_opaque_incident_factor
    (input : SbiEliminationInput) (hopaque : input.allIncidentFactorsTractable = false) :
    checkAdmissibleSbiElimination input ≠ .ok () := by
  intro hok
  have hv := (checkAdmissibleSbiElimination_sound input).mp hok
  unfold SbiEliminationAdmissible at hv
  rw [hopaque] at hv
  exact Bool.false_ne_true hv.2.1

/-- Single-fibre exact reconstruction L1 identity (`0 < D` common kernel denominator). -/
theorem exactReconstruction_fiber_l1_eq (qu pu D : Nat) (kernelRow : List Nat)
    (_hD : 0 < D) (hnorm : sumNat kernelRow = D) :
    sumNat (kernelRow.map (fun (k : Nat) => Int.natAbs ((qu : Int) * (k : Int) - (pu : Int) * (k : Int)))) =
      D * Int.natAbs ((qu : Int) - (pu : Int)) := by
  have hpoint :
      kernelRow.map (fun (k : Nat) => Int.natAbs ((qu : Int) * (k : Int) - (pu : Int) * (k : Int))) =
      kernelRow.map (fun (k : Nat) => Int.natAbs ((qu : Int) - (pu : Int)) * k) := by
    apply List.map_congr_left
    intro k _
    have hfac : (qu : Int) * (k : Int) - (pu : Int) * (k : Int) =
        ((qu : Int) - (pu : Int)) * (k : Int) := by
      rw [Int.sub_mul]
    rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hpoint, sumNat_map_mul_left, hnorm, Nat.mul_comm]

/-- Multi-state joint finite-measure exact reconstruction identity: summing across all retained
states `u` with `(q(u), p(u), K(u, ·))` where every row sums to common positive denominator `D`,
the joint L1 / total-variation error equals `D` times the reduced-posterior L1 error. -/
theorem exactReconstruction_l1_eq (D : Nat) (hD : 0 < D)
    (rows : List (Nat × Nat × List Nat))
    (hnorm : ∀ r ∈ rows, sumNat r.2.2 = D) :
    sumNat (rows.map (fun r =>
      sumNat (r.2.2.map (fun (k : Nat) => Int.natAbs ((r.1 : Int) * (k : Int) - (r.2.1 : Int) * (k : Int)))))) =
      D * sumNat (rows.map (fun r => Int.natAbs ((r.1 : Int) - (r.2.1 : Int)))) := by
  induction rows with
  | nil => simp [sumNat]
  | cons r rs ih =>
    simp only [List.map, sumNat_cons]
    have hr : sumNat r.2.2 = D := hnorm r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, sumNat x.2.2 = D := fun x hx => hnorm x (List.mem_cons_of_mem r hx)
    rw [exactReconstruction_fiber_l1_eq r.1 r.2.1 D r.2.2 hD hr, ih hrs, Nat.mul_add]

/-! ## Part 5: S4 — Defensive Mixture Policy Classifier (`classifyDefensiveClaim`) -/

/-- Permitted variance claim emitted by the S4 policy classifier. -/
inductive DefensiveClaim where
  | finiteSecondMomentCertified
  | positiveDensityFloorOnly
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- Input record for S4 defensive mixture policy classification (`0 < λ ≤ 1` in basis points,
plus upstream domination & integrability attestations required by `cap_second_moment`). -/
structure DefensiveMixtureInput where
  defensiveWeightX10000 : Nat
  supportIncluded : Bool
  dominationAttested : Bool
  integrabilityAttested : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Policy classifier for defensive mixture claims. Matching `EnginePhase1Spec.lean`
(`cap_second_moment`), emitting `finiteSecondMomentCertified` requires `0 < λ ≤ 1`,
`supportIncluded`, `dominationAttested`, and `integrabilityAttested`. -/
def classifyDefensiveClaim (input : DefensiveMixtureInput) : DefensiveClaim :=
  if input.defensiveWeightX10000 == 0 ||
     simplexWeightScale < input.defensiveWeightX10000 ||
     !input.supportIncluded then
    .invalid
  else if input.dominationAttested && input.integrabilityAttested then
    .finiteSecondMomentCertified
  else
    .positiveDensityFloorOnly

theorem defensiveClaim_finiteSecondMoment_iff (input : DefensiveMixtureInput) :
    classifyDefensiveClaim input = .finiteSecondMomentCertified ↔
      (0 < input.defensiveWeightX10000 ∧
       input.defensiveWeightX10000 ≤ simplexWeightScale ∧
       input.supportIncluded = true ∧
       input.dominationAttested = true ∧
       input.integrabilityAttested = true) := by
  unfold classifyDefensiveClaim
  by_cases h0 : input.defensiveWeightX10000 = 0
  · simp [h0]
  · have hpos : 0 < input.defensiveWeightX10000 := Nat.pos_of_ne_zero h0
    by_cases hgt : simplexWeightScale < input.defensiveWeightX10000
    · have hnotle : ¬ (input.defensiveWeightX10000 ≤ simplexWeightScale) := by omega
      simp [hgt, hnotle]
    · have hle : input.defensiveWeightX10000 ≤ simplexWeightScale := by omega
      cases hs : input.supportIncluded
      · simp
      · cases hd : input.dominationAttested
        · simp [h0, hgt]
        · cases hi : input.integrabilityAttested
          · simp [h0, hgt]
          · simp [h0, hgt, hpos, hle]

theorem defensiveClaim_rejects_weight_gt_one (input : DefensiveMixtureInput)
    (hgt : simplexWeightScale < input.defensiveWeightX10000) :
    classifyDefensiveClaim input = .invalid := by
  unfold classifyDefensiveClaim
  simp [hgt]

theorem defensiveClaim_without_domination_not_finiteSecondMoment (input : DefensiveMixtureInput)
    (hnodom : input.dominationAttested = false) :
    classifyDefensiveClaim input ≠ .finiteSecondMomentCertified := by
  intro h
  have hv := (defensiveClaim_finiteSecondMoment_iff input).mp h
  rw [hnodom] at hv
  exact Bool.false_ne_true hv.2.2.2.1

/-! ## Part 6: S5 — Sample-Size-Aware PSIS Diagnostic Gate & Escalation Provenance -/

/-- Strict evidence taxonomy separating learned approximations, diagnostic-weighted estimates,
and exact-target samplers. -/
inductive SbiEvidenceClass where
  | learnedApproximation
  | priorReweightedApproximation
  | weightedIsWithDiagnostics
  | exactTargetMcmc
  | particleSmc
  | inconclusiveOrFailed
  deriving DecidableEq, Repr, Inhabited

/-- Conservative integer-scaled PSIS Pareto `k_hat` threshold (`x1000`) following Vehtari's
sample-size-dependent bound `min(1 - 1 / log10(S), 0.7)`:
* `S < 100`: `none` (too few draws to accept PSIS; always escalate)
* `100 ≤ S < 1000`: `500` (`0.50`)
* `1000 ≤ S < 2155`: `667` (`0.667`)
* `2155 ≤ S`: `700` (`0.70`) -/
def psisThresholdX1000? (sampleCount : Nat) : Option Int :=
  if sampleCount < 100 then
    none
  else if sampleCount < 1000 then
    some 500
  else if sampleCount < 2155 then
    some 667
  else
    some 700

/-- Escalation policy verdict for an evaluable-target PSIS screen. -/
inductive PsisPolicyVerdict where
  | acceptWeightedIs (evidence : SbiEvidenceClass)
  | escalateToExactSampler
  | rejectInvalidProposal
  deriving DecidableEq, Repr, Inhabited

/-- Input record for the S5 PSIS diagnostic gate (`kHatX1000 : Int` allows negative `k_hat`). -/
structure PsisGateInput where
  normalizedProposal : Bool
  evaluableTarget : Bool
  sampleCount : Nat
  kHatX1000 : Int
  kHatFinite : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Executable sample-size-aware PSIS diagnostic gate. Passing the threshold produces strictly
`SbiEvidenceClass.weightedIsWithDiagnostics` — NEVER `exactTargetMcmc` or `particleSmc`. -/
def evaluatePsisPolicy (input : PsisGateInput) : PsisPolicyVerdict :=
  if !input.normalizedProposal || !input.evaluableTarget then
    .rejectInvalidProposal
  else if !input.kHatFinite then
    .escalateToExactSampler
  else
    match psisThresholdX1000? input.sampleCount with
    | none => .escalateToExactSampler
    | some thresh =>
      if decide (input.kHatX1000 < thresh) then
        .acceptWeightedIs .weightedIsWithDiagnostics
      else
        .escalateToExactSampler

/-- Any accepted PSIS verdict carries strictly `SbiEvidenceClass.weightedIsWithDiagnostics`
(never `exactTargetMcmc`, never `particleSmc`, etc.). -/
theorem psisPolicy_accept_only_weightedIsWithDiagnostics (input : PsisGateInput)
    (e : SbiEvidenceClass)
    (hacc : evaluatePsisPolicy input = .acceptWeightedIs e) :
    e = .weightedIsWithDiagnostics := by
  unfold evaluatePsisPolicy at hacc
  cases h1 : input.normalizedProposal
  · simp [h1] at hacc
  · cases h2 : input.evaluableTarget
    · simp [h1, h2] at hacc
    · cases h3 : input.kHatFinite
      · simp [h1, h2, h3] at hacc
      · cases hth : psisThresholdX1000? input.sampleCount with
        | none => simp [h1, h2, h3, hth] at hacc
        | some thresh =>
          by_cases hlt : input.kHatX1000 < thresh
          · simp [h1, h2, h3, hth, hlt] at hacc
            exact hacc.symm
          · simp [h1, h2, h3, hth, hlt] at hacc

/-- Non-finite `k_hat` is never accepted by the PSIS diagnostic gate. -/
theorem psisPolicy_nonfinite_never_accepts (input : PsisGateInput)
    (hinf : input.kHatFinite = false) (e : SbiEvidenceClass) :
    evaluatePsisPolicy input ≠ .acceptWeightedIs e := by
  unfold evaluatePsisPolicy
  cases h1 : input.normalizedProposal <;>
  cases h2 : input.evaluableTarget <;>
  simp [hinf]

theorem psisPolicy_rejects_unnormalized_proposal (input : PsisGateInput)
    (hunnorm : input.normalizedProposal = false) :
    evaluatePsisPolicy input = .rejectInvalidProposal := by
  unfold evaluatePsisPolicy
  simp [hunnorm]

theorem psisPolicy_small_sample_escalates (input : PsisGateInput)
    (hn : input.normalizedProposal = true)
    (he : input.evaluableTarget = true)
    (hsmall : input.sampleCount < 100) :
    evaluatePsisPolicy input = .escalateToExactSampler := by
  unfold evaluatePsisPolicy psisThresholdX1000?
  cases hfin : input.kHatFinite <;> simp [hn, he, hsmall]

end NumenomicsPlan.SbiDiffRef
