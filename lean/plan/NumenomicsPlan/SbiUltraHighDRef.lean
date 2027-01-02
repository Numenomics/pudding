/-!
# `NumenomicsPlan.SbiUltraHighDRef` — Layer 2 Zero-Mathlib Contracts for Ultra-High-D (`D = 64..512`) SBI Paradigms

Pure, computable Lean 4 discrete algebraic theorems and fail-closed admission contracts with
**zero Mathlib dependencies** and **zero imports**, formalizing the core invariants of Wave 4
ultra-high-dimensional (`D = 64 → 512`) simulation-based inference architectures:

1. **Part 1 — Exact Orthogonal 2D Haar Wavelet Energy Conservation & Invertibility:**
   Proves exact integer Parseval / energy conservation for 1D Haar (`haar1dNorm_preserved`),
   2D `2×2` Haar blocks (`haar2dNorm_preserved`), arbitrary-length lists of `2×2` spatial blocks
   (`haar2dBlocksEnergy_eq_four_mul`), and exact 2D Haar inverse recovery (`haar2d_inv_recover`),
   modeling the unit-Jacobian (`log|det Q| = 0`) orthogonal multiscale change of basis.
2. **Part 2 — Per-Patch (`4 ≤ d_p ≤ 16`) vs. Global (`D = 512`) Conformal Möbius Exponent Bounds:**
   For the cancellation-free conformal Möbius bijection whose squared Jacobian determinant carries
   integer exponent `d - 2` (twice `(d - 2) / 2`), proves that `d = 2` gives zero exponent
   (`mobiusDoubleExp_two_zero`), every admitted patch `4 ≤ d_p ≤ 16` has strictly positive and
   `O(1)`-bounded exponent `2 ≤ d_p - 2 ≤ 14` (`patchConformal_exp_pos`,
   `patchConformal_exp_bounded`), any multi-patch partition (`P ≥ 2`) strictly reduces the per-patch
   exponent below the ambient `P · d_p` global exponent (`patchConformal_exp_strict_lt_global`),
   and separates `D = 512` (`510`) from `d_p = 8` (`6`) and `d_p = 16` (`14`)
   (`global_vs_patch_exp_512`).
3. **Part 3 — Unbiased Mini-Batch Energy Score Pair Count & `M = 2` Nonnegativity:**
   Proves that the off-diagonal pair count `M · (M - 1)` vanishes for `M ≤ 1`
   (`energyScore_pairCount_zero_of_le_one`), is strictly positive for `M ≥ 2`
   (`energyScore_pairCount_pos_of_ge_two`), is always even so unordered pair counts `M · (M - 1) / 2`
   are exact (`energyScore_pairCount_even`), and satisfies exact triangle-inequality nonnegativity
   in the 1D `M = 2`, `β = 1` case (`energyScore_twoDraw_1d_nonneg`).
4. **Part 4 — Unified Ultra-High-D Paradigm Admission Contract (`checkUltraHighDContract`):**
   Fail-closed admission checker covering `waveletMultiscaleFlow`, `starFlowExact`,
   `perPatchConformalMobius`, `exactJvpMeanFlow`, `scoringRuleGenerator`, and `scoreDiffusionFmpe`,
   with soundness (`checkUltraHighDContract_sound`) and targeted rejection theorems for nonzero
   `TarFlow`/`STARFlow` noise augmentation on `normalizedPosterior` claims, unpatched global
   `512D` or volume-preserving `2D` conformal Möbius patches, finite-difference or
   `normalizedPosterior`-claimed `MeanFlow`, single-draw or `normalizedPosterior`-claimed scoring-rule
   generators, and stale (`precond_freq ≠ 1`) `KL-SOAP` preconditioners.

Discrete integer/algebraic and structural policy contracts only; continuous Fréchet derivatives,
floating-point rounding, and neural training dynamics lie outside this zero-Mathlib module.
Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiUltraHighDRef

/-! ## Part 1: Orthogonal 1D / 2D Haar Energy Conservation & Exact Invertibility -/

/-- Exact 1D unnormalized Haar transform energy conservation:
`(a + b)² + (a - b)² = 2 · (a² + b²)`, corresponding to the orthonormal `1 / √2` scaling. -/
theorem haar1dNorm_preserved (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  rw [h1, h2]
  omega

/-- Unnormalized 2D `2×2` Haar wavelet transform `(LL, LH, HL, HH)` of a spatial block
`(a, b, c, d)` (dividing by `2` gives the orthonormal `O(4)` transform with `|det Q| = 1`). -/
def haar2dForward (a b c d : Int) : Int × Int × Int × Int :=
  (a + b + c + d, a + b - c - d, a - b + c - d, a - b - c + d)

/-- Unnormalized 2D `2×2` Haar inverse transform applied to `(ll, lh, hl, hh)`. -/
def haar2dInverse (ll lh hl hh : Int) : Int × Int × Int × Int :=
  (ll + lh + hl + hh, ll + lh - hl - hh, ll - lh + hl - hh, ll - lh - hl + hh)

/-- Squared Euclidean energy of a 4-tuple of integers. -/
def quadEnergy (q : Int × Int × Int × Int) : Int :=
  let (a, b, c, d) := q
  a * a + b * b + c * c + d * d

/-- Exact 2D `2×2` Haar wavelet Parseval / energy conservation:
`LL² + LH² + HL² + HH² = 4 · (a² + b² + c² + d²)`. -/
theorem haar2dNorm_preserved (a b c d : Int) :
    quadEnergy (haar2dForward a b c d) = 4 * quadEnergy (a, b, c, d) := by
  simp only [quadEnergy, haar2dForward]
  have hRows :
      ((a + b) + (c + d)) * ((a + b) + (c + d)) +
        ((a + b) - (c + d)) * ((a + b) - (c + d)) =
      2 * ((a + b) * (a + b) + (c + d) * (c + d)) :=
    haar1dNorm_preserved (a + b) (c + d)
  have hDiff :
      ((a - b) + (c - d)) * ((a - b) + (c - d)) +
        ((a - b) - (c - d)) * ((a - b) - (c - d)) =
      2 * ((a - b) * (a - b) + (c - d) * (c - d)) :=
    haar1dNorm_preserved (a - b) (c - d)
  have hAB : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) :=
    haar1dNorm_preserved a b
  have hCD : (c + d) * (c + d) + (c - d) * (c - d) = 2 * (c * c + d * d) :=
    haar1dNorm_preserved c d
  have e1 : a + b + c + d = (a + b) + (c + d) := by omega
  have e2 : a + b - c - d = (a + b) - (c + d) := by omega
  have e3 : a - b + c - d = (a - b) + (c - d) := by omega
  have e4 : a - b - c + d = (a - b) - (c - d) := by omega
  rw [e1, e2, e3, e4]
  omega

/-- Exact 2D `2×2` Haar inverse recovery: composing `haar2dInverse` after `haar2dForward`
returns `(4a, 4b, 4c, 4d)` identically (corresponding to `Qᵀ Q = I₄` under the `1/2` normalization). -/
theorem haar2d_inv_recover (a b c d : Int) :
    let (ll, lh, hl, hh) := haar2dForward a b c d
    haar2dInverse ll lh hl hh = (4 * a, 4 * b, 4 * c, 4 * d) := by
  simp only [haar2dForward, haar2dInverse, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Total squared energy across an arbitrary list of `2×2` spatial blocks. -/
def rawBlocksEnergy : List (Int × Int × Int × Int) → Int
  | [] => 0
  | q :: qs => quadEnergy q + rawBlocksEnergy qs

/-- Total squared Haar-subband energy across an arbitrary list of `2×2` spatial blocks. -/
def haar2dBlocksEnergy : List (Int × Int × Int × Int) → Int
  | [] => 0
  | (a, b, c, d) :: qs => quadEnergy (haar2dForward a b c d) + haar2dBlocksEnergy qs

/-- Arbitrary-size 2D Haar field energy conservation across any number of `2×2` spatial tiles
(covering `16×16 = 256D` and `16×32 = 512D` spatial grids uniformly). -/
theorem haar2dBlocksEnergy_eq_four_mul :
    ∀ (blocks : List (Int × Int × Int × Int)),
      haar2dBlocksEnergy blocks = 4 * rawBlocksEnergy blocks
  | [] => by simp [haar2dBlocksEnergy, rawBlocksEnergy]
  | (a, b, c, d) :: qs => by
    have ih := haar2dBlocksEnergy_eq_four_mul qs
    simp only [haar2dBlocksEnergy, rawBlocksEnergy, ih]
    rw [haar2dNorm_preserved a b c d]
    omega

/-! ## Part 2: Per-Patch vs. Global Conformal Möbius Exponent Bounds -/

/-- Twice the squared-Jacobian conformal Möbius exponent `(d - 2) / 2`, matching the integer
exponent `d - 2` in `SbiConformalMobiusRef.conformal_mobius_sq_det_cancellation`. -/
def mobiusDoubleExp (d : Nat) : Nat := d - 2

/-- In dimension `d = 2`, the conformal Möbius squared-Jacobian exponent is identically `0`
(volume-preserving in 2D). -/
theorem mobiusDoubleExp_two_zero : mobiusDoubleExp 2 = 0 := rfl

/-- Every per-patch dimension `dP ≥ 4` has a strictly positive conformal exponent `dP - 2 ≥ 2`. -/
theorem patchConformal_exp_pos (dP : Nat) (h : 4 ≤ dP) : 2 ≤ mobiusDoubleExp dP := by
  unfold mobiusDoubleExp
  omega

/-- Every per-patch dimension `dP ≤ 16` bounds the conformal exponent by `14` (i.e. `(d_p - 2)/2 ≤ 7`),
independent of ambient dimension `D`. -/
theorem patchConformal_exp_bounded (dP : Nat) (h : dP ≤ 16) : mobiusDoubleExp dP ≤ 14 := by
  unfold mobiusDoubleExp
  omega

/-- Any multi-patch partition into `P ≥ 2` patches of size `dP ≥ 4` strictly lowers the per-patch
conformal exponent relative to applying a single global boost in ambient dimension `P * dP`. -/
theorem patchConformal_exp_strict_lt_global (P dP : Nat) (hP : 2 ≤ P) (hD : 4 ≤ dP) :
    mobiusDoubleExp dP < mobiusDoubleExp (P * dP) := by
  unfold mobiusDoubleExp
  have hMul : 2 * dP ≤ P * dP := Nat.mul_le_mul_right dP hP
  omega

/-- Concrete `D = 512` separation between global conformal Möbius (`d - 2 = 510`) and per-patch
`d_p = 8` (`6`, `85×` smaller) or `d_p = 16` (`14`, more than `36×` smaller). -/
theorem global_vs_patch_exp_512 :
    mobiusDoubleExp 512 = 510 ∧
      mobiusDoubleExp 8 = 6 ∧
      mobiusDoubleExp 16 = 14 ∧
      85 * mobiusDoubleExp 8 = mobiusDoubleExp 512 ∧
      36 * mobiusDoubleExp 16 < mobiusDoubleExp 512 := by
  unfold mobiusDoubleExp
  omega

/-! ## Part 3: Unbiased Mini-Batch Energy Score Pair Count & `M = 2` Nonnegativity -/

/-- Ordered off-diagonal pair count `M * (M - 1)` in the unbiased mini-batch Energy Score
estimator using `M` independent posterior draws per observation. -/
def energyScorePairCount (M : Nat) : Nat := M * (M - 1)

/-- With `M ≤ 1` draws per observation, the unbiased Energy Score has zero off-diagonal pairs
(so the repulsion denominator `M * (M - 1)` vanishes). -/
theorem energyScore_pairCount_zero_of_le_one (M : Nat) (h : M ≤ 1) :
    energyScorePairCount M = 0 := by
  unfold energyScorePairCount
  cases M with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rfl

/-- Whenever `M ≥ 2`, the off-diagonal pair count `M * (M - 1)` is strictly positive (at least `2`). -/
theorem energyScore_pairCount_pos_of_ge_two (M : Nat) (h : 2 ≤ M) :
    0 < energyScorePairCount M := by
  unfold energyScorePairCount
  have h1 : 1 ≤ M - 1 := by omega
  have h2 : 2 * 1 ≤ M * (M - 1) := Nat.mul_le_mul h h1
  omega

/-- For every `M : Nat`, `M * (M - 1)` is even, so the unordered pair count `M * (M - 1) / 2`
is exact with zero remainder. -/
theorem energyScore_pairCount_even (M : Nat) : 2 ∣ energyScorePairCount M := by
  unfold energyScorePairCount
  by_cases hEven : M % 2 = 0
  · refine ⟨(M / 2) * (M - 1), ?_⟩
    have hM : M = 2 * (M / 2) := by omega
    calc
      M * (M - 1) = (2 * (M / 2)) * (M - 1) := congrArg (· * (M - 1)) hM
      _ = 2 * ((M / 2) * (M - 1)) := Nat.mul_assoc 2 (M / 2) (M - 1)
  · refine ⟨M * ((M - 1) / 2), ?_⟩
    have hm : M - 1 = 2 * ((M - 1) / 2) := by omega
    calc
      M * (M - 1) = M * (2 * ((M - 1) / 2)) := congrArg (M * ·) hm
      _ = 2 * (M * ((M - 1) / 2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]

/-- Exact triangle-inequality nonnegativity of the `M = 2`, `β = 1` unbiased 1D Energy Score:
`|x1 - x2| ≤ |x1 - y| + |x2 - y|`, i.e. `(|x1 - y| + |x2 - y|)/2 - |x1 - x2|/2 ≥ 0`. -/
theorem energyScore_twoDraw_1d_nonneg (x1 x2 y : Int) :
    Int.natAbs (x1 - x2) ≤ Int.natAbs (x1 - y) + Int.natAbs (x2 - y) := by
  have hsplit : x1 - x2 = (x1 - y) + (y - x2) := by omega
  rw [hsplit]
  have htri : Int.natAbs ((x1 - y) + (y - x2)) ≤ Int.natAbs (x1 - y) + Int.natAbs (y - x2) :=
    Int.natAbs_add_le (x1 - y) (y - x2)
  have hneg : Int.natAbs (y - x2) = Int.natAbs (x2 - y) := by
    have heq : y - x2 = -(x2 - y) := by omega
    rw [heq, Int.natAbs_neg]
  rw [hneg] at htri
  exact htri

/-! ## Part 4: Unified Wave 4 Ultra-High-D (`D = 64 → 512`) Admission Contract -/

/-- Wave 4 ultra-high-dimensional SBI architecture family. -/
inductive UltraHighDMethod where
  | waveletMultiscaleFlow
  | starFlowExact
  | perPatchConformalMobius
  | exactJvpMeanFlow
  | scoringRuleGenerator
  | scoreDiffusionFmpe
  deriving DecidableEq, Repr

/-- Claimed inference capability surface for a Wave 4 ultra-high-D method. -/
inductive UltraHighDCapability where
  | normalizedPosterior
  | posteriorSampler
  deriving DecidableEq, Repr

/-- Tangent computation path for MeanFlow / Shortcut / sCM velocity derivatives. -/
inductive TangentMode where
  | none
  | exactForwardJvpFp32
  | finiteDiff
  deriving DecidableEq, Repr

/-- Structural admission input for Wave 4 ultra-high-dimensional (`D = 64 → 512`) SBI contracts. -/
structure UltraHighDInput where
  ambientDim : Nat
  patchDim : Nat
  method : UltraHighDMethod
  claimedCapability : UltraHighDCapability
  orthogonalTransformExact : Bool
  noiseAugSigmaZero : Bool
  gsJacobiFallbackVerified : Bool
  tangentMode : TangentMode
  noFusedFlashAttentionInJvp : Bool
  energyScoreDrawsM : Nat
  jacobianHeadsUseCautiousAdamW : Bool
  usesKlSoap : Bool
  klSoapPrecondFreqOne : Bool
  deriving DecidableEq, Repr

/-- Predicate specifying exact Wave 4 ultra-high-D admissibility:
- `ambientDim ≥ 1`;
- if `usesKlSoap = true`, then `klSoapPrecondFreqOne = true` (prevents stale-eigenbasis slingshot);
- if `claimedCapability = .normalizedPosterior`, Jacobian-sensitive output heads use `Cautious AdamW`;
- `waveletMultiscaleFlow`: requires `orthogonalTransformExact = true` (`log|det Q| = 0`);
- `starFlowExact`: requires `patchDim ≥ 1`, `patchDim ∣ ambientDim`, `gsJacobiFallbackVerified = true`,
  and when claiming `normalizedPosterior` requires `noiseAugSigmaZero = true` (`σ = 0`);
- `perPatchConformalMobius`: requires `4 ≤ patchDim`, `patchDim ≤ 16`, and `patchDim ∣ ambientDim`
  (excludes volume-preserving `d_p = 2` and `Θ(D)` global `D = 512` boosts);
- `exactJvpMeanFlow`: strictly `posteriorSampler`, requires `tangentMode = .exactForwardJvpFp32`
  and `noFusedFlashAttentionInJvp = true`;
- `scoringRuleGenerator`: strictly `posteriorSampler`, requires `2 ≤ energyScoreDrawsM`;
- `scoreDiffusionFmpe`: strictly `posteriorSampler`. -/
def UltraHighDValid (inp : UltraHighDInput) : Prop :=
  1 ≤ inp.ambientDim ∧
  (inp.usesKlSoap = true → inp.klSoapPrecondFreqOne = true) ∧
  (inp.claimedCapability = .normalizedPosterior → inp.jacobianHeadsUseCautiousAdamW = true) ∧
  match inp.method with
  | .waveletMultiscaleFlow =>
      inp.orthogonalTransformExact = true
  | .starFlowExact =>
      1 ≤ inp.patchDim ∧
      inp.patchDim ∣ inp.ambientDim ∧
      inp.gsJacobiFallbackVerified = true ∧
      (inp.claimedCapability = .normalizedPosterior → inp.noiseAugSigmaZero = true)
  | .perPatchConformalMobius =>
      4 ≤ inp.patchDim ∧
      inp.patchDim ≤ 16 ∧
      inp.patchDim ∣ inp.ambientDim
  | .exactJvpMeanFlow =>
      inp.claimedCapability = .posteriorSampler ∧
      inp.tangentMode = .exactForwardJvpFp32 ∧
      inp.noFusedFlashAttentionInJvp = true
  | .scoringRuleGenerator =>
      inp.claimedCapability = .posteriorSampler ∧
      2 ≤ inp.energyScoreDrawsM
  | .scoreDiffusionFmpe =>
      inp.claimedCapability = .posteriorSampler

/-- Executable fail-closed checker for `UltraHighDValid`. -/
def checkUltraHighDContract (inp : UltraHighDInput) : Except String Unit :=
  if inp.ambientDim < 1 then
    .error "ULTRA_HIGHD_AMBIENT_DIM_ZERO"
  else if inp.usesKlSoap && !inp.klSoapPrecondFreqOne then
    .error "ULTRA_HIGHD_KL_SOAP_STALE_PRECOND"
  else if inp.claimedCapability == .normalizedPosterior && !inp.jacobianHeadsUseCautiousAdamW then
    .error "ULTRA_HIGHD_JACOBIAN_HEAD_OPTIMIZER_UNSAFE"
  else
    match inp.method with
    | .waveletMultiscaleFlow =>
        if !inp.orthogonalTransformExact then
          .error "ULTRA_HIGHD_WAVELET_NON_ORTHOGONAL"
        else
          .ok ()
    | .starFlowExact =>
        if inp.patchDim < 1 then
          .error "ULTRA_HIGHD_STARFLOW_PATCH_ZERO"
        else if inp.ambientDim % inp.patchDim != 0 then
          .error "ULTRA_HIGHD_STARFLOW_PATCH_NOT_DIVISOR"
        else if !inp.gsJacobiFallbackVerified then
          .error "ULTRA_HIGHD_STARFLOW_NO_EXACT_FALLBACK"
        else if inp.claimedCapability == .normalizedPosterior && !inp.noiseAugSigmaZero then
          .error "ULTRA_HIGHD_STARFLOW_NONZERO_SIGMA_NORMALIZED"
        else
          .ok ()
    | .perPatchConformalMobius =>
        if inp.patchDim < 4 then
          .error "ULTRA_HIGHD_MOBIUS_PATCH_TOO_SMALL"
        else if inp.patchDim > 16 then
          .error "ULTRA_HIGHD_MOBIUS_PATCH_TOO_LARGE"
        else if inp.ambientDim % inp.patchDim != 0 then
          .error "ULTRA_HIGHD_MOBIUS_PATCH_NOT_DIVISOR"
        else
          .ok ()
    | .exactJvpMeanFlow =>
        if inp.claimedCapability != .posteriorSampler then
          .error "ULTRA_HIGHD_MEANFLOW_MUST_BE_SAMPLER"
        else if inp.tangentMode != .exactForwardJvpFp32 then
          .error "ULTRA_HIGHD_MEANFLOW_REQUIRES_EXACT_JVP_FP32"
        else if !inp.noFusedFlashAttentionInJvp then
          .error "ULTRA_HIGHD_MEANFLOW_FLASH_ATTN_JVP_UNSUPPORTED"
        else
          .ok ()
    | .scoringRuleGenerator =>
        if inp.claimedCapability != .posteriorSampler then
          .error "ULTRA_HIGHD_SCORING_RULE_MUST_BE_SAMPLER"
        else if inp.energyScoreDrawsM < 2 then
          .error "ULTRA_HIGHD_SCORING_RULE_DRAWS_LT_TWO"
        else
          .ok ()
    | .scoreDiffusionFmpe =>
        if inp.claimedCapability != .posteriorSampler then
          .error "ULTRA_HIGHD_FMPE_MUST_BE_SAMPLER"
        else
          .ok ()

private theorem dvd_of_mod_eq_zero {a b : Nat} (h : a % b = 0) : b ∣ a :=
  Nat.dvd_of_mod_eq_zero h

/-- Soundness of `checkUltraHighDContract`: acceptance implies `UltraHighDValid`. -/
theorem checkUltraHighDContract_sound (inp : UltraHighDInput)
    (hok : checkUltraHighDContract inp = .ok ()) :
    UltraHighDValid inp := by
  unfold checkUltraHighDContract at hok
  by_cases hDim : inp.ambientDim < 1
  · simp [hDim] at hok
  simp only [hDim, ↓reduceIte] at hok
  by_cases hSoap : (inp.usesKlSoap && !inp.klSoapPrecondFreqOne) = true
  · simp [hSoap] at hok
  simp only [hSoap, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hOpt : (inp.claimedCapability == .normalizedPosterior && !inp.jacobianHeadsUseCautiousAdamW) = true
  · simp [hOpt] at hok
  simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hok
  have hDimGe : 1 ≤ inp.ambientDim := by omega
  have hSoapImp : inp.usesKlSoap = true → inp.klSoapPrecondFreqOne = true := by
    intro hU
    cases hF : inp.klSoapPrecondFreqOne
    · simp [hU, hF] at hSoap
    · rfl
  have hOptImp : inp.claimedCapability = .normalizedPosterior → inp.jacobianHeadsUseCautiousAdamW = true := by
    intro hC
    cases hJ : inp.jacobianHeadsUseCautiousAdamW
    · simp [hC, hJ] at hOpt
    · rfl
  refine ⟨hDimGe, hSoapImp, hOptImp, ?_⟩
  cases hM : inp.method <;> simp only [hM] at hok ⊢
  · -- waveletMultiscaleFlow
    cases hO : inp.orthogonalTransformExact
    · simp [hO] at hok
    · rfl
  · -- starFlowExact
    by_cases hP0 : inp.patchDim < 1
    · simp [hP0] at hok
    simp only [hP0, ↓reduceIte] at hok
    by_cases hDiv : (inp.ambientDim % inp.patchDim != 0) = true
    · simp [hDiv] at hok
    simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hok
    cases hFb : inp.gsJacobiFallbackVerified
    · simp [hFb] at hok
    simp only [hFb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hMod : inp.ambientDim % inp.patchDim = 0 := by
      cases hEq : (inp.ambientDim % inp.patchDim == 0)
      · simp [bne, hEq] at hDiv
      · exact beq_iff_eq.mp hEq
    refine ⟨by omega, dvd_of_mod_eq_zero hMod, rfl, ?_⟩
    intro hCap
    cases hSig : inp.noiseAugSigmaZero
    · simp [hCap, hSig] at hok
    · rfl
  · -- perPatchConformalMobius
    by_cases hLt : inp.patchDim < 4
    · simp [hLt] at hok
    simp only [hLt, ↓reduceIte] at hok
    by_cases hGt : inp.patchDim > 16
    · simp [hGt] at hok
    simp only [hGt, ↓reduceIte] at hok
    by_cases hDiv : (inp.ambientDim % inp.patchDim != 0) = true
    · simp [hDiv] at hok
    have hMod : inp.ambientDim % inp.patchDim = 0 := by
      cases hEq : (inp.ambientDim % inp.patchDim == 0)
      · simp [bne, hEq] at hDiv
      · exact beq_iff_eq.mp hEq
    exact ⟨by omega, by omega, dvd_of_mod_eq_zero hMod⟩
  · -- exactJvpMeanFlow
    cases hCap : inp.claimedCapability
    · simp [hCap] at hok
    simp only [hCap, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    cases hTan : inp.tangentMode
    · simp [hTan] at hok
    · simp only [hTan, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
      cases hFl : inp.noFusedFlashAttentionInJvp
      · simp [hFl] at hok
      · exact ⟨rfl, rfl, rfl⟩
    · simp [hTan] at hok
  · -- scoringRuleGenerator
    cases hCap : inp.claimedCapability
    · simp [hCap] at hok
    simp only [hCap, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hDr : inp.energyScoreDrawsM < 2
    · simp [hDr] at hok
    exact ⟨rfl, by omega⟩
  · -- scoreDiffusionFmpe
    cases hCap : inp.claimedCapability
    · simp [hCap] at hok
    exact rfl

/-- Fail-closed rejection: `STARFlow` / `TarFlow` trained with fixed nonzero noise augmentation
(`noiseAugSigmaZero = false`) cannot claim `normalizedPosterior`. -/
theorem checkUltraHighDContract_rejects_tarflow_nonzero_sigma (inp : UltraHighDInput)
    (hM : inp.method = .starFlowExact)
    (hC : inp.claimedCapability = .normalizedPosterior)
    (hS : inp.noiseAugSigmaZero = false) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hTrue := hv.2.2.2.2.2.2 hC
  rw [hS] at hTrue
  exact Bool.noConfusion hTrue

/-- Fail-closed rejection: global unpatched conformal Möbius (`patchDim > 16`, e.g. `512`) is rejected. -/
theorem checkUltraHighDContract_rejects_global_mobius (inp : UltraHighDInput)
    (hM : inp.method = .perPatchConformalMobius)
    (hP : 16 < inp.patchDim) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hLe := hv.2.2.2.2.1
  omega

/-- Fail-closed rejection: volume-preserving `d_p = 2` conformal Möbius patches (`patchDim < 4`) are rejected. -/
theorem checkUltraHighDContract_rejects_2d_mobius_patch (inp : UltraHighDInput)
    (hM : inp.method = .perPatchConformalMobius)
    (hP : inp.patchDim = 2) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hGe := hv.2.2.2.1
  omega

/-- Fail-closed rejection: `MeanFlow` using finite-difference JVP (`tangentMode = .finiteDiff`) is rejected. -/
theorem checkUltraHighDContract_rejects_meanflow_fd_jvp (inp : UltraHighDInput)
    (hM : inp.method = .exactJvpMeanFlow)
    (hT : inp.tangentMode = .finiteDiff) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hEq := hv.2.2.2.2.1
  rw [hT] at hEq
  exact TangentMode.noConfusion hEq

/-- Fail-closed rejection: `MeanFlow` cannot claim `normalizedPosterior`. -/
theorem checkUltraHighDContract_rejects_meanflow_normalized (inp : UltraHighDInput)
    (hM : inp.method = .exactJvpMeanFlow)
    (hC : inp.claimedCapability = .normalizedPosterior) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hEq := hv.2.2.2.1
  rw [hC] at hEq
  exact UltraHighDCapability.noConfusion hEq

/-- Fail-closed rejection: scoring-rule generators (`Engression` / Kernel / Sliced-CRPS) with
`M < 2` draws per observation are rejected (repulsion denominator `M · (M - 1) = 0`). -/
theorem checkUltraHighDContract_rejects_engression_single_draw (inp : UltraHighDInput)
    (hM : inp.method = .scoringRuleGenerator)
    (hD : inp.energyScoreDrawsM < 2) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hGe := hv.2.2.2.2
  omega

/-- Fail-closed rejection: scoring-rule generators cannot claim `normalizedPosterior`. -/
theorem checkUltraHighDContract_rejects_engression_normalized (inp : UltraHighDInput)
    (hM : inp.method = .scoringRuleGenerator)
    (hC : inp.claimedCapability = .normalizedPosterior) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  rw [hM] at hv
  have hEq := hv.2.2.2.1
  rw [hC] at hEq
  exact UltraHighDCapability.noConfusion hEq

/-- Fail-closed rejection: `KL-SOAP` with stale eigenbasis (`klSoapPrecondFreqOne = false`) is rejected. -/
theorem checkUltraHighDContract_rejects_stale_kl_soap (inp : UltraHighDInput)
    (hU : inp.usesKlSoap = true)
    (hF : inp.klSoapPrecondFreqOne = false) :
    checkUltraHighDContract inp ≠ .ok () := by
  intro hok
  have hv := checkUltraHighDContract_sound inp hok
  unfold UltraHighDValid at hv
  have hTrue := hv.2.1 hU
  rw [hF] at hTrue
  exact Bool.noConfusion hTrue

end NumenomicsPlan.SbiUltraHighDRef
