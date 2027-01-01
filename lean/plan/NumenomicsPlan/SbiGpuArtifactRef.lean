import NumenomicsPlan.SbiDiffRef

/-!
# `NumenomicsPlan.SbiGpuArtifactRef` — Layer 2 Zero-Runtime-Cost GPU Training → `.numsbi/v1` Artifact Admission Contract

Pure, computable Lean 4 executable admission checkers and proved `Except.ok () ↔ Prop`
soundness theorems modeling the GPU-to-`.numsbi/v1` precision and parity contract, with
**zero Mathlib dependencies**:

*Scope note:* These theorems establish consistency between the executable admission checker and
its explicit metadata predicates. Hardware driver behavior, numerical gradient accuracy, and
empirical posterior calibration remain downstream verification obligations.

1. **Allowlisted Backend / Hardware / Precision Guardrails (`backendArchPrecisionOk`,
   `gpuConfigAdmissible`):**
   * Uses an explicit allowlist over `(TrainBackendKind, GpuArchTier, TrainPrecisionMode)` using
     `nativeF32` (native 32-bit float without TF32 promotion — never overclaiming strict IEEE on
     Vulkan/Metal) and `ieeeF64` (CPU reference only).
   * Rejects impossible backend/hardware/precision pairings (`cpuF64` on Blackwell, `burnWgpuMetal`
     on T4, `bf16` on all 0.22.1 tiers, `silentTf32` everywhere).
   * Permits `burnCuda` on `sm_80+` / WSL2 Blackwell `sm_120` strictly when BOTH `burnGe023` and
     `cudaTf32OptOut` are attested (reflecting `burn#6140`).
   * Rejects cross-build shared persistent autotune caches on `sm_120` (`burn#6315`).
2. **Typed Parity Evidence & Training Gradient Receipt (`ParityEvidence`, `GradParityReceipt`):**
   * Eliminates missing/NaN `0` bypasses: `normalizedPosterior` requires `ParityEvidence.logDensity`
     (`nProbe ≥ 64`, `nNonfinite = 0`, median and p90 within `max(1000, 3 * cpu32Ref)` micro-nats,
     median hard cap `≤ 10000` micro-nats); `posteriorSampler` requires `ParityEvidence.sampleMap`
     (`nProbe ≥ 64`, `nNonfinite = 0`, `maxScaledDiffPpm ≤ 10000`); `cpuNative` is valid only for
     `cpuF64`; `notRun` is always rejected.
   * Requires a separate `GradParityReceipt` (`opFamiliesChecked`, `fullBatchChecked`,
     `nNonfinite = 0`) for GPU-trained artifacts (because forward `log_q` parity cannot catch
     training-time gradient bugs like `burn#6315`).
3. **Capability & Sampling Consistency (`familyProvidesSampling`, `capabilityMatchesMembers`):**
   * `normalizedPosterior` requires `ensembleNormalizedPosterior members = true`.
   * `posteriorSampler` requires non-empty simplex-normalized members where every listed family
     actually supports sampling (rejecting `nreRatioHead`, which is ratio-only!).
   * Safe downgrade of all-normalized members to `posteriorSampler` is permitted.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiGpuArtifactRef

open NumenomicsPlan.SbiDiffRef

/-- Schema version tag locked across GPU training exporter and CPU `.numsbi` loader. -/
def expectedNumsbiSchema : String := "numsbi/v1"

/-- Minimum probe batch size required for CPU-vs-GPU parity checks. -/
def minProbeCount : Nat := 64

/-- Floor tolerance in micro-nats (`1000` = `1e-3` nats) for `|GPU32 - CPU64|` vs intrinsic `f32`. -/
def parityFloorMicroNats : Nat := 1000

/-- Hard cap on median `|GPU32 - CPU64|` discrepancy in micro-nats (`10000` = `1e-2` nats). -/
def parityMedianHardCapMicroNats : Nat := 10000

/-- Maximum scaled sample-map discrepancy in parts-per-million (`10000` = `1%` of scale). -/
def maxSampleMapDiffPpm : Nat := 10000

/-- Training backend recorded in `.numsbi/v1` provenance. -/
inductive TrainBackendKind where
  | cpuF64
  | burnNdarrayF32
  | burnWgpuVulkan
  | burnWgpuMetal
  | burnCuda
  deriving DecidableEq, Repr, Inhabited

/-- Hardware tier recorded in `.numsbi/v1` provenance (`otherVulkan` includes lavapipe & WSL2 Dozen). -/
inductive GpuArchTier where
  | cpuOnly
  | nvidiaSm75T4
  | nvidiaSm80To90
  | nvidiaSm120Blackwell
  | appleMetal
  | otherVulkan
  deriving DecidableEq, Repr, Inhabited

/-- Precision mode (`nativeF32` = native 32-bit float with no TF32 promotion; never overclaims
strict IEEE-754 transcendental behavior on Vulkan/Metal). -/
inductive TrainPrecisionMode where
  | ieeeF64
  | nativeF32
  | silentTf32
  | bf16
  deriving DecidableEq, Repr, Inhabited

/-- Exported artifact statistical capability tag. -/
inductive ArtifactCapability where
  | normalizedPosterior
  | posteriorSampler
  deriving DecidableEq, Repr, Inhabited

/-- Typed forward-evaluation parity evidence preventing missing/NaN `0` bypasses. -/
inductive ParityEvidence where
  | logDensity (nProbe nNonfinite medianMicroNats p90MicroNats cpu32MedianMicroNats cpu32P90MicroNats : Nat)
  | sampleMap (nProbe nNonfinite maxScaledDiffPpm : Nat)
  | cpuNative
  | notRun
  deriving DecidableEq, Repr, Inhabited

/-- Separate training-time gradient parity receipt (VJP checks per op family + full-model batch),
required for non-`cpuF64` backends because forward `log_q` parity cannot detect gradient bugs. -/
structure GradParityReceipt where
  opFamiliesChecked : Bool
  fullBatchChecked : Bool
  nNonfinite : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Explicit allowlist over `(backend, arch, precision)` plus `burnGe023 && cudaTf32OptOut`
gating for `burnCuda` on `sm_80+` / WSL2 Blackwell `sm_120`. -/
def backendArchPrecisionOk (backend : TrainBackendKind) (arch : GpuArchTier)
    (prec : TrainPrecisionMode) (burnGe023 cudaTf32OptOut : Bool) : Bool :=
  match backend, arch, prec with
  | .cpuF64,         .cpuOnly,              .ieeeF64   => true
  | .burnNdarrayF32, .cpuOnly,              .nativeF32 => true
  | .burnWgpuVulkan, .nvidiaSm75T4,         .nativeF32 => true
  | .burnWgpuVulkan, .nvidiaSm80To90,       .nativeF32 => true
  | .burnWgpuVulkan, .nvidiaSm120Blackwell, .nativeF32 => true
  | .burnWgpuVulkan, .otherVulkan,          .nativeF32 => true
  | .burnWgpuMetal,  .appleMetal,           .nativeF32 => true
  | .burnCuda,       .nvidiaSm75T4,         .nativeF32 => true
  | .burnCuda,       .nvidiaSm80To90,       .nativeF32 => burnGe023 && cudaTf32OptOut
  | .burnCuda,       .nvidiaSm120Blackwell, .nativeF32 => burnGe023 && cudaTf32OptOut
  | _, _, _ => false

/-- Complete hardware/precision guardrail combining the allowlist with the `sm_120` autotune rule. -/
def gpuConfigAdmissible (backend : TrainBackendKind) (arch : GpuArchTier)
    (prec : TrainPrecisionMode) (burnGe023 cudaTf32OptOut sharedAutotuneCache : Bool) : Bool :=
  backendArchPrecisionOk backend arch prec burnGe023 cudaTf32OptOut &&
  !(arch == .nvidiaSm120Blackwell && sharedAutotuneCache)

theorem gpuConfigAdmissible_iff (backend : TrainBackendKind) (arch : GpuArchTier)
    (prec : TrainPrecisionMode) (burnGe023 cudaTf32OptOut sharedAutotuneCache : Bool) :
    gpuConfigAdmissible backend arch prec burnGe023 cudaTf32OptOut sharedAutotuneCache = true ↔
      (backendArchPrecisionOk backend arch prec burnGe023 cudaTf32OptOut = true ∧
       ¬ (arch = .nvidiaSm120Blackwell ∧ sharedAutotuneCache = true)) := by
  unfold gpuConfigAdmissible
  cases hok : backendArchPrecisionOk backend arch prec burnGe023 cudaTf32OptOut
  · simp
  · cases arch <;> cases sharedAutotuneCache <;> simp

theorem gpuConfigAdmissible_rejects_silent_tf32 (backend : TrainBackendKind) (arch : GpuArchTier)
    (ge023 optOut shared : Bool) :
    gpuConfigAdmissible backend arch .silentTf32 ge023 optOut shared = false := by
  unfold gpuConfigAdmissible backendArchPrecisionOk
  cases backend <;> cases arch <;> rfl

theorem gpuConfigAdmissible_rejects_bf16 (backend : TrainBackendKind) (arch : GpuArchTier)
    (ge023 optOut shared : Bool) :
    gpuConfigAdmissible backend arch .bf16 ge023 optOut shared = false := by
  unfold gpuConfigAdmissible backendArchPrecisionOk
  cases backend <;> cases arch <;> rfl

theorem gpuConfigAdmissible_rejects_mismatched_cpu_blackwell
    (prec : TrainPrecisionMode) (ge023 optOut shared : Bool) :
    gpuConfigAdmissible .cpuF64 .nvidiaSm120Blackwell prec ge023 optOut shared = false := by
  unfold gpuConfigAdmissible backendArchPrecisionOk
  cases prec <;> rfl

theorem gpuConfigAdmissible_rejects_cuda_022_blackwell (optOut shared : Bool) :
    gpuConfigAdmissible .burnCuda .nvidiaSm120Blackwell .nativeF32 false optOut shared = false := by
  unfold gpuConfigAdmissible backendArchPrecisionOk
  rfl

theorem gpuConfigAdmissible_rejects_sm120_shared_autotune (backend : TrainBackendKind)
    (prec : TrainPrecisionMode) (ge023 optOut : Bool) :
    gpuConfigAdmissible backend .nvidiaSm120Blackwell prec ge023 optOut true = false := by
  unfold gpuConfigAdmissible
  simp

/-- Predicate identifying families that actually support posterior sampling (excludes `nreRatioHead`,
which only estimates density ratios). -/
def familyProvidesSampling : SbiEstimatorFamily → Bool
  | .nreRatioHead => false
  | _ => true

/-- Capability consistency check:
* `normalizedPosterior` requires `ensembleNormalizedPosterior members = true`.
* `posteriorSampler` requires non-empty simplex-normalized members where every listed family
  provides sampling (`familyProvidesSampling = true`). All-normalized members may safely
  downgrade to `posteriorSampler`. -/
def capabilityMatchesMembers (cap : ArtifactCapability) (members : List WeightedMember) : Bool :=
  match cap with
  | .normalizedPosterior => ensembleNormalizedPosterior members
  | .posteriorSampler =>
    !members.isEmpty &&
    decide (totalMemberWeight members = simplexWeightScale) &&
    members.all (fun m => familyProvidesSampling m.family)

/-- Relative-to-intrinsic-`f32` parity check for `ParityEvidence`, strictly matched to
`(backend, capability)` and forbidding `notRun` or any non-finite probe output. -/
def parityEvidenceAdmissible (backend : TrainBackendKind) (cap : ArtifactCapability)
    (ev : ParityEvidence) : Bool :=
  match ev with
  | .notRun => false
  | .cpuNative => backend == .cpuF64
  | .logDensity nProbe nNonfinite med p90 cpu32Med cpu32P90 =>
    cap == .normalizedPosterior &&
    decide (minProbeCount ≤ nProbe) &&
    (nNonfinite == 0) &&
    decide (med ≤ max parityFloorMicroNats (3 * cpu32Med)) &&
    decide (med ≤ parityMedianHardCapMicroNats) &&
    decide (p90 ≤ max parityFloorMicroNats (3 * cpu32P90))
  | .sampleMap nProbe nNonfinite maxDiffPpm =>
    cap == .posteriorSampler &&
    decide (minProbeCount ≤ nProbe) &&
    (nNonfinite == 0) &&
    decide (maxDiffPpm ≤ maxSampleMapDiffPpm)

/-- Training-time gradient parity check: required for all non-`cpuF64` backends. -/
def gradReceiptAdmissible (backend : TrainBackendKind) (rec : GradParityReceipt) : Bool :=
  if backend == .cpuF64 then
    true
  else
    rec.opFamiliesChecked && rec.fullBatchChecked && (rec.nNonfinite == 0)

/-- Input record for the `.numsbi/v1` GPU-to-CPU artifact admission checker. -/
structure NumsbiArtifactInput where
  schema : String
  artifactId : String
  modelId : String
  simulatorVersion : String
  backend : TrainBackendKind
  arch : GpuArchTier
  precision : TrainPrecisionMode
  burnGe023 : Bool
  cudaTf32OptOut : Bool
  sharedAutotuneCache : Bool
  capability : ArtifactCapability
  members : List WeightedMember
  allWeightsFinite : Bool
  supportChartsFittedInF64 : Bool
  calibrationComputedInF64 : Bool
  parityEvidence : ParityEvidence
  gradReceipt : GradParityReceipt
  deriving DecidableEq, Repr, Inhabited

def NumsbiArtifactValid (input : NumsbiArtifactInput) : Prop :=
  input.schema = expectedNumsbiSchema ∧
  input.artifactId ≠ "" ∧
  input.modelId ≠ "" ∧
  input.simulatorVersion ≠ "" ∧
  gpuConfigAdmissible input.backend input.arch input.precision
    input.burnGe023 input.cudaTf32OptOut input.sharedAutotuneCache = true ∧
  capabilityMatchesMembers input.capability input.members = true ∧
  input.allWeightsFinite = true ∧
  input.supportChartsFittedInF64 = true ∧
  input.calibrationComputedInF64 = true ∧
  parityEvidenceAdmissible input.backend input.capability input.parityEvidence = true ∧
  gradReceiptAdmissible input.backend input.gradReceipt = true

/-- Executable `.numsbi/v1` post-export admission checker. -/
def checkNumsbiArtifactContract (input : NumsbiArtifactInput) : Except String Unit :=
  if input.schema != expectedNumsbiSchema then
    .error "NUMSBI_BAD_SCHEMA"
  else if input.artifactId == "" || input.modelId == "" || input.simulatorVersion == "" then
    .error "NUMSBI_MISSING_PROVENANCE"
  else if !gpuConfigAdmissible input.backend input.arch input.precision
            input.burnGe023 input.cudaTf32OptOut input.sharedAutotuneCache then
    .error "NUMSBI_INADMISSIBLE_GPU_CONFIG"
  else if !capabilityMatchesMembers input.capability input.members then
    .error "NUMSBI_CAPABILITY_MISMATCH"
  else if !input.allWeightsFinite then
    .error "NUMSBI_NONFINITE_WEIGHTS"
  else if !input.supportChartsFittedInF64 then
    .error "NUMSBI_SUPPORT_CHARTS_NOT_F64"
  else if !input.calibrationComputedInF64 then
    .error "NUMSBI_CALIBRATION_NOT_F64"
  else if !parityEvidenceAdmissible input.backend input.capability input.parityEvidence then
    .error "NUMSBI_PARITY_EVIDENCE_FAILED"
  else if !gradReceiptAdmissible input.backend input.gradReceipt then
    .error "NUMSBI_GRAD_RECEIPT_FAILED"
  else
    .ok ()

theorem checkNumsbiArtifactContract_sound (input : NumsbiArtifactInput) :
    checkNumsbiArtifactContract input = .ok () ↔ NumsbiArtifactValid input := by
  unfold checkNumsbiArtifactContract NumsbiArtifactValid
  by_cases hsch : input.schema = expectedNumsbiSchema
  · have hns : (input.schema != expectedNumsbiSchema) = false := by simp [hsch]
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
          cases hgpu : gpuConfigAdmissible input.backend input.arch input.precision
                        input.burnGe023 input.cudaTf32OptOut input.sharedAutotuneCache
          · simp
          · cases hcap : capabilityMatchesMembers input.capability input.members
            · simp
            · cases hfin : input.allWeightsFinite
              · simp
              · cases hsup : input.supportChartsFittedInF64
                · simp
                · cases hcal : input.calibrationComputedInF64
                  · simp
                  · cases hpar : parityEvidenceAdmissible input.backend input.capability input.parityEvidence
                    · simp
                    · cases hgr : gradReceiptAdmissible input.backend input.gradReceipt
                      · simp
                      · simp [hsch, ha, hm, hs]
  · have hns : (input.schema != expectedNumsbiSchema) = true := by simp [hsch]
    rw [hns]; simp only [↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨hs, _⟩; exact absurd hs hsch

/-- Rejects any `.numsbi/v1` artifact claiming `normalizedPosterior` when any listed member is
non-normalized. -/
theorem checkNumsbiArtifactContract_rejects_capability_escalation
    (input : NumsbiArtifactInput)
    (hcap : input.capability = .normalizedPosterior)
    (m : WeightedMember) (hmem : m ∈ input.members)
    (hbad : familyProvidesNormalizedPosterior m.family = false) :
    checkNumsbiArtifactContract input ≠ .ok () := by
  intro hok
  have hv := (checkNumsbiArtifactContract_sound input).mp hok
  unfold NumsbiArtifactValid at hv
  have hcm := hv.2.2.2.2.2.1
  rw [hcap] at hcm
  unfold capabilityMatchesMembers at hcm
  have hrej := ensembleNormalizedPosterior_rejects_nonNormalized input.members m hmem hbad
  rw [hrej] at hcm
  cases hcm

/-- Rejects `nreRatioHead` under `posteriorSampler` (ratio heads cannot sample). -/
theorem checkNumsbiArtifactContract_rejects_nre_as_sampler
    (input : NumsbiArtifactInput)
    (hcap : input.capability = .posteriorSampler)
    (m : WeightedMember) (hmem : m ∈ input.members)
    (hnre : m.family = .nreRatioHead) :
    checkNumsbiArtifactContract input ≠ .ok () := by
  intro hok
  have hv := (checkNumsbiArtifactContract_sound input).mp hok
  unfold NumsbiArtifactValid at hv
  have hcm := hv.2.2.2.2.2.1
  rw [hcap] at hcm
  unfold capabilityMatchesMembers at hcm
  simp only [Bool.and_eq_true, List.all_eq_true] at hcm
  have hf := hcm.2 m hmem
  rw [hnre] at hf
  cases hf

/-- Rejects any artifact with `ParityEvidence.notRun`. -/
theorem checkNumsbiArtifactContract_rejects_unrun_parity (input : NumsbiArtifactInput)
    (hnot : input.parityEvidence = .notRun) :
    checkNumsbiArtifactContract input ≠ .ok () := by
  intro hok
  have hv := (checkNumsbiArtifactContract_sound input).mp hok
  unfold NumsbiArtifactValid at hv
  have hp := hv.2.2.2.2.2.2.2.2.2.1
  rw [hnot] at hp
  cases hp

/-- Rejects any GPU-trained artifact whose support charts or whitening were fitted in `f32`. -/
theorem checkNumsbiArtifactContract_rejects_f32_support_charts (input : NumsbiArtifactInput)
    (hf32 : input.supportChartsFittedInF64 = false) :
    checkNumsbiArtifactContract input ≠ .ok () := by
  intro hok
  have hv := (checkNumsbiArtifactContract_sound input).mp hok
  unfold NumsbiArtifactValid at hv
  rw [hf32] at hv
  exact Bool.false_ne_true hv.2.2.2.2.2.2.2.1

end NumenomicsPlan.SbiGpuArtifactRef
