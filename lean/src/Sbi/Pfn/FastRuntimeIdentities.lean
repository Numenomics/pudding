import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast runtime identities for SBI CAP, PFN, and TailFlow

Formalizes the exact mathematical identities behind the Win #17 runtime
optimizations in `numenomics-sbi`:

1. Exact closed-form Student-t(ν = 3) CDF and tail identities (eliminating the
   incomplete-beta continued fraction in `pfn::numerics::tail`), plus the
   complementary `arctan(1/t)` large-argument tail identity and Cauchy (ν = 1)
   identity.
2. Context-invariant caching for CAP Block Conditional SIR (`cap::block_csir_step`):
   evaluating `K` candidates against cached `(summary, head_params)` is
   identical to re-encoding the fixed context for each candidate.
3. Factorized bilinear-input layer forward and backward identities for
   `TailFlowSbi::fit` (`ratio_net.l0` on all `B × B` pairs `[s_i; x_j]`).
-/

noncomputable section

open Finset

namespace Cascade.SbiFastRuntimeSpec

/-- Closed-form Student-t(ν = 3) CDF. -/
def studentT3Cdf (x : ℝ) : ℝ :=
  1 / 2 + (1 / Real.pi) * (Real.arctan (x / Real.sqrt 3) +
    (x / Real.sqrt 3) / (1 + x ^ 2 / 3))

/-- Closed-form Student-t(ν = 3) upper tail `1 - F_3(x)`. -/
def studentT3Tail (x : ℝ) : ℝ :=
  1 / 2 - (1 / Real.pi) * (Real.arctan (x / Real.sqrt 3) +
    (x / Real.sqrt 3) / (1 + x ^ 2 / 3))

/-- Exact Student-t(ν = 3) probability density function. -/
def studentT3Pdf (x : ℝ) : ℝ :=
  (2 / (Real.pi * Real.sqrt 3)) * (1 + x ^ 2 / 3) ^ (-2 : ℤ)

/-- Closed-form Cauchy / Student-t(ν = 1) CDF. -/
def studentT1Cdf (x : ℝ) : ℝ :=
  1 / 2 + Real.arctan x / Real.pi

/-- Specification: derivative of `studentT3Cdf` equals the exact Student-t(3) PDF. -/
def student_t3_cdf_deriv : Prop :=
  ∀ x : ℝ, deriv studentT3Cdf x = studentT3Pdf x

/-- Specification: symmetry, origin value, strict monotonicity, and tail identities for `studentT3Cdf`. -/
def student_t3_cdf_properties : Prop :=
  studentT3Cdf 0 = 1 / 2 ∧
  (∀ x : ℝ, studentT3Cdf (-x) = 1 - studentT3Cdf x) ∧
  StrictMono studentT3Cdf ∧
  (∀ x : ℝ, 1 - studentT3Cdf x = studentT3Tail x) ∧
  (∀ x : ℝ, studentT3Tail |x| = min (studentT3Cdf x) (1 - studentT3Cdf x))

/-- Specification: complementary `arctan(1/t)` identity avoiding cancellation in the far tail. -/
def student_t3_tail_inv_formula : Prop :=
  ∀ t : ℝ, 0 < t →
    studentT3Tail (Real.sqrt 3 * t) = (Real.arctan t⁻¹ - t / (1 + t ^ 2)) / Real.pi

/-- Specification: Cauchy / Student-t(ν = 1) CDF derivative and symmetry. -/
def student_t1_cdf_properties : Prop :=
  (∀ x : ℝ, deriv studentT1Cdf x = (Real.pi * (1 + x ^ 2))⁻¹) ∧
  studentT1Cdf 0 = 1 / 2 ∧
  (∀ x : ℝ, studentT1Cdf (-x) = 1 - studentT1Cdf x) ∧
  StrictMono studentT1Cdf

/-- Replace coordinates in active block `B` of full parameter vector `θ` with `cand`,
leaving all fixed context coordinates `i ∉ B` unchanged. -/
def updateBlock {D : ℕ} (B : Finset (Fin D)) (θ cand : Fin D → ℝ) : Fin D → ℝ :=
  fun i => if i ∈ B then cand i else θ i

/-- Zero-mask coordinates in active block `B`, exposing only the fixed context `i ∉ B`
to the CAP encoder. -/
def maskBlock {D : ℕ} (B : Finset (Fin D)) (θ : Fin D → ℝ) : Fin D → ℝ :=
  fun i => if i ∈ B then 0 else θ i

/-- Specification: CAP Block CSIR context-masking & caching soundness.
Updating the active block `B` of an incumbent state `θ` with any candidate `cands k` leaves the
masked context `maskBlock B (updateBlock B θ (cands k))` identical to `maskBlock B θ` (and
every masked linear context projection equal to its `Bᶜ`-sum). Consequently, caching
`(cachedSummary, cachedParams)` once from `maskBlock B θ` produces the exact same neural
conditional log-density and candidate importance log-weight as re-encoding the full candidate
state `updateBlock B θ (cands k)` for every candidate `k : Fin K`. -/
def cap_block_csir_context_caching : Prop :=
  ∀ {Obs Summ Params : Type} {D H K : ℕ}
    (B : Finset (Fin D))
    (W : Fin H → Fin D → ℝ)
    (enc : (Fin D → ℝ) → Obs → Summ)
    (head : Summ → Params)
    (evalNeural : (Fin D → ℝ) → Params → ℝ)
    (combineDef : ℝ → (Fin D → ℝ) → ℝ)
    (logTarget : (Fin D → ℝ) → ℝ)
    (θ : Fin D → ℝ)
    (y : Obs)
    (cands : Fin K → Fin D → ℝ),
    let cachedSummary := enc (maskBlock B θ) y
    let cachedParams := head cachedSummary
    (∀ k : Fin K, maskBlock B (updateBlock B θ (cands k)) = maskBlock B θ) ∧
    (∀ k : Fin K, ∀ r : Fin H,
      ∑ i : Fin D, W r i * maskBlock B (updateBlock B θ (cands k)) i =
        ∑ i ∈ Bᶜ, W r i * θ i) ∧
    (∀ k : Fin K,
      let θ_k := updateBlock B θ (cands k)
      evalNeural (cands k) cachedParams =
        evalNeural (cands k) (head (enc (maskBlock B θ_k) y))) ∧
    (∀ k : Fin K,
      let θ_k := updateBlock B θ (cands k)
      logTarget θ_k - combineDef (evalNeural (cands k) cachedParams) (cands k) =
        logTarget θ_k -
          combineDef (evalNeural (cands k) (head (enc (maskBlock B θ_k) y))) (cands k))

/-- Specification: factorized bilinear-input layer forward and backward identities for
`TailFlowSbi::fit` over all `B × B` pairs `[s_i; x_j]`. -/
def tailflow_factorized_ratio_layer : Prop :=
  ∀ {B sd d h : ℕ}
    (W : Fin h → Fin sd ⊕ Fin d → ℝ)
    (b : Fin h → ℝ)
    (S : Fin B → Fin sd → ℝ)
    (X : Fin B → Fin d → ℝ)
    (dZ : Fin B → Fin B → Fin h → ℝ),
    let Ws : Fin h → Fin sd → ℝ := fun r c => W r (Sum.inl c)
    let Wx : Fin h → Fin d → ℝ := fun r c => W r (Sum.inr c)
    let rowSum : Fin B → Fin h → ℝ := fun i r => ∑ j : Fin B, dZ i j r
    let colSum : Fin B → Fin h → ℝ := fun j r => ∑ i : Fin B, dZ i j r
    (∀ i j r,
      (∑ c : Fin sd ⊕ Fin d, W r c * Sum.elim (S i) (X j) c) + b r =
      ((∑ c : Fin sd, Ws r c * S i c) + b r) + ∑ c : Fin d, Wx r c * X j c) ∧
    (∀ r c,
      ∑ i : Fin B, ∑ j : Fin B, dZ i j r * S i c =
      ∑ i : Fin B, rowSum i r * S i c) ∧
    (∀ r c,
      ∑ i : Fin B, ∑ j : Fin B, dZ i j r * X j c =
      ∑ j : Fin B, colSum j r * X j c) ∧
    (∀ i c,
      ∑ j : Fin B, ∑ r : Fin h, dZ i j r * Ws r c =
      ∑ r : Fin h, rowSum i r * Ws r c)

end Cascade.SbiFastRuntimeSpec

namespace Cascade.SbiFastRuntime

open Cascade.SbiFastRuntimeSpec

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by
  positivity

private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 :=
  ne_of_gt sqrt3_pos

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma one_add_x_sq_div_three_pos (x : ℝ) : 0 < 1 + x ^ 2 / 3 := by
  positivity

private lemma u_sq_eq (x : ℝ) : (x / Real.sqrt 3) ^ 2 = x ^ 2 / 3 := by
  rw [div_pow, sqrt3_sq]

private lemma studentT3Cdf_hasDerivAt (x : ℝ) :
    HasDerivAt studentT3Cdf (studentT3Pdf x) x := by
  unfold studentT3Cdf studentT3Pdf
  have hsqrt : Real.sqrt 3 ≠ 0 := sqrt3_ne_zero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : 1 + x ^ 2 / 3 ≠ 0 := ne_of_gt (one_add_x_sq_div_three_pos x)
  have hu : HasDerivAt (fun y : ℝ => y / Real.sqrt 3) (1 / Real.sqrt 3) x := by
    simpa using (hasDerivAt_id x).div_const (Real.sqrt 3)
  have harctan :
      HasDerivAt (fun y : ℝ => Real.arctan (y / Real.sqrt 3))
        ((1 + (x / Real.sqrt 3) ^ 2)⁻¹ * (1 / Real.sqrt 3)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x / Real.sqrt 3)).comp x hu
  have hden_deriv :
      HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 3) (2 * x / 3) x := by
    have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hx2d : HasDerivAt (fun y : ℝ => y ^ 2 / 3) (2 * x / 3) x :=
      hx2.div_const 3
    simpa using hx2d.const_add 1
  have hfrac :
      HasDerivAt (fun y : ℝ => (y / Real.sqrt 3) / (1 + y ^ 2 / 3))
        (((1 / Real.sqrt 3) * (1 + x ^ 2 / 3) - (x / Real.sqrt 3) * (2 * x / 3)) /
          (1 + x ^ 2 / 3) ^ 2) x :=
    hu.div hden_deriv hden
  have hsum := harctan.add hfrac
  have hmul := hsum.const_mul (1 / Real.pi)
  have hfull := hmul.const_add (1 / 2 : ℝ)
  refine hfull.congr_deriv ?_
  rw [u_sq_eq, zpow_neg, zpow_two]
  field_simp [hsqrt, hpi, hden]
  ring

theorem student_t3_cdf_deriv :
    Cascade.SbiFastRuntimeSpec.student_t3_cdf_deriv := by
  intro x
  exact (studentT3Cdf_hasDerivAt x).deriv

theorem student_t3_cdf_properties :
    Cascade.SbiFastRuntimeSpec.student_t3_cdf_properties := by
  have hzero : studentT3Cdf 0 = 1 / 2 := by
    unfold studentT3Cdf
    simp
  have hneg : ∀ x : ℝ, studentT3Cdf (-x) = 1 - studentT3Cdf x := by
    intro x
    unfold studentT3Cdf
    rw [neg_div, Real.arctan_neg, neg_sq]
    ring
  have hmono : StrictMono studentT3Cdf := by
    apply strictMono_of_deriv_pos
    intro x
    rw [student_t3_cdf_deriv x]
    unfold studentT3Pdf
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt : 0 < Real.sqrt 3 := sqrt3_pos
    have hden : 0 < 1 + x ^ 2 / 3 := one_add_x_sq_div_three_pos x
    rw [zpow_neg, zpow_two]
    positivity
  have htail : ∀ x : ℝ, 1 - studentT3Cdf x = studentT3Tail x := by
    intro x
    unfold studentT3Cdf studentT3Tail
    ring
  have habs : ∀ x : ℝ, studentT3Tail |x| = min (studentT3Cdf x) (1 - studentT3Cdf x) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, ← htail x]
      have hge : 1 / 2 ≤ studentT3Cdf x := by
        rw [← hzero]
        exact hmono.monotone hx
      rw [min_eq_right (by linarith)]
    · rw [abs_of_nonpos hx, ← htail (-x), hneg x]
      have hle : studentT3Cdf x ≤ 1 / 2 := by
        rw [← hzero]
        exact hmono.monotone hx
      rw [min_eq_left (by linarith)]
      ring
  exact ⟨hzero, hneg, hmono, htail, habs⟩

theorem student_t3_tail_inv_formula :
    Cascade.SbiFastRuntimeSpec.student_t3_tail_inv_formula := by
  intro t ht
  unfold studentT3Tail
  have hsqrt : Real.sqrt 3 ≠ 0 := sqrt3_ne_zero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Real.sqrt 3 * t / Real.sqrt 3 = t := by
    field_simp [hsqrt]
  have h2 : (Real.sqrt 3 * t) ^ 2 / 3 = t ^ 2 := by
    rw [mul_pow, sqrt3_sq]
    ring
  rw [h1, h2]
  have hatan : Real.arctan t⁻¹ = Real.pi / 2 - Real.arctan t :=
    Real.arctan_inv_of_pos ht
  rw [hatan]
  field_simp [hpi]
  ring

theorem student_t1_cdf_properties :
    Cascade.SbiFastRuntimeSpec.student_t1_cdf_properties := by
  have hderiv : ∀ x : ℝ, deriv studentT1Cdf x = (Real.pi * (1 + x ^ 2))⁻¹ := by
    intro x
    have hd : HasDerivAt studentT1Cdf ((Real.pi * (1 + x ^ 2))⁻¹) x := by
      unfold studentT1Cdf
      have h := ((Real.hasDerivAt_arctan x).div_const Real.pi).const_add (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hden : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hpi, hden]
    exact hd.deriv
  have hzero : studentT1Cdf 0 = 1 / 2 := by
    unfold studentT1Cdf
    simp
  have hneg : ∀ x : ℝ, studentT1Cdf (-x) = 1 - studentT1Cdf x := by
    intro x
    unfold studentT1Cdf
    rw [Real.arctan_neg]
    ring
  have hmono : StrictMono studentT1Cdf := by
    apply strictMono_of_deriv_pos
    intro x
    rw [hderiv x]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  exact ⟨hderiv, hzero, hneg, hmono⟩

theorem cap_block_csir_context_caching :
    Cascade.SbiFastRuntimeSpec.cap_block_csir_context_caching := by
  intro Obs Summ Params D H K B W enc head evalNeural combineDef logTarget θ y cands
    cachedSummary cachedParams
  have hmask : ∀ k : Fin K, maskBlock B (updateBlock B θ (cands k)) = maskBlock B θ := by
    intro k
    funext i
    by_cases hi : i ∈ B <;> simp [maskBlock, updateBlock, hi]
  refine ⟨hmask, ?_, ?_, ?_⟩
  · intro k r
    rw [hmask k]
    have hsplit :
        (∑ i : Fin D, W r i * maskBlock B θ i) =
          (∑ i ∈ B, W r i * maskBlock B θ i) + ∑ i ∈ Bᶜ, W r i * maskBlock B θ i := by
      rw [← Finset.sum_add_sum_compl B (fun i => W r i * maskBlock B θ i)]
    rw [hsplit]
    have hB : ∑ i ∈ B, W r i * maskBlock B θ i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [maskBlock, hi]
    have hBc : ∑ i ∈ Bᶜ, W r i * maskBlock B θ i = ∑ i ∈ Bᶜ, W r i * θ i :=
      Finset.sum_congr rfl fun i hi => by
        have hnot : i ∉ B := Finset.mem_compl.mp hi
        simp [maskBlock, hnot]
    rw [hB, zero_add, hBc]
  · intro k
    dsimp only [cachedParams, cachedSummary]
    rw [hmask k]
  · intro k
    dsimp only [cachedParams, cachedSummary]
    rw [hmask k]

theorem tailflow_factorized_ratio_layer :
    Cascade.SbiFastRuntimeSpec.tailflow_factorized_ratio_layer := by
  intro B sd d h W b S X dZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j r
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  · intro r c
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_mul]
  · intro r c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_mul]
  · intro i c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.sum_mul]

end Cascade.SbiFastRuntime
