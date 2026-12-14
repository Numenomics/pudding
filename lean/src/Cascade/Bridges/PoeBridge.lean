import Cascade.Specs.EnginePhase2Spec
/-!
# Cascade vNext, Feynman-PoE-Bridge: Dirichlet ratio, quadratic completion, unbiasedness

Proofs of the `poe_*` targets of `CascadeVNext.Phase2Spec` (§6), for
`numenomics-vnext/src/tce/poe.rs`:

* `poe_log_alpha_ratio`: `log_alpha_ratio` is the log of `Π_k A_k^{ν_k} / (Σ_k α_k A_k)^S`;
* `poe_quadratic_completion`: `Σ_k w_k (θ - μ_k)ᵀ P_k (θ - μ_k)` is one quadratic form around
  `m` (with `P_α m = b_α`) plus `c_α = Σ_k w_k μ_kᵀ P_k μ_k - mᵀ b_α`;
* `poe_c_alpha_nonneg`: `c_α ≥ 0` for positive semidefinite experts;
* `poe_bridge_unbiased`, `poe_bridge_batch_unbiased`: the bridge weight
  `π(θ) p_c(α | θ) / r₀(α, θ)` has expectation `∫ π` under `r₀`, for one draw and for the mean
  of `n` draws (Tonelli, integrating `α` first against the normalised conditional).
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Poe

variable {d : ℕ}

/-- For a symmetric matrix the bilinear form `x, y ↦ yᵀ M x` is symmetric. -/
lemma dot_mulVec_symm {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) (x y : Fin d → ℝ) :
    y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hM]

/-- `(x - y)ᵀ M (x - y) = xᵀ M x - 2 xᵀ M y + yᵀ M y` for symmetric `M`. -/
lemma quad_sub {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) (x y : Fin d → ℝ) :
    (x - y) ⬝ᵥ (M *ᵥ (x - y))
      = x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_mulVec_symm hM x y]
  ring

lemma sum_smul_mulVec {K : Type*} (s : Finset K) (w : K → ℝ)
    (P : K → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (∑ k ∈ s, w k • P k) *ᵥ x = ∑ k ∈ s, w k • (P k *ᵥ x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, smul_mulVec, ih]

lemma dot_sum_smul {K : Type*} (s : Finset K) (w : K → ℝ) (v : K → Fin d → ℝ)
    (x : Fin d → ℝ) : x ⬝ᵥ (∑ k ∈ s, w k • v k) = ∑ k ∈ s, w k * (x ⬝ᵥ v k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dotProduct_add, dotProduct_smul, ih,
      smul_eq_mul]

lemma transpose_sum_smul {K : Type*} [Fintype K] (w : K → ℝ)
    (P : K → Matrix (Fin d) (Fin d) ℝ) (hP : ∀ k, (P k)ᵀ = P k) :
    (∑ k, w k • P k)ᵀ = ∑ k, w k • P k := by
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, hP k]

end Poe

theorem poe_log_alpha_ratio : Spec2.poe_log_alpha_ratio := by
  unfold Spec2.poe_log_alpha_ratio
  intro K _ nu A alpha hA hS
  unfold Poe.logAlphaRatio
  have hpow : ∀ k, A k ^ nu k ≠ 0 := fun k => (Real.rpow_pos_of_pos (hA k) _).ne'
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun k _ => hpow k)
      (Real.rpow_pos_of_pos hS _).ne', Real.log_prod (fun k _ => hpow k), Real.log_rpow hS]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Real.log_rpow (hA k) _

theorem poe_quadratic_completion : Spec2.poe_quadratic_completion := by
  unfold Spec2.poe_quadratic_completion
  intro K _ d wt Pk mu m theta hsym hm
  have hPsym := Poe.transpose_sum_smul wt Pk hsym
  have hl : theta ⬝ᵥ ((∑ k, wt k • Pk k) *ᵥ theta)
      = ∑ k, wt k * (theta ⬝ᵥ (Pk k *ᵥ theta)) := by
    rw [Poe.sum_smul_mulVec, Poe.dot_sum_smul]
  have hb : theta ⬝ᵥ ∑ k, wt k • (Pk k *ᵥ mu k)
      = ∑ k, wt k * (theta ⬝ᵥ (Pk k *ᵥ mu k)) := Poe.dot_sum_smul _ _ _ _
  have hL : ∑ k, wt k * ((theta - mu k) ⬝ᵥ (Pk k *ᵥ (theta - mu k)))
      = ∑ k, wt k * (theta ⬝ᵥ (Pk k *ᵥ theta))
        - 2 * ∑ k, wt k * (theta ⬝ᵥ (Pk k *ᵥ mu k))
        + ∑ k, wt k * (mu k ⬝ᵥ (Pk k *ᵥ mu k)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Poe.quad_sub (hsym k)]
    ring
  rw [hL, Poe.quad_sub hPsym, hm, hl, hb]
  ring

theorem poe_c_alpha_nonneg : Spec2.poe_c_alpha_nonneg := by
  unfold Spec2.poe_c_alpha_nonneg
  intro K _ d wt Pk mu m hw hpsd hm
  have hsym : ∀ k, (Pk k)ᵀ = Pk k := fun k => by
    have h := (hpsd k).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hc := poe_quadratic_completion wt Pk mu m m hsym hm
  rw [sub_self, zero_dotProduct, zero_add] at hc
  rw [← hc]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ?_
  have h := (hpsd k).dotProduct_mulVec_nonneg (m - mu k)
  rwa [star_trivial] at h

theorem poe_bridge_unbiased : Spec2.poe_bridge_unbiased := by
  unfold Spec2.poe_bridge_unbiased
  intro A Θ _ _ lam nu _ _ r0 tgt pc hr0 htgt hpc h0 htop hnorm
  have hF : Measurable fun z : A × Θ => tgt z.2 * pc z / r0 z := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hr0 hF]
  have hpt : ∀ z, (r0 * fun z : A × Θ => tgt z.2 * pc z / r0 z) z = tgt z.2 * pc z :=
    fun z => ENNReal.mul_div_cancel (h0 z) (htop z)
  refine (lintegral_congr hpt).trans ?_
  rw [lintegral_prod_symm (fun z : A × Θ => tgt z.2 * pc z)
    ((htgt.comp measurable_snd).mul hpc).aemeasurable]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ a, tgt θ * pc (a, θ) ∂lam = tgt θ
  rw [lintegral_const_mul _ (show Measurable fun a => pc (a, θ) from
    hpc.comp (measurable_id.prodMk measurable_const)), hnorm, mul_one]

theorem poe_bridge_batch_unbiased : Spec2.poe_bridge_batch_unbiased := by
  unfold Spec2.poe_bridge_batch_unbiased
  intro Ω A Θ _ _ _ P lam nu _ _ r0 tgt pc n D hr0 htgt hpc h0 htop hnorm hn hD hmap
  have hF : Measurable fun z : A × Θ => tgt z.2 * pc z / r0 z := by fun_prop
  have hi : ∀ i, ∫⁻ ω, tgt (D i ω).2 * pc (D i ω) / r0 (D i ω) ∂P = ∫⁻ θ, tgt θ ∂nu :=
    fun i => by
      rw [← poe_bridge_unbiased lam nu r0 tgt pc hr0 htgt hpc h0 htop hnorm, ← hmap i,
        lintegral_map hF (hD i)]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hrw : ∀ ω, (∑ i, tgt (D i ω).2 * pc (D i ω) / r0 (D i ω)) / (n : ℝ≥0∞)
      = (∑ i, tgt (D i ω).2 * pc (D i ω) / r0 (D i ω)) * (n : ℝ≥0∞)⁻¹ :=
    fun ω => div_eq_mul_inv _ _
  rw [lintegral_congr hrw, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hn0),
    lintegral_finsetSum _ fun i _ =>
      (show Measurable fun ω => tgt (D i ω).2 * pc (D i ω) / r0 (D i ω) from hF.comp (hD i)),
    Finset.sum_congr rfl fun i _ => hi i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    ← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

end CascadeVNext
