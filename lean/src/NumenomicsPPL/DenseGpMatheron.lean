import NumenomicsPPL.DenseGpDensity

/-! # Exact Matheron reconstruction by two translations and Tonelli -/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NumenomicsPPL.DenseGp

variable {n : ℕ} {K S : Mat n}

@[fun_prop]
lemma measurable_pdf (K : Mat n) : Measurable (pdf K) := by
  unfold pdf logPdf mulVec dotProduct
  fun_prop

theorem pdf_factorization (hK : K.PosDef) (hS : S.PosDef) (r x : Vec n) :
    pdf K x * pdf S (r - x) =
      pdf (K + S) r * pdf (post K S) (x - gain K S *ᵥ r) := by
  unfold pdf
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, factorization hK hS,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma shift_normalized (hK : K.PosDef) (a : Vec n) :
    ∫⁻ x, pdf K (x - a) = 1 := by
  simp_rw [sub_eq_add_neg]
  rw [lintegral_add_right_eq_self, normalized hK]

theorem marginal (hK : K.PosDef) (hS : S.PosDef) (m y : Vec n) :
    ∫⁻ f, pdf K (f - m) * pdf S (y - f) = pdf (K + S) (y - m) := by
  have he (f : Vec n) : pdf K (f - m) * pdf S (y - f) =
      pdf (K + S) (y - m) * pdf (post K S) (f - (m + gain K S *ᵥ (y - m))) := by
    simpa [sub_sub_sub_cancel_right, sub_add_eq_sub_sub] using
      pdf_factorization hK hS (y - m) (f - m)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top), shift_normalized (post_posDef hK hS), mul_one]

/-- x is a centered prior draw, e is an independent observation noise draw. -/
def matheron (K S : Mat n) (m y : Vec n) (z : Vec n × Vec n) : Vec n :=
  m + z.1 + gain K S *ᵥ (y - m - (z.1 + z.2))

private lemma translated (hK : K.PosDef) (hS : S.PosDef) (m y t : Vec n)
    (g : Vec n → ℝ≥0∞) :
    (∫⁻ x, pdf K x * pdf S (t - x) * g (m + x + gain K S *ᵥ (y - m - t))) =
      pdf (K + S) t *
        ∫⁻ f, pdf (post K S) (f - (m + gain K S *ᵥ (y - m))) * g f := by
  simp_rw [pdf_factorization hK hS, mul_assoc]
  rw [lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
  apply congrArg (fun z => pdf (K + S) t * z)
  let a := m + gain K S *ᵥ (y - m - t)
  rw [← lintegral_add_left_eq_self (fun f =>
    pdf (post K S) (f - (m + gain K S *ᵥ (y - m))) * g f) a]
  refine lintegral_congr fun x => ?_
  have h₁ : a + x - (m + gain K S *ᵥ (y - m)) = x - gain K S *ᵥ t := by
    unfold a
    rw [mulVec_sub]
    abel
  rw [h₁, show a + x = m + x + gain K S *ᵥ (y - m - t) by unfold a; abel]

/-- The simulation law, including its mean and covariance, for every observation. -/
theorem matheron_map (hK : K.PosDef) (hS : S.PosDef) (m y : Vec n) :
    ((volume.withDensity (pdf K)).prod (volume.withDensity (pdf S))).map (matheron K S m y) =
      volume.withDensity (fun f => pdf (post K S) (f - (m + gain K S *ᵥ (y - m)))) := by
  ext s hs
  let g := s.indicator (1 : Vec n → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hs
  have hA : Measurable (gain K S).mulVec := by
    unfold mulVec dotProduct
    fun_prop
  have hm : Measurable (matheron K S m y) := by
    exact (measurable_const.add measurable_fst).add
      (hA.comp (measurable_const.sub (measurable_fst.add measurable_snd)))
  have hgm : Measurable (fun z => g (matheron K S m y z)) := hg.comp hm
  have hw : Measurable (fun z : Vec n × Vec n => pdf K z.1 * pdf S z.2) :=
    ((measurable_pdf K).comp measurable_fst).mul ((measurable_pdf S).comp measurable_snd)
  have hc : Measurable (fun f => pdf (post K S) (f - (m + gain K S *ᵥ (y - m)))) :=
    (measurable_pdf _).comp (measurable_id.sub measurable_const)
  conv_lhs => rw [← lintegral_indicator_one hs]
  conv_rhs => rw [← lintegral_indicator_one hs]
  rw [lintegral_map hg hm,
    prod_withDensity (measurable_pdf K) (measurable_pdf S),
    lintegral_withDensity_eq_lintegral_mul _ hw hgm,
    lintegral_withDensity_eq_lintegral_mul _ hc hg,
    lintegral_prod _ (hw.mul hgm).aemeasurable]
  let F (x t : Vec n) := pdf K x * pdf S (t - x) * g (m + x + gain K S *ᵥ (y - m - t))
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact (((measurable_pdf K).comp measurable_fst).mul
      ((measurable_pdf S).comp (measurable_snd.sub measurable_fst))).mul
      (hg.comp ((measurable_const.add measurable_fst).add
        (hA.comp (measurable_const.sub measurable_snd))))
  calc
    _ = ∫⁻ x, ∫⁻ t, F x t := by
      refine lintegral_congr fun x => ?_
      rw [← lintegral_add_left_eq_self (F x) x]
      simp only [F, add_sub_cancel_left, Pi.mul_apply, matheron, g]
    _ = ∫⁻ t, ∫⁻ x, F x t := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      simp only [F, translated hK hS, Pi.mul_apply]
      rw [lintegral_mul_const _ (measurable_pdf _), normalized (hK.add hS), one_mul]

end NumenomicsPPL.DenseGp
