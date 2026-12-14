import Cascade.Specs.Milestone3Spec

/-!
# Numenomics Cascade v5.4 — Milestone 3, Slice 4: Multinomial NUTS Orbit Invariance

Proves Targets 21–27 of `Cascade/Milestone3Spec.lean`:
- `noUTurnRhoReversalSym`
- `mergedNoUTurnReversalSym`
- `orbitDiameterReversalSym`
- `buildTreeMultinomialExact`
- `biasedProgressiveBoltzmannInvariant`
- `nutsOrbitKernelInvariant`
- `nutsTransitionMarginalInvariant`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.NutsOrbit

/-! ## Helpers -/

private lemma vecDot_neg_mulVec_neg {d : ℕ} (MInv : Matrix (Fin d) (Fin d) ℝ) (a b : Vec d) :
    vecDot (-a) (MInv *ᵥ (-b)) = vecDot a (MInv *ᵥ b) := by
  simp only [vecDot, Matrix.mulVec_neg, Pi.neg_apply, neg_mul_neg]

private lemma fin_pow2_sum_split {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : Fin (2 ^ (d + 1)) → M) :
    ∑ j : Fin (2 ^ (d + 1)), f j =
      (∑ j : Fin (2 ^ d), f ⟨j.1, by omega⟩) +
      (∑ j : Fin (2 ^ d), f ⟨2 ^ d + j.1, by omega⟩) := by
  have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by omega
  let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
    finSumFinEquiv.trans (finCongr h2)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    ext
    simp [e]
  · refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    ext
    simp [e]
    omega

private lemma fin_pow2_sum_pos (d : ℕ) (w : Fin (2 ^ d) → ℝ) (hw : ∀ i, 0 < w i) :
    0 < ∑ j : Fin (2 ^ d), w j := by
  have hne : (Finset.univ : Finset (Fin (2 ^ d))).Nonempty := by
    refine ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => hw j) hne

private lemma mul_min_one_div_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * min 1 (a / b) = a * min 1 (b / a) := by
  rw [mul_min_of_nonneg _ _ hb.le, mul_min_of_nonneg _ _ ha.le,
    mul_one, mul_one, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ ha.ne', min_comm]

private lemma orbitEnergyGuard_reverse_mp {n : ℕ} (H : Fin n → ℝ) (maxDeltaH : ℝ)
    (h : orbitEnergyGuard H maxDeltaH) :
    orbitEnergyGuard (fun i : Fin n => H ⟨n - 1 - i.1, by omega⟩) maxDeltaH := by
  refine ⟨fun i j => h.1 ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - j.1, by omega⟩, fun i hi => ?_⟩
  dsimp only
  have h1 := h.2 (n - 2 - i) (by omega)
  have heq1 : (⟨n - 1 - (i + 1), by omega⟩ : Fin n) = ⟨n - 2 - i, by omega⟩ := by
    ext
    dsimp
    omega
  have heq2 : (⟨n - 1 - i, by omega⟩ : Fin n) = ⟨n - 2 - i + 1, by omega⟩ := by
    ext
    dsimp
    omega
  rw [heq1, heq2, abs_sub_comm]
  exact h1

private lemma zIter_eq_zpow {α : Type*} (Φ ΦInv : α → α)
    (hLeft : ∀ z, ΦInv (Φ z) = z) (hRight : ∀ z, Φ (ΦInv z) = z)
    (k : ℤ) (z : α) :
    zIter Φ ΦInv k z = ((⟨Φ, ΦInv, hLeft, hRight⟩ : Equiv.Perm α) ^ k) z := by
  let e : Equiv.Perm α := ⟨Φ, ΦInv, hLeft, hRight⟩
  cases k with
  | ofNat n =>
    change Φ^[n] z = (e ^ (n : ℤ)) z
    rw [zpow_natCast]
    exact (Equiv.Perm.iterate_eq_pow e n ▸ rfl)
  | negSucc n =>
    change ΦInv^[n + 1] z = (e ^ Int.negSucc n) z
    rw [zpow_negSucc, ← inv_pow]
    exact (Equiv.Perm.iterate_eq_pow e⁻¹ (n + 1) ▸ rfl)

private lemma zIter_add {α : Type*} (Φ ΦInv : α → α)
    (hLeft : ∀ z, ΦInv (Φ z) = z) (hRight : ∀ z, Φ (ΦInv z) = z)
    (a b : ℤ) (z : α) :
    zIter Φ ΦInv a (zIter Φ ΦInv b z) = zIter Φ ΦInv (a + b) z := by
  rw [zIter_eq_zpow Φ ΦInv hLeft hRight a,
    zIter_eq_zpow Φ ΦInv hLeft hRight b,
    zIter_eq_zpow Φ ΦInv hLeft hRight (a + b),
    _root_.zpow_add, Equiv.Perm.mul_apply]

private lemma measurePreserving_inv {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (Φ ΦInv : α → α) (hΦMeas : Measurable Φ) (hInvMeas : Measurable ΦInv)
    (hLeft : ∀ z, ΦInv (Φ z) = z) (hMP : MeasurePreserving Φ μ₀ μ₀) :
    MeasurePreserving ΦInv μ₀ μ₀ := by
  refine ⟨hInvMeas, ?_⟩
  calc
    Measure.map ΦInv μ₀ = Measure.map ΦInv (Measure.map Φ μ₀) := by rw [hMP.map_eq]
    _ = Measure.map (ΦInv ∘ Φ) μ₀ := Measure.map_map hInvMeas hΦMeas
    _ = Measure.map id μ₀ := by rw [show ΦInv ∘ Φ = id from funext hLeft]
    _ = μ₀ := Measure.map_id

private lemma measurePreserving_iterate {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (f : α → α) (hf : MeasurePreserving f μ₀ μ₀) :
    ∀ n : ℕ, MeasurePreserving (f^[n]) μ₀ μ₀
  | 0 => MeasurePreserving.id μ₀
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (measurePreserving_iterate μ₀ f hf n).comp hf

private lemma measurePreserving_zIter {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (Φ ΦInv : α → α) (hΦMeas : Measurable Φ) (hInvMeas : Measurable ΦInv)
    (hLeft : ∀ z, ΦInv (Φ z) = z) (hMP : MeasurePreserving Φ μ₀ μ₀) (k : ℤ) :
    MeasurePreserving (zIter Φ ΦInv k) μ₀ μ₀ := by
  cases k with
  | ofNat n =>
    exact measurePreserving_iterate μ₀ Φ hMP n
  | negSucc n =>
    have hMPInv := measurePreserving_inv μ₀ Φ ΦInv hΦMeas hInvMeas hLeft hMP
    exact measurePreserving_iterate μ₀ ΦInv hMPInv (n + 1)

/-! ## Target 21: `noUTurnRhoReversalSym` -/

theorem noUTurnRhoReversalSym : Cascade.noUTurnRhoReversalSym := by
  intro d MInv _hSym rho pMinus pPlus
  unfold noUTurnRho
  rw [vecDot_neg_mulVec_neg, vecDot_neg_mulVec_neg, and_comm]

/-! ## Target 22: `mergedNoUTurnReversalSym` -/

theorem mergedNoUTurnReversalSym : Cascade.mergedNoUTurnReversalSym := by
  intro d MInv hSym checkCross L R
  dsimp only [mergedNoUTurn, SubTreeMom.reverse]
  have h1 : noUTurnRho MInv (-R.pSum + -L.pSum) (-R.pPlus) (-L.pMinus) ↔
      noUTurnRho MInv (L.pSum + R.pSum) L.pMinus R.pPlus := by
    have hsum : -R.pSum + -L.pSum = -(L.pSum + R.pSum) := by
      rw [neg_add, add_comm]
    rw [hsum]
    exact noUTurnRhoReversalSym MInv hSym (L.pSum + R.pSum) L.pMinus R.pPlus
  have h2 : noUTurnRho MInv (-R.pSum + -L.pPlus) (-R.pPlus) (-L.pPlus) ↔
      noUTurnRho MInv (L.pPlus + R.pSum) L.pPlus R.pPlus := by
    have hsum : -R.pSum + -L.pPlus = -(L.pPlus + R.pSum) := by
      rw [neg_add, add_comm]
    rw [hsum]
    exact noUTurnRhoReversalSym MInv hSym (L.pPlus + R.pSum) L.pPlus R.pPlus
  have h3 : noUTurnRho MInv (-R.pMinus + -L.pSum) (-R.pMinus) (-L.pMinus) ↔
      noUTurnRho MInv (L.pSum + R.pMinus) L.pMinus R.pMinus := by
    have hsum : -R.pMinus + -L.pSum = -(L.pSum + R.pMinus) := by
      rw [neg_add, add_comm]
    rw [hsum]
    exact noUTurnRhoReversalSym MInv hSym (L.pSum + R.pMinus) L.pMinus R.pMinus
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨h1.mp hm, fun hcc => ?_⟩
    obtain ⟨hc1, hc2⟩ := hc hcc
    exact ⟨h3.mp hc2, h2.mp hc1⟩
  · rintro ⟨hm, hc⟩
    refine ⟨h1.mpr hm, fun hcc => ?_⟩
    obtain ⟨hc1, hc2⟩ := hc hcc
    exact ⟨h2.mpr hc2, h3.mpr hc1⟩

/-! ## Target 23: `orbitDiameterReversalSym` -/

theorem orbitDiameterReversalSym : Cascade.orbitDiameterReversalSym := by
  intro n H maxDeltaH
  constructor
  · intro h
    have hrev := orbitEnergyGuard_reverse_mp (fun i : Fin n => H ⟨n - 1 - i.1, by omega⟩) maxDeltaH h
    have heq : (fun i : Fin n => H ⟨n - 1 - (n - 1 - i.1), by omega⟩) = H := by
      funext i
      congr 1
      ext
      dsimp
      omega
    simpa only [heq] using hrev
  · exact orbitEnergyGuard_reverse_mp H maxDeltaH

/-! ## Target 24: `buildTreeMultinomialExact` -/

theorem buildTreeMultinomialExact : Cascade.buildTreeMultinomialExact := by
  intro d
  induction d with
  | zero =>
    intro w hw i
    have hsum : ∑ j : Fin (2 ^ 0), w j = w i :=
      Fintype.sum_eq_single i fun j hj => (hj (Fin.ext (by omega))).elim
    rw [buildTreeProb, hsum, div_self (hw i).ne']
  | succ d ih =>
    intro w hw i
    let wL : Fin (2 ^ d) → ℝ := fun j => w ⟨j.1, by omega⟩
    let wR : Fin (2 ^ d) → ℝ := fun j => w ⟨2 ^ d + j.1, by omega⟩
    let sumL : ℝ := ∑ j : Fin (2 ^ d), wL j
    let sumR : ℝ := ∑ j : Fin (2 ^ d), wR j
    have hwL : ∀ j, 0 < wL j := fun j => hw _
    have hwR : ∀ j, 0 < wR j := fun j => hw _
    have hsumL : 0 < sumL := fin_pow2_sum_pos d wL hwL
    have hsumR : 0 < sumR := fin_pow2_sum_pos d wR hwR
    have hsplit : ∑ j : Fin (2 ^ (d + 1)), w j = sumL + sumR := fin_pow2_sum_split d w
    rw [hsplit]
    rw [buildTreeProb]
    dsimp only
    split_ifs with h
    · rw [ih wL hwL ⟨i.1, h⟩]
      have hne : sumL ≠ 0 := hsumL.ne'
      have hsumNe : sumL + sumR ≠ 0 := (add_pos hsumL hsumR).ne'
      change sumL / (sumL + sumR) * (wL ⟨i.1, h⟩ / sumL) = w i / (sumL + sumR)
      have hwi : wL ⟨i.1, h⟩ = w i := rfl
      rw [hwi]
      field_simp
    · rw [ih wR hwR ⟨i.1 - 2 ^ d, by omega⟩]
      have hne : sumR ≠ 0 := hsumR.ne'
      have hsumNe : sumL + sumR ≠ 0 := (add_pos hsumL hsumR).ne'
      change sumR / (sumL + sumR) * (wR ⟨i.1 - 2 ^ d, by omega⟩ / sumR) = w i / (sumL + sumR)
      have hwi : wR ⟨i.1 - 2 ^ d, by omega⟩ = w i := by
        dsimp only [wR]
        congr 1
        ext
        dsimp
        omega
      rw [hwi]
      field_simp

/-! ## Target 25: `biasedProgressiveBoltzmannInvariant` -/

theorem biasedProgressiveBoltzmannInvariant : Cascade.biasedProgressiveBoltzmannInvariant := by
  intro α valid bridgeOk D
  induction D with
  | zero =>
    intro orb w _hw
    refine ⟨fun _ _ => by simp [nutsDoublingKernel],
      fun _ => by simp [nutsDoublingKernel],
      fun j => ?_⟩
    rw [Fintype.sum_eq_single j fun i hi => (hi (Fin.ext (by omega))).elim]
    simp [nutsDoublingKernel]
  | succ D ih =>
    intro orb w hw
    let orbL : Fin (2 ^ D) → α := fun k => orb ⟨k.1, by omega⟩
    let orbR : Fin (2 ^ D) → α := fun k => orb ⟨2 ^ D + k.1, by omega⟩
    let wL : Fin (2 ^ D) → ℝ := fun k => w ⟨k.1, by omega⟩
    let wR : Fin (2 ^ D) → ℝ := fun k => w ⟨2 ^ D + k.1, by omega⟩
    let sumL : ℝ := ∑ k : Fin (2 ^ D), wL k
    let sumR : ℝ := ∑ k : Fin (2 ^ D), wR k
    let canCross : Prop := valid D orbL ∧ valid D orbR ∧ bridgeOk D orbL orbR
    have hwL : ∀ k, 0 < wL k := fun k => hw _
    have hwR : ∀ k, 0 < wR k := fun k => hw _
    have hsumL : 0 < sumL := fin_pow2_sum_pos D wL hwL
    have hsumR : 0 < sumR := fin_pow2_sum_pos D wR hwR
    obtain ⟨hL_nn, hL_row, hL_inv⟩ := ih orbL wL hwL
    obtain ⟨hR_nn, hR_row, hR_inv⟩ := ih orbR wR hwR
    have hαL_nn : 0 ≤ min 1 (sumR / sumL) := le_min zero_le_one (div_nonneg hsumR.le hsumL.le)
    have hαR_nn : 0 ≤ min 1 (sumL / sumR) := le_min zero_le_one (div_nonneg hsumL.le hsumR.le)
    have h1αL_nn : 0 ≤ 1 - min 1 (sumR / sumL) := sub_nonneg.mpr (min_le_left _ _)
    have h1αR_nn : 0 ≤ 1 - min 1 (sumL / sumR) := sub_nonneg.mpr (min_le_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- 1. Nonnegativity
      intro i j
      rw [nutsDoublingKernel]
      dsimp only
      split_ifs with hi hj hc hc hj hc hc
      · exact mul_nonneg h1αL_nn (hL_nn _ _)
      · exact hL_nn _ _
      · exact mul_nonneg hαL_nn (div_nonneg (hw _).le hsumR.le)
      · exact le_rfl
      · exact mul_nonneg hαR_nn (div_nonneg (hw _).le hsumL.le)
      · exact le_rfl
      · exact mul_nonneg h1αR_nn (hR_nn _ _)
      · exact hR_nn _ _
    · -- 2. Row sums equal 1
      intro i
      rw [fin_pow2_sum_split D]
      by_cases hi : i.1 < 2 ^ D
      · by_cases hc : canCross
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩ =
              (1 - min 1 (sumR / sumL)) * 1 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩
                = ∑ j : Fin (2 ^ D),
                    (1 - min 1 (sumR / sumL)) *
                      nutsDoublingKernel valid bridgeOk D orbL wL ⟨i.1, hi⟩ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [hi, j.2, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  rfl
              _ = (1 - min 1 (sumR / sumL)) *
                    ∑ j : Fin (2 ^ D),
                      nutsDoublingKernel valid bridgeOk D orbL wL ⟨i.1, hi⟩ j := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumR / sumL)) * 1 := by rw [hL_row ⟨i.1, hi⟩]
          have hright : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩ =
              min 1 (sumR / sumL) := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩
                = ∑ j : Fin (2 ^ D), min 1 (sumR / sumL) * (wR j / sumR) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                  simp only [hi, hnot, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  congr 2
                  congr 1
                  ext
                  dsimp
                  omega
              _ = min 1 (sumR / sumL) * ((∑ j : Fin (2 ^ D), wR j) / sumR) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div]
              _ = min 1 (sumR / sumL) := by
                  change min 1 (sumR / sumL) * (sumR / sumR) = min 1 (sumR / sumL)
                  rw [div_self hsumR.ne', mul_one]
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩ = 1 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩
                = ∑ j : Fin (2 ^ D),
                    nutsDoublingKernel valid bridgeOk D orbL wL ⟨i.1, hi⟩ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
                  rfl
              _ = 1 := hL_row ⟨i.1, hi⟩
          have hright : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩ = 0 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩
                = ∑ _j : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                  simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
              _ = 0 := Finset.sum_const_zero
          rw [hleft, hright, add_zero]
      · by_cases hc : canCross
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩ =
              min 1 (sumL / sumR) := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩
                = ∑ j : Fin (2 ^ D), min 1 (sumL / sumR) * (wL j / sumL) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [hi, j.2, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  rfl
              _ = min 1 (sumL / sumR) * ((∑ j : Fin (2 ^ D), wL j) / sumL) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div]
              _ = min 1 (sumL / sumR) := by
                  change min 1 (sumL / sumR) * (sumL / sumL) = min 1 (sumL / sumR)
                  rw [div_self hsumL.ne', mul_one]
          have hright : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩ =
              (1 - min 1 (sumL / sumR)) * 1 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩
                = ∑ j : Fin (2 ^ D),
                    (1 - min 1 (sumL / sumR)) *
                      nutsDoublingKernel valid bridgeOk D orbR wR ⟨i.1 - 2 ^ D, by omega⟩ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                  simp only [hi, hnot, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  congr 2
                  ext
                  dsimp
                  omega
              _ = (1 - min 1 (sumL / sumR)) *
                    ∑ j : Fin (2 ^ D),
                      nutsDoublingKernel valid bridgeOk D orbR wR ⟨i.1 - 2 ^ D, by omega⟩ j := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumL / sumR)) * 1 := by rw [hR_row ⟨i.1 - 2 ^ D, by omega⟩]
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩ = 0 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨j.1, by omega⟩
                = ∑ _j : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
              _ = 0 := Finset.sum_const_zero
          have hright : ∑ j : Fin (2 ^ D),
              nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩ = 1 := by
            calc
              ∑ j : Fin (2 ^ D),
                  nutsDoublingKernel valid bridgeOk (D + 1) orb w i ⟨2 ^ D + j.1, by omega⟩
                = ∑ j : Fin (2 ^ D),
                    nutsDoublingKernel valid bridgeOk D orbR wR ⟨i.1 - 2 ^ D, by omega⟩ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                  simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
                  congr 1
                  ext
                  dsimp
                  omega
              _ = 1 := hR_row ⟨i.1 - 2 ^ D, by omega⟩
          rw [hleft, hright, zero_add]
    · -- 3. Boltzmann invariance
      intro j
      rw [fin_pow2_sum_split D]
      by_cases hj : j.1 < 2 ^ D
      · have hwj : w j = wL ⟨j.1, hj⟩ := rfl
        rw [hwj]
        by_cases hc : canCross
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              w ⟨i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j =
              (1 - min 1 (sumR / sumL)) * wL ⟨j.1, hj⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    (1 - min 1 (sumR / sumL)) *
                      (wL i * nutsDoublingKernel valid bridgeOk D orbL wL i ⟨j.1, hj⟩) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  change wL i * ((1 - min 1 (sumR / sumL)) * _) = _
                  ring
              _ = (1 - min 1 (sumR / sumL)) *
                    ∑ i : Fin (2 ^ D),
                      wL i * nutsDoublingKernel valid bridgeOk D orbL wL i ⟨j.1, hj⟩ := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumR / sumL)) * wL ⟨j.1, hj⟩ := by rw [hL_inv ⟨j.1, hj⟩]
          have hright : ∑ i : Fin (2 ^ D),
              w ⟨2 ^ D + i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j =
              min 1 (sumR / sumL) * wL ⟨j.1, hj⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨2 ^ D + i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wR i * (min 1 (sumL / sumR) * (wL ⟨j.1, hj⟩ / sumL)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  rfl
              _ = (∑ i : Fin (2 ^ D), wR i) * (min 1 (sumL / sumR) * (wL ⟨j.1, hj⟩ / sumL)) := by
                  rw [← Finset.sum_mul]
              _ = (sumR * min 1 (sumL / sumR)) * (wL ⟨j.1, hj⟩ / sumL) := by
                  change sumR * (min 1 (sumL / sumR) * (wL ⟨j.1, hj⟩ / sumL)) = _
                  ring
              _ = (sumL * min 1 (sumR / sumL)) * (wL ⟨j.1, hj⟩ / sumL) := by
                  rw [mul_min_one_div_comm hsumL hsumR]
              _ = min 1 (sumR / sumL) * wL ⟨j.1, hj⟩ := by
                  have hne : sumL ≠ 0 := hsumL.ne'
                  field_simp
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              w ⟨i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j =
              wL ⟨j.1, hj⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wL i * nutsDoublingKernel valid bridgeOk D orbL wL i ⟨j.1, hj⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte]
                  rfl
              _ = wL ⟨j.1, hj⟩ := hL_inv ⟨j.1, hj⟩
          have hright : ∑ i : Fin (2 ^ D),
              w ⟨2 ^ D + i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j = 0 := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨2 ^ D + i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ _i : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte, mul_zero]
              _ = 0 := Finset.sum_const_zero
          rw [hleft, hright, add_zero]
      · have hwj : w j = wR ⟨j.1 - 2 ^ D, by omega⟩ := by
          dsimp only [wR]
          congr 1
          ext
          dsimp
          omega
        rw [hwj]
        by_cases hc : canCross
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              w ⟨i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j =
              min 1 (sumL / sumR) * wR ⟨j.1 - 2 ^ D, by omega⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wL i * (min 1 (sumR / sumL) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  rfl
              _ = (∑ i : Fin (2 ^ D), wL i) *
                    (min 1 (sumR / sumL) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR)) := by
                  rw [← Finset.sum_mul]
              _ = (sumL * min 1 (sumR / sumL)) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR) := by
                  change sumL * (min 1 (sumR / sumL) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR)) = _
                  ring
              _ = (sumR * min 1 (sumL / sumR)) * (wR ⟨j.1 - 2 ^ D, by omega⟩ / sumR) := by
                  rw [← mul_min_one_div_comm hsumL hsumR]
              _ = min 1 (sumL / sumR) * wR ⟨j.1 - 2 ^ D, by omega⟩ := by
                  have hne : sumR ≠ 0 := hsumR.ne'
                  field_simp
          have hright : ∑ i : Fin (2 ^ D),
              w ⟨2 ^ D + i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j =
              (1 - min 1 (sumL / sumR)) * wR ⟨j.1 - 2 ^ D, by omega⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨2 ^ D + i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    (1 - min 1 (sumL / sumR)) *
                      (wR i * nutsDoublingKernel valid bridgeOk D orbR wR i
                        ⟨j.1 - 2 ^ D, by omega⟩) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, and_self, ↓reduceIte]
                  have hi' : (⟨2 ^ D + i.1 - 2 ^ D, by omega⟩ : Fin (2 ^ D)) = i := by
                    ext
                    dsimp
                    omega
                  rw [hi']
                  change wR i * ((1 - min 1 (sumL / sumR)) * _) = _
                  ring
              _ = (1 - min 1 (sumL / sumR)) *
                    ∑ i : Fin (2 ^ D),
                      wR i * nutsDoublingKernel valid bridgeOk D orbR wR i
                        ⟨j.1 - 2 ^ D, by omega⟩ := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumL / sumR)) * wR ⟨j.1 - 2 ^ D, by omega⟩ := by
                  rw [hR_inv ⟨j.1 - 2 ^ D, by omega⟩]
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              w ⟨i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j = 0 := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨i.1, by omega⟩ j
                = ∑ _i : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte, mul_zero]
              _ = 0 := Finset.sum_const_zero
          have hright : ∑ i : Fin (2 ^ D),
              w ⟨2 ^ D + i.1, by omega⟩ *
                nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j =
              wR ⟨j.1 - 2 ^ D, by omega⟩ := by
            calc
              ∑ i : Fin (2 ^ D),
                  w ⟨2 ^ D + i.1, by omega⟩ *
                    nutsDoublingKernel valid bridgeOk (D + 1) orb w ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wR i * nutsDoublingKernel valid bridgeOk D orbR wR i
                      ⟨j.1 - 2 ^ D, by omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [nutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte]
                  have hi' : (⟨2 ^ D + i.1 - 2 ^ D, by omega⟩ : Fin (2 ^ D)) = i := by
                    ext
                    dsimp
                    omega
                  rw [hi']
              _ = wR ⟨j.1 - 2 ^ D, by omega⟩ := hR_inv ⟨j.1 - 2 ^ D, by omega⟩
          rw [hleft, hright, zero_add]

/-! ## Target 26: `nutsOrbitKernelInvariant` -/

theorem nutsOrbitKernelInvariant : Cascade.nutsOrbitKernelInvariant := by
  intro α _ μ₀ Φ ΦInv hΦMeas hInvMeas hLeft hRight hMP H hHMeas valid bridgeOk hKernMeas D f hf
  let ρ : α → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-H z))
  have hρMeas : Measurable ρ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hHMeas.neg)
  have hzMP : ∀ k : ℤ, MeasurePreserving (zIter Φ ΦInv k) μ₀ μ₀ :=
    fun k => measurePreserving_zIter μ₀ Φ ΦInv hΦMeas hInvMeas hLeft hMP k
  have hzMeas : ∀ k : ℤ, Measurable (zIter Φ ΦInv k) := fun k => (hzMP k).measurable
  let gTerm : Fin (2 ^ D) → α → ℝ≥0∞ := fun i z =>
    let orb : Fin (2 ^ D) → α := fun k => zIter Φ ΦInv ((k.1 : ℤ) - (i.1 : ℤ)) z
    let w : Fin (2 ^ D) → ℝ := fun k => Real.exp (-H (orb k))
    ∑ j : Fin (2 ^ D),
      ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D orb w i j) * f (orb j)
  have hgTermMeas : ∀ i : Fin (2 ^ D), Measurable (gTerm i) := fun i =>
    Finset.measurable_sum Finset.univ fun j _ =>
      (ENNReal.measurable_ofReal.comp (hKernMeas D i j)).mul
        (hf.comp (hzMeas ((j.1 : ℤ) - (i.1 : ℤ))))
  have hExpectMeas : Measurable (nutsOrbitExpect Φ ΦInv H valid bridgeOk D f) :=
    (Finset.measurable_sum Finset.univ fun i _ => hgTermMeas i).const_mul _
  let orb0 : α → Fin (2 ^ D) → α := fun w k => zIter Φ ΦInv (k.1 : ℤ) w
  let w0 : α → Fin (2 ^ D) → ℝ := fun w k => Real.exp (-H (orb0 w k))
  have horbPt : ∀ (i : Fin (2 ^ D)) (w : α) (k : Fin (2 ^ D)),
      zIter Φ ΦInv ((k.1 : ℤ) - (i.1 : ℤ)) (zIter Φ ΦInv (i.1 : ℤ) w) = orb0 w k := by
    intro i w k
    rw [zIter_add Φ ΦInv hLeft hRight]
    simp only [sub_add_cancel, orb0]
  have htermShift : ∀ (i : Fin (2 ^ D)) (w : α),
      ρ (zIter Φ ΦInv (i.1 : ℤ) w) * gTerm i (zIter Φ ΦInv (i.1 : ℤ) w) =
        ENNReal.ofReal (w0 w i) *
          ∑ j : Fin (2 ^ D),
            ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
              f (orb0 w j) := by
    intro i w
    dsimp only [gTerm, ρ, w0]
    congr 1
    simp_rw [horbPt i w]
  have hShiftMeas : ∀ i : Fin (2 ^ D),
      Measurable (fun w : α =>
        ENNReal.ofReal (w0 w i) *
          ∑ j : Fin (2 ^ D),
            ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
              f (orb0 w j)) := by
    intro i
    have heq : (fun w : α =>
        ENNReal.ofReal (w0 w i) *
          ∑ j : Fin (2 ^ D),
            ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
              f (orb0 w j)) =
        fun w => ρ (zIter Φ ΦInv (i.1 : ℤ) w) * gTerm i (zIter Φ ΦInv (i.1 : ℤ) w) := by
      funext w
      exact (htermShift i w).symm
    rw [heq]
    exact (hρMeas.mul (hgTermMeas i)).comp (hzMeas (i.1 : ℤ))
  have hBoltz : ∀ w : α,
      (∑ i : Fin (2 ^ D),
        ENNReal.ofReal (w0 w i) *
          ∑ j : Fin (2 ^ D),
            ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
              f (orb0 w j)) =
      ∑ j : Fin (2 ^ D), ENNReal.ofReal (w0 w j) * f (orb0 w j) := by
    intro w
    have hwPos : ∀ k : Fin (2 ^ D), 0 < w0 w k := fun k => Real.exp_pos _
    obtain ⟨hK_nn, _, hK_inv⟩ :=
      biasedProgressiveBoltzmannInvariant valid bridgeOk D (orb0 w) (w0 w) hwPos
    calc
      ∑ i : Fin (2 ^ D),
          ENNReal.ofReal (w0 w i) *
            ∑ j : Fin (2 ^ D),
              ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
                f (orb0 w j)
        = ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D),
            (ENNReal.ofReal (w0 w i) *
              ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j)) *
              f (orb0 w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc]
      _ = ∑ j : Fin (2 ^ D), ∑ i : Fin (2 ^ D),
            (ENNReal.ofReal (w0 w i) *
              ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j)) *
              f (orb0 w j) := Finset.sum_comm
      _ = ∑ j : Fin (2 ^ D),
            (∑ i : Fin (2 ^ D),
              ENNReal.ofReal (w0 w i) *
                ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j)) *
              f (orb0 w j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
      _ = ∑ j : Fin (2 ^ D), ENNReal.ofReal (w0 w j) * f (orb0 w j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hmul : ∀ i : Fin (2 ^ D),
              ENNReal.ofReal (w0 w i) *
                ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) =
              ENNReal.ofReal (w0 w i * nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) :=
            fun i => (ENNReal.ofReal_mul (hwPos i).le).symm
          simp_rw [hmul]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hwPos i).le (hK_nn i j)),
            hK_inv j]
  have hTermMeas : ∀ i : Fin (2 ^ D), Measurable fun z => ρ z * gTerm i z :=
    fun i => hρMeas.mul (hgTermMeas i)
  have hρfMeas : Measurable fun z => ρ z * f z := hρMeas.mul hf
  have hInner :
      ∫⁻ z, ∑ i : Fin (2 ^ D), ρ z * gTerm i z ∂μ₀ =
        ∑ _j : Fin (2 ^ D), ∫⁻ z, ρ z * f z ∂μ₀ := by
    calc
      ∫⁻ z, ∑ i : Fin (2 ^ D), ρ z * gTerm i z ∂μ₀
        = ∑ i : Fin (2 ^ D), ∫⁻ z, ρ z * gTerm i z ∂μ₀ :=
          lintegral_finsetSum Finset.univ (fun i _ => hTermMeas i)
      _ = ∑ i : Fin (2 ^ D),
            ∫⁻ w, ENNReal.ofReal (w0 w i) *
              ∑ j : Fin (2 ^ D),
                ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
                  f (orb0 w j) ∂μ₀ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcomp := (hzMP (i.1 : ℤ)).lintegral_comp (hTermMeas i)
          rw [← hcomp]
          exact lintegral_congr (htermShift i)
      _ = ∫⁻ w, ∑ i : Fin (2 ^ D),
            ENNReal.ofReal (w0 w i) *
              ∑ j : Fin (2 ^ D),
                ENNReal.ofReal (nutsDoublingKernel valid bridgeOk D (orb0 w) (w0 w) i j) *
                  f (orb0 w j) ∂μ₀ :=
          (lintegral_finsetSum Finset.univ (fun i _ => hShiftMeas i)).symm
      _ = ∫⁻ w, ∑ j : Fin (2 ^ D), ENNReal.ofReal (w0 w j) * f (orb0 w j) ∂μ₀ :=
          lintegral_congr hBoltz
      _ = ∑ j : Fin (2 ^ D), ∫⁻ w, ENNReal.ofReal (w0 w j) * f (orb0 w j) ∂μ₀ :=
          lintegral_finsetSum Finset.univ fun j _ =>
            hρfMeas.comp (hzMeas (j.1 : ℤ))
      _ = ∑ _j : Fin (2 ^ D), ∫⁻ z, ρ z * f z ∂μ₀ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (hzMP (j.1 : ℤ)).lintegral_comp hρfMeas
  rw [lintegral_withDensity_eq_lintegral_mul μ₀ hρMeas hExpectMeas,
    lintegral_withDensity_eq_lintegral_mul μ₀ hρMeas hf]
  calc
    ∫⁻ z, ρ z * nutsOrbitExpect Φ ΦInv H valid bridgeOk D f z ∂μ₀
      = ∫⁻ z, ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (2 ^ D), ρ z * gTerm i z ∂μ₀ := by
        refine lintegral_congr fun z => ?_
        dsimp only [nutsOrbitExpect, gTerm]
        rw [mul_left_comm, Finset.mul_sum]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ z, ∑ i : Fin (2 ^ D), ρ z * gTerm i z ∂μ₀ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ => hTermMeas i)]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ _j : Fin (2 ^ D), ∫⁻ z, ρ z * f z ∂μ₀ := by
        rw [hInner]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * (((2 ^ D : ℕ) : ℝ≥0∞) * ∫⁻ z, ρ z * f z ∂μ₀) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = ∫⁻ z, ρ z * f z ∂μ₀ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
        · exact Nat.cast_ne_zero.mpr (by positivity)
        · exact ENNReal.natCast_ne_top _

/-! ## Target 27: `nutsTransitionMarginalInvariant` -/

theorem nutsTransitionMarginalInvariant : Cascade.nutsTransitionMarginalInvariant := by
  intro α β _ _ μθ μp _ _ Torb hTorbMeas hInv f hf
  let g : α × β → ℝ≥0∞ := fun qp => f qp.1
  have hg : Measurable g := hf.comp measurable_fst
  have hTg : Measurable (Torb g) := hTorbMeas g hg
  calc
    ∫⁻ θ, nutsMarginalExpect μp Torb f θ ∂μθ
      = ∫⁻ θ, ∫⁻ p, Torb g (θ, p) ∂μp ∂μθ := rfl
    _ = ∫⁻ qp, Torb g qp ∂(μθ.prod μp) := (lintegral_prod (Torb g) hTg.aemeasurable).symm
    _ = ∫⁻ qp, g qp ∂(μθ.prod μp) := hInv g hg
    _ = ∫⁻ θ, ∫⁻ p, f θ ∂μp ∂μθ := lintegral_prod g hg.aemeasurable
    _ = ∫⁻ θ, f θ * μp Set.univ ∂μθ := by simp [lintegral_const]
    _ = ∫⁻ θ, f θ ∂μθ := by simp [measure_univ]

end Cascade.NutsOrbit
