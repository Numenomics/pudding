import Cascade.Specs.Milestone4Spec

/-!
# Milestone 4, Slice 1: Preconditioned Fully-Local Sticky Zig-Zag PDMP

Proves Targets 1–8 from `Cascade.Milestone4Spec`:
1. `linearRateBoundIntegral` — exact 5-branch closed-form Poisson event-time inversion.
2. `poissonThinningSound` — Poisson thinning rate identity and unbiased subsampling cancellation.
3. `stickyZigZag1DGeneratorInvariant` — 1D Preconditioned Sticky Zig-Zag generator invariance.
4. `stickyFluxBalanceUnique` — uniqueness of the preconditioned unsticking rate `r = s * κ`.
5. `stickyZigZagMultiDimGenerator` — `d`-dimensional Sticky Zig-Zag generator invariance.
6. `piecewiseLinearMomentIntegrals` — exact piecewise-linear first and second moment integrals.
7. `lazyEagerBisimulation` — lazy vs. eager trajectory bisimulation over non-decreasing timestamps.
8. `refDistTrackerExact` — exact quadratic distance tracker identity and coordinate update.
-/

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators

namespace Cascade.StickyZigZag

/-! ### Shared elementary helpers -/

private lemma max_zero_sub_max_zero_neg (x : ℝ) : max 0 x - max 0 (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
    ring
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
    ring

private lemma intervalIntegrable_max_linear (a b u v : ℝ) :
    IntervalIntegrable (fun s : ℝ => max 0 (a + b * s)) volume u v := by
  have hc : Continuous (fun s : ℝ => max 0 (a + b * s)) :=
    continuous_const.max (continuous_const.add (continuous_const.mul continuous_id))
  exact hc.intervalIntegrable u v

private lemma integral_linear_eq (a b u v : ℝ) :
    (∫ s in u..v, (a + b * s)) = a * (v - u) + (1 / 2 : ℝ) * b * (v ^ 2 - u ^ 2) := by
  let F : ℝ → ℝ := fun s => a * s + (1 / 2 : ℝ) * b * s ^ 2
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F (a + b * x) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => a * s) (a * 1) x := (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * b * s ^ 2)
        ((1 / 2 : ℝ) * b * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * b)
    have h3 := h1.add h2
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => a + b * s) volume u v :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma integral_max_linear_nonneg (a b u v : ℝ) (huv : u ≤ v)
    (h0 : ∀ s ∈ Set.Icc u v, 0 ≤ a + b * s) :
    (∫ s in u..v, max 0 (a + b * s)) = a * (v - u) + (1 / 2 : ℝ) * b * (v ^ 2 - u ^ 2) := by
  have hcongr : (∫ s in u..v, max 0 (a + b * s)) = ∫ s in u..v, (a + b * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le huv] at hs
    exact max_eq_right (h0 s hs)
  rw [hcongr, integral_linear_eq]

private lemma integral_max_linear_nonpos (a b u v : ℝ) (huv : u ≤ v)
    (h0 : ∀ s ∈ Set.Icc u v, a + b * s ≤ 0) :
    (∫ s in u..v, max 0 (a + b * s)) = 0 := by
  have hcongr : (∫ s in u..v, max 0 (a + b * s)) = ∫ _ in u..v, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le huv] at hs
    exact max_eq_left (h0 s hs)
  rw [hcongr, intervalIntegral.integral_zero]

/-! ### Target 1: `linearRateBoundIntegral` -/

/-- Helper: when `b ≥ 0`, `0 < τ`, `∫_0^τ max 0 (a + b*s) = E`, and `0 < a + b*τ`,
there exists `τ' ≥ 0` whose integrated rate strictly exceeds `E`. -/
private lemma exists_gt_of_pos_end {a b E τ : ℝ} (hb : 0 ≤ b) (hτ : 0 < τ)
    (hint : (∫ s in (0 : ℝ)..τ, max 0 (a + b * s)) = E) (hend : 0 < a + b * τ) :
    ∃ τ' : ℝ, 0 ≤ τ' ∧ E < ∫ s in (0 : ℝ)..τ', max 0 (a + b * s) := by
  refine ⟨τ + 1, by linarith, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_max_linear a b 0 τ)
    (intervalIntegrable_max_linear a b τ (τ + 1))
  rw [← hsplit, hint]
  have htail : (∫ s in τ..(τ + 1), max 0 (a + b * s)) =
      a * ((τ + 1) - τ) + (1 / 2 : ℝ) * b * ((τ + 1) ^ 2 - τ ^ 2) := by
    apply integral_max_linear_nonneg a b τ (τ + 1) (by linarith)
    intro s hs
    have : b * τ ≤ b * s := mul_le_mul_of_nonneg_left hs.1 hb
    linarith
  rw [htail]
  have hpos : 0 < a * ((τ + 1) - τ) + (1 / 2 : ℝ) * b * ((τ + 1) ^ 2 - τ ^ 2) := by
    have : a * ((τ + 1) - τ) + (1 / 2 : ℝ) * b * ((τ + 1) ^ 2 - τ ^ 2) =
        (a + b * τ) + (1 / 2 : ℝ) * b := by ring
    linarith
  linarith

theorem linearRateBoundIntegral : Cascade.linearRateBoundIntegral := by
  intro a b E hE
  -- Case split matching the 5 branches of `linearRateSampleTime`
  by_cases hb0 : b = 0
  · subst hb0
    by_cases ha : 0 < a
    · -- Branch 1a: b = 0, a > 0 → some (E / a)
      have hsample : linearRateSampleTime a 0 E = some (E / a) := by
        simp [linearRateSampleTime, ha]
      have hτpos : 0 < E / a := div_pos hE ha
      have hint : (∫ s in (0 : ℝ)..(E / a), max 0 (a + 0 * s)) = E := by
        rw [integral_max_linear_nonneg a 0 0 (E / a) (le_of_lt hτpos)]
        · field_simp [ne_of_gt ha]
          ring
        · intro s _; linarith
      refine ⟨?_, ?_⟩
      · intro τ hτ
        rw [hsample, Option.some.injEq] at hτ
        subst hτ
        exact ⟨hτpos, hint⟩
      · constructor
        · intro hnone; rw [hsample] at hnone; cases hnone
        · intro hbound
          obtain ⟨τ', hτ'0, hgt⟩ := exists_gt_of_pos_end (le_refl 0) hτpos hint (by linarith)
          exact absurd (hbound τ' hτ'0) (not_le_of_gt hgt)
    · -- Branch 1b: b = 0, a ≤ 0 → none
      have hsample : linearRateSampleTime a 0 E = none := by
        simp [linearRateSampleTime, ha]
      have ha_le : a ≤ 0 := not_lt.mp ha
      refine ⟨?_, ?_⟩
      · intro τ hτ; rw [hsample] at hτ; cases hτ
      · constructor
        · intro _ τ hτ
          rw [integral_max_linear_nonpos a 0 0 τ hτ]
          · exact le_of_lt hE
          · intro s _; linarith
        · intro _; exact hsample
  · by_cases hbpos : 0 < b
    · by_cases ha : 0 ≤ a
      · -- Branch 2a: b > 0, a ≥ 0 → some (2*E / (a + √(a² + 2*b*E)))
        set D := a ^ 2 + 2 * b * E
        set r := Real.sqrt D
        set τ0 := (2 * E) / (a + r)
        have hsample : linearRateSampleTime a b E = some τ0 := by
          simp [linearRateSampleTime, hb0, hbpos, ha, τ0, r, D]
        have hD_pos : 0 < D := by nlinarith
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
        have hr_sq : r ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
        have hden_pos : 0 < a + r := by linarith
        have hτpos : 0 < τ0 := div_pos (by linarith) hden_pos
        have hbtau : b * τ0 = r - a := by
          have hmul : (a + r) * (r - a) = 2 * b * E := by
            calc (a + r) * (r - a) = r ^ 2 - a ^ 2 := by ring
              _ = D - a ^ 2 := by rw [hr_sq]
              _ = 2 * b * E := by dsimp only [D]; ring
          have hden_ne : a + r ≠ 0 := ne_of_gt hden_pos
          dsimp only [τ0]
          rw [mul_div_assoc', eq_comm, eq_div_iff hden_ne]
          linarith
        have hint : (∫ s in (0 : ℝ)..τ0, max 0 (a + b * s)) = E := by
          rw [integral_max_linear_nonneg a b 0 τ0 (le_of_lt hτpos)]
          · have hden_ne : a + r ≠ 0 := ne_of_gt hden_pos
            calc a * (τ0 - 0) + (1 / 2 : ℝ) * b * (τ0 ^ 2 - 0 ^ 2)
                = τ0 * (a + (1 / 2 : ℝ) * (b * τ0)) := by ring
              _ = τ0 * (a + (1 / 2 : ℝ) * (r - a)) := by rw [hbtau]
              _ = ((2 * E) / (a + r)) * ((a + r) / 2) := by dsimp only [τ0]; ring
              _ = E := by field_simp [hden_ne]
          · intro s hs
            have : 0 ≤ b * s := mul_nonneg (le_of_lt hbpos) hs.1
            linarith
        have hend : 0 < a + b * τ0 := by rw [hbtau]; linarith
        refine ⟨?_, ?_⟩
        · intro τ hτ
          rw [hsample, Option.some.injEq] at hτ
          subst hτ
          exact ⟨hτpos, hint⟩
        · constructor
          · intro hnone; rw [hsample] at hnone; cases hnone
          · intro hbound
            obtain ⟨τ', hτ'0, hgt⟩ := exists_gt_of_pos_end (le_of_lt hbpos) hτpos hint hend
            exact absurd (hbound τ' hτ'0) (not_le_of_gt hgt)
      · -- Branch 2b: b > 0, a < 0 → some (-a/b + √(2*E/b))
        have ha_neg : a < 0 := not_le.mp ha
        set t0 := -a / b
        set δ := Real.sqrt (2 * E / b)
        set τ0 := t0 + δ
        have hsample : linearRateSampleTime a b E = some τ0 := by
          simp [linearRateSampleTime, hb0, hbpos, ha, τ0, t0, δ]
        have ht0_pos : 0 < t0 := div_pos (by linarith) hbpos
        have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (by linarith) hbpos)
        have hδ_sq : δ ^ 2 = 2 * E / b := Real.sq_sqrt (le_of_lt (div_pos (by linarith) hbpos))
        have hτpos : 0 < τ0 := by linarith
        have hbt0 : b * t0 = -a := by
          dsimp only [t0]
          exact mul_div_cancel₀ (-a) (ne_of_gt hbpos)
        have hint : (∫ s in (0 : ℝ)..τ0, max 0 (a + b * s)) = E := by
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_max_linear a b 0 t0)
            (intervalIntegrable_max_linear a b t0 τ0)
          rw [← hsplit]
          have h1 : (∫ s in (0 : ℝ)..t0, max 0 (a + b * s)) = 0 := by
            apply integral_max_linear_nonpos a b 0 t0 (le_of_lt ht0_pos)
            intro s hs
            have : b * s ≤ b * t0 := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hbpos)
            linarith
          have h2 : (∫ s in t0..τ0, max 0 (a + b * s)) = E := by
            rw [integral_max_linear_nonneg a b t0 τ0 (by linarith)]
            · have hb_ne : b ≠ 0 := ne_of_gt hbpos
              calc a * (τ0 - t0) + (1 / 2 : ℝ) * b * (τ0 ^ 2 - t0 ^ 2)
                  = (a + b * t0) * δ + (1 / 2 : ℝ) * b * δ ^ 2 := by dsimp only [τ0]; ring
                _ = (a + (-a)) * δ + (1 / 2 : ℝ) * b * (2 * E / b) := by rw [hbt0, hδ_sq]
                _ = E := by field_simp [hb_ne]; ring
            · intro s hs
              have : b * t0 ≤ b * s := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hbpos)
              linarith
          rw [h1, h2, zero_add]
        have hend : 0 < a + b * τ0 := by
          have : a + b * τ0 = b * δ := by
            calc a + b * τ0 = a + b * t0 + b * δ := by dsimp only [τ0]; ring
              _ = a + (-a) + b * δ := by rw [hbt0]
              _ = b * δ := by ring
          rw [this]
          exact mul_pos hbpos hδ_pos
        refine ⟨?_, ?_⟩
        · intro τ hτ
          rw [hsample, Option.some.injEq] at hτ
          subst hτ
          exact ⟨hτpos, hint⟩
        · constructor
          · intro hnone; rw [hsample] at hnone; cases hnone
          · intro hbound
            obtain ⟨τ', hτ'0, hgt⟩ := exists_gt_of_pos_end (le_of_lt hbpos) hτpos hint hend
            exact absurd (hbound τ' hτ'0) (not_le_of_gt hgt)
    · -- b < 0
      have hbneg : b < 0 := lt_of_le_of_ne (not_lt.mp hbpos) hb0
      by_cases ha : a ≤ 0
      · -- Branch 3a: b < 0, a ≤ 0 → none
        have hsample : linearRateSampleTime a b E = none := by
          simp [linearRateSampleTime, hb0, hbpos, ha]
        refine ⟨?_, ?_⟩
        · intro τ hτ; rw [hsample] at hτ; cases hτ
        · constructor
          · intro _ τ hτ
            rw [integral_max_linear_nonpos a b 0 τ hτ]
            · exact le_of_lt hE
            · intro s hs
              have : b * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hbneg) hs.1
              linarith
          · intro _; exact hsample
      · -- b < 0, a > 0
        have hapos : 0 < a := not_le.mp ha
        set t0 := -a / b
        have ht0_pos : 0 < t0 := div_pos_of_neg_of_neg (by linarith) hbneg
        have hbt0 : b * t0 = -a := by
          dsimp only [t0]
          exact mul_div_cancel₀ (-a) (ne_of_lt hbneg)
        have hint_t0 : (∫ s in (0 : ℝ)..t0, max 0 (a + b * s)) = a ^ 2 / (2 * (-b)) := by
          rw [integral_max_linear_nonneg a b 0 t0 (le_of_lt ht0_pos)]
          · have hb_ne : b ≠ 0 := ne_of_lt hbneg
            dsimp only [t0]
            field_simp [hb_ne]
            ring
          · intro s hs
            have : b * t0 ≤ b * s := mul_le_mul_of_nonpos_left hs.2 (le_of_lt hbneg)
            linarith
        by_cases hdisc : 2 * (-b) * E < a ^ 2
        · -- Branch 3b: b < 0, a > 0, 2*(-b)*E < a² → some (2*E / (a + a * √(1 - 2*(-b)*E / a²)))
          set disc := 1 - (2 * (-b) * E) / a ^ 2
          set r := Real.sqrt disc
          set τ0 := (2 * E) / (a + a * r)
          have hsample : linearRateSampleTime a b E = some τ0 := by
            simp only [linearRateSampleTime, hb0, hbpos, ha, hdisc, ite_false, ite_true, τ0, r, disc]
          have ha2_pos : 0 < a ^ 2 := pow_pos hapos 2
          have hdisc_pos : 0 < disc := by
            dsimp only [disc]
            rw [sub_pos, div_lt_one ha2_pos]
            exact hdisc
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc_pos
          have hr_sq : r ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
          have hden_pos : 0 < a + a * r := by nlinarith
          have hτpos : 0 < τ0 := div_pos (by linarith) hden_pos
          have hbtau : b * τ0 = a * r - a := by
            have hden_ne : a + a * r ≠ 0 := ne_of_gt hden_pos
            have ha_ne : a ≠ 0 := ne_of_gt hapos
            have hmul : (a + a * r) * (a * r - a) = 2 * b * E := by
              calc (a + a * r) * (a * r - a)
                  = a ^ 2 * (r ^ 2 - 1) := by ring
                _ = a ^ 2 * (disc - 1) := by rw [hr_sq]
                _ = a ^ 2 * (-(2 * (-b) * E) / a ^ 2) := by dsimp only [disc]; ring
                _ = 2 * b * E := by field_simp [ha_ne]
            dsimp only [τ0]
            rw [mul_div_assoc', eq_comm, eq_div_iff hden_ne]
            linarith
          have hint : (∫ s in (0 : ℝ)..τ0, max 0 (a + b * s)) = E := by
            rw [integral_max_linear_nonneg a b 0 τ0 (le_of_lt hτpos)]
            · have hden_ne : a + a * r ≠ 0 := ne_of_gt hden_pos
              calc a * (τ0 - 0) + (1 / 2 : ℝ) * b * (τ0 ^ 2 - 0 ^ 2)
                  = τ0 * (a + (1 / 2 : ℝ) * (b * τ0)) := by ring
                _ = τ0 * (a + (1 / 2 : ℝ) * (a * r - a)) := by rw [hbtau]
                _ = ((2 * E) / (a + a * r)) * ((a + a * r) / 2) := by dsimp only [τ0]; ring
                _ = E := by field_simp [hden_ne]
            · intro s hs
              have h1 : b * τ0 ≤ b * s := mul_le_mul_of_nonpos_left hs.2 (le_of_lt hbneg)
              have h2 : 0 < a + b * τ0 := by rw [hbtau]; nlinarith
              linarith
          refine ⟨?_, ?_⟩
          · intro τ hτ
            rw [hsample, Option.some.injEq] at hτ
            subst hτ
            exact ⟨hτpos, hint⟩
          · constructor
            · intro hnone; rw [hsample] at hnone; cases hnone
            · intro hbound
              have hle := hbound t0 (le_of_lt ht0_pos)
              rw [hint_t0] at hle
              have hgt : E < a ^ 2 / (2 * (-b)) := by
                rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (-b))]
                linarith
              exact absurd hle (not_le_of_gt hgt)
        · -- Branch 3c: b < 0, a > 0, a² ≤ 2*(-b)*E → none
          have hsample : linearRateSampleTime a b E = none := by
            simp only [linearRateSampleTime, hb0, hbpos, ha, hdisc, ite_false]
          have hpeak_le : a ^ 2 / (2 * (-b)) ≤ E := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (-b))]
            linarith [not_lt.mp hdisc]
          refine ⟨?_, ?_⟩
          · intro τ hτ; rw [hsample] at hτ; cases hτ
          · constructor
            · intro _ τ hτ
              by_cases hτt0 : τ ≤ t0
              · rw [integral_max_linear_nonneg a b 0 τ hτ]
                · have hquad : a * (τ - 0) + (1 / 2 : ℝ) * b * (τ ^ 2 - 0 ^ 2) =
                      a ^ 2 / (2 * (-b)) - (1 / 2 : ℝ) * (-b) * (τ - t0) ^ 2 := by
                    have hb_ne : b ≠ 0 := ne_of_lt hbneg
                    dsimp only [t0]
                    field_simp [hb_ne]
                    ring
                  rw [hquad]
                  have hsq : 0 ≤ (1 / 2 : ℝ) * (-b) * (τ - t0) ^ 2 := by
                    nlinarith [sq_nonneg (τ - t0)]
                  linarith
                · intro s hs
                  have : b * t0 ≤ b * s :=
                    mul_le_mul_of_nonpos_left (le_trans hs.2 hτt0) (le_of_lt hbneg)
                  linarith
              · have ht0_le : t0 ≤ τ := le_of_not_ge hτt0
                have hsplit := intervalIntegral.integral_add_adjacent_intervals
                  (intervalIntegrable_max_linear a b 0 t0)
                  (intervalIntegrable_max_linear a b t0 τ)
                rw [← hsplit, hint_t0]
                have htail : (∫ s in t0..τ, max 0 (a + b * s)) = 0 := by
                  apply integral_max_linear_nonpos a b t0 τ ht0_le
                  intro s hs
                  have : b * s ≤ b * t0 := mul_le_mul_of_nonpos_left hs.1 (le_of_lt hbneg)
                  linarith
                rw [htail, add_zero]
                exact hpeak_le
            · intro _; exact hsample

/-! ### Target 2: `poissonThinningSound` -/

theorem poissonThinningSound : Cascade.poissonThinningSound := by
  refine ⟨?_, ?_⟩
  · intro lam lamBar h0 hle
    split_ifs with hpos
    · exact mul_div_cancel₀ lam (ne_of_gt hpos)
    · linarith
  · intro Ω _ P gHat s _hInt
    have hfun : (fun ω => max 0 (s * gHat ω) - max 0 (-s * gHat ω)) = fun ω => s * gHat ω := by
      funext ω
      have hneg : -s * gHat ω = -(s * gHat ω) := by ring
      rw [hneg]
      exact max_zero_sub_max_zero_neg (s * gHat ω)
    rw [hfun, MeasureTheory.integral_const_mul]

/-! ### Target 3: `stickyZigZag1DGeneratorInvariant` -/

/-- Exact fundamental-theorem evaluation of each slab integral in `stickyZigZag1DGenIntegral`. -/
private lemma stickySlab_integral_eq
    (s a b : ℝ) (U U' fP fP' fM fM' : ℝ → ℝ)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : Continuous U')
    (hfP : ∀ x, HasDerivAt fP (fP' x) x) (hfP' : Continuous fP')
    (hfM : ∀ x, HasDerivAt fM (fM' x) x) (hfM' : Continuous fM') :
    (∫ x in a..b,
      ((s * fP' x + max 0 (s * U' x) * (fM x - fP x)) +
       ((-s) * fM' x + max 0 (-s * U' x) * (fP x - fM x))) * Real.exp (-U x)) =
    s * (fP b - fM b) * Real.exp (-U b) - s * (fP a - fM a) * Real.exp (-U a) := by
  let F : ℝ → ℝ := fun x => s * (fP x - fM x) * Real.exp (-U x)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F
        (((s * fP' x + max 0 (s * U' x) * (fM x - fP x)) +
          ((-s) * fM' x + max 0 (-s * U' x) * (fP x - fM x))) * Real.exp (-U x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => s * (fP t - fM t)) (s * (fP' x - fM' x)) x :=
      ((hfP x).sub (hfM x)).const_mul s
    have h2 : HasDerivAt (fun t => Real.exp (-U t)) (Real.exp (-U x) * (-U' x)) x :=
      ((hU x).neg).exp
    have hprod : HasDerivAt F
        (s * (fP' x - fM' x) * Real.exp (-U x) +
         s * (fP x - fM x) * (Real.exp (-U x) * (-U' x))) x :=
      h1.mul h2
    convert hprod using 1
    have hmax : max 0 (s * U' x) - max 0 (-s * U' x) = s * U' x := by
      have hneg : -s * U' x = -(s * U' x) := by ring
      rw [hneg]
      exact max_zero_sub_max_zero_neg (s * U' x)
    calc ((s * fP' x + max 0 (s * U' x) * (fM x - fP x)) +
            ((-s) * fM' x + max 0 (-s * U' x) * (fP x - fM x))) * Real.exp (-U x)
        = (s * (fP' x - fM' x) - (max 0 (s * U' x) - max 0 (-s * U' x)) * (fP x - fM x)) *
            Real.exp (-U x) := by ring
      _ = (s * (fP' x - fM' x) - (s * U' x) * (fP x - fM x)) * Real.exp (-U x) := by rw [hmax]
      _ = s * (fP' x - fM' x) * Real.exp (-U x) +
          s * (fP x - fM x) * (Real.exp (-U x) * (-U' x)) := by ring
  have hUc : Continuous U := Differentiable.continuous (fun x => (hU x).differentiableAt)
  have hfPc : Continuous fP := Differentiable.continuous (fun x => (hfP x).differentiableAt)
  have hfMc : Continuous fM := Differentiable.continuous (fun x => (hfM x).differentiableAt)
  have hcont : Continuous (fun x =>
      ((s * fP' x + max 0 (s * U' x) * (fM x - fP x)) +
       ((-s) * fM' x + max 0 (-s * U' x) * (fP x - fM x))) * Real.exp (-U x)) := by
    have h1 : Continuous (fun x => s * fP' x + max 0 (s * U' x) * (fM x - fP x)) :=
      (continuous_const.mul hfP').add
        ((continuous_const.max (continuous_const.mul hU')).mul (hfMc.sub hfPc))
    have h2 : Continuous (fun x => (-s) * fM' x + max 0 (-s * U' x) * (fP x - fM x)) :=
      (continuous_const.mul hfM').add
        ((continuous_const.max (continuous_const.mul hU')).mul (hfPc.sub hfMc))
    exact (h1.add h2).mul (Real.continuous_exp.comp hUc.neg)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

theorem stickyZigZag1DGeneratorInvariant : Cascade.stickyZigZag1DGeneratorInvariant := by
  intro s κ R _hs hκ _hR U U' hU hU' fPN fPN' fPP fPP' fMN fMN' fMP fMP'
    hfPN hfPN' hfPP hfPP' hfMN hfMN' hfMP hfMP' hBdryNeg hBdryPos
  unfold stickyZigZag1DGenIntegral
  dsimp only
  rw [stickySlab_integral_eq s (-R) 0 U U' fPN fPN' fMN fMN' hU hU' hfPN hfPN' hfMN hfMN',
      stickySlab_integral_eq s 0 R U U' fPP fPP' fMP fMP' hU hU' hfPP hfPP' hfMP hfMP']
  rw [hBdryNeg.1, hBdryNeg.2, hBdryPos.1, hBdryPos.2]
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  field_simp [hκ_ne]
  ring

/-! ### Target 4: `stickyFluxBalanceUnique` -/

theorem stickyFluxBalanceUnique : Cascade.stickyFluxBalanceUnique := by
  intro s κ r _hs hκ hzero
  have hspec := hzero
    (fun x => x + 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun x => (hasDerivAt_id x).add_const 1) continuous_const
    (fun x => hasDerivAt_const x 0) continuous_const
    (fun x => hasDerivAt_const x 0) continuous_const
    (fun x => hasDerivAt_const x 0) continuous_const
    ⟨by norm_num, rfl⟩ ⟨rfl, rfl⟩
  unfold stickyZigZag1DGenIntegral at hspec
  dsimp only at hspec
  rw [stickySlab_integral_eq s (-1) 0 (fun _ => 0) (fun _ => 0)
        (fun x => x + 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun x => hasDerivAt_const x 0) continuous_const
        (fun x => (hasDerivAt_id x).add_const 1) continuous_const
        (fun x => hasDerivAt_const x 0) continuous_const,
      stickySlab_integral_eq s 0 1 (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun x => hasDerivAt_const x 0) continuous_const
        (fun x => hasDerivAt_const x 0) continuous_const
        (fun x => hasDerivAt_const x 0) continuous_const] at hspec
  simp only [neg_zero, Real.exp_zero, zero_add, sub_zero, mul_one, mul_zero, zero_sub,
    add_zero, sub_self] at hspec
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have h1 : s - κ⁻¹ * r = 0 := by linarith
  have h2 : κ * (s - κ⁻¹ * r) = 0 := by rw [h1, mul_zero]
  have h3 : κ * s - r = 0 := by
    calc κ * s - r = κ * s - (κ * κ⁻¹) * r := by rw [mul_inv_cancel₀ hκ_ne, one_mul]
      _ = κ * (s - κ⁻¹ * r) := by ring
      _ = 0 := h2
  linarith

/-! ### Target 5: `stickyZigZagMultiDimGenerator` -/

theorem stickyZigZagMultiDimGenerator : Cascade.stickyZigZagMultiDimGenerator := by
  intro d s κ R hs hκ hR U U' hU hU' fPN fPN' fPP fPP' fMN fMN' fMP fMP'
    hfPN hfPN' hfPP hfPP' hfMN hfMN' hfMP hfMP' hBdryNeg hBdryPos wRest
  apply Finset.sum_eq_zero
  intro i _
  rw [stickyZigZag1DGeneratorInvariant (s i) (κ i) (R i) (hs i) (hκ i) (hR i)
        (U i) (U' i) (hU i) (hU' i)
        (fPN i) (fPN' i) (fPP i) (fPP' i) (fMN i) (fMN' i) (fMP i) (fMP' i)
        (hfPN i) (hfPN' i) (hfPP i) (hfPP' i) (hfMN i) (hfMN' i) (hfMP i) (hfMP' i)
        (hBdryNeg i) (hBdryPos i), mul_zero]

/-! ### Target 6: `piecewiseLinearMomentIntegrals` -/

theorem piecewiseLinearMomentIntegrals : Cascade.piecewiseLinearMomentIntegrals := by
  intro t0 t1 x0 v
  dsimp only
  refine ⟨?_, ?_⟩
  · let F1 : ℝ → ℝ := fun t => x0 * t + (1 / 2 : ℝ) * v * (t - t0) ^ 2
    have hderiv : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt F1 (x0 + v * (t - t0)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => x0 * s) (x0 * 1) t :=
        (hasDerivAt_id t).const_mul x0
      have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * v * (s - t0) ^ 2)
          ((1 / 2 : ℝ) * v * ((2 : ℕ) * (t - t0) ^ (2 - 1) * 1)) t :=
        (((hasDerivAt_id t).sub_const t0).pow 2).const_mul ((1 / 2 : ℝ) * v)
      convert h1.add h2 using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ => x0 + v * (t - t0)) volume t0 t1 :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable
        t0 t1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F1]
    ring
  · let F2 : ℝ → ℝ := fun t =>
      x0 ^ 2 * t + x0 * v * (t - t0) ^ 2 + (1 / 3 : ℝ) * v ^ 2 * (t - t0) ^ 3
    have hderiv : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt F2 ((x0 + v * (t - t0)) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => x0 ^ 2 * s) (x0 ^ 2 * 1) t :=
        (hasDerivAt_id t).const_mul (x0 ^ 2)
      have h2 : HasDerivAt (fun s : ℝ => x0 * v * (s - t0) ^ 2)
          (x0 * v * ((2 : ℕ) * (t - t0) ^ (2 - 1) * 1)) t :=
        (((hasDerivAt_id t).sub_const t0).pow 2).const_mul (x0 * v)
      have h3 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * v ^ 2 * (s - t0) ^ 3)
          ((1 / 3 : ℝ) * v ^ 2 * ((3 : ℕ) * (t - t0) ^ (3 - 1) * 1)) t :=
        (((hasDerivAt_id t).sub_const t0).pow 3).const_mul ((1 / 3 : ℝ) * v ^ 2)
      convert (h1.add h2).add h3 using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ => (x0 + v * (t - t0)) ^ 2) volume t0 t1 :=
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).intervalIntegrable
        t0 t1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F2]
    ring

/-! ### Target 7: `lazyEagerBisimulation` -/

/-- Two-step semigroup merge property for `lazyAdvanceStep` over `t0 ≤ t1 ≤ t2`. -/
private lemma lazyAdvanceStep_merge (tBurn tTotal t0 t1 t2 x0 v : ℝ)
    (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) :
    let s1 := lazyAdvanceStep tBurn tTotal t0 t1 x0 v
    let s2 := lazyAdvanceStep tBurn tTotal t1 t2 s1.1 v
    (s2.1, s1.2.1 + s2.2.1, s1.2.2.1 + s2.2.2.1, s1.2.2.2 + s2.2.2.2) =
      lazyAdvanceStep tBurn tTotal t0 t2 x0 v := by
  dsimp only [lazyAdvanceStep]
  by_cases hv : v = 0
  · subst hv
    simp
  · set u1 := max t0 tBurn
    set w1 := min t1 tTotal
    set u2 := max t1 tBurn
    set w2 := min t2 tTotal
    have hpos_eq : x0 + v * (t1 - t0) + v * (t2 - t1) = x0 + v * (t2 - t0) := by ring
    by_cases h1 : u1 < w1 <;> by_cases h2 : u2 < w2
    · -- Both sub-steps overlap the window: they meet cleanly at `t1`.
      have hburn_lt_t1 : tBurn < t1 :=
        lt_of_le_of_lt (le_max_right t0 tBurn) (lt_of_lt_of_le h1 (min_le_left t1 tTotal))
      have hu2_eq : u2 = t1 := max_eq_left (le_of_lt hburn_lt_t1)
      have ht1_lt_tot : t1 < tTotal := by
        have := lt_of_lt_of_le h2 (min_le_right t2 tTotal)
        rwa [hu2_eq] at this
      have hw1_eq : w1 = t1 := min_eq_left (le_of_lt ht1_lt_tot)
      have h12_win : u1 < w2 := by
        calc u1 < w1 := h1
          _ = u2 := by rw [hw1_eq, hu2_eq]
          _ < w2 := h2
      simp only [h1, h2, h12_win, hv, ne_eq, not_false_eq_true, and_self, ite_true,
        Prod.mk.injEq]
      refine ⟨hpos_eq, ?_, ?_, ?_⟩
      · rw [hw1_eq, hu2_eq]; ring
      · rw [hw1_eq, hu2_eq]; ring
      · rw [hw1_eq, hu2_eq]; ring
    · -- Only first sub-step overlaps: `w1 = w2`.
      have hburn_lt_t1 : tBurn < t1 :=
        lt_of_le_of_lt (le_max_right t0 tBurn) (lt_of_lt_of_le h1 (min_le_left t1 tTotal))
      have hu2_eq : u2 = t1 := max_eq_left (le_of_lt hburn_lt_t1)
      have hw_eq : w1 = w2 := by
        apply le_antisymm
        · exact min_le_min_right tTotal h12
        · have hnot : w2 ≤ t1 := by simpa [hu2_eq] using not_lt.mp h2
          exact le_min hnot (min_le_right t2 tTotal)
      have h12_win : u1 < w2 := by rwa [← hw_eq]
      simp only [h1, h2, h12_win, hv, ne_eq, not_false_eq_true, and_self, false_and,
        ite_true, ite_false, add_zero, Prod.mk.injEq]
      refine ⟨hpos_eq, ?_, ?_, ?_⟩ <;> rw [hw_eq]
    · -- Only second sub-step overlaps: `u1 = u2`.
      have ht1_lt_tot : t1 < tTotal :=
        lt_of_le_of_lt (le_max_left t1 tBurn) (lt_of_lt_of_le h2 (min_le_right t2 tTotal))
      have hw1_eq : w1 = t1 := min_eq_left (le_of_lt ht1_lt_tot)
      have hu_eq : u1 = u2 := by
        apply le_antisymm
        · exact max_le_max_right tBurn h01
        · have hnot : t1 ≤ u1 := by simpa [hw1_eq] using not_lt.mp h1
          exact max_le hnot (le_max_right t0 tBurn)
      have h12_win : u1 < w2 := by rwa [hu_eq]
      simp only [h1, h2, h12_win, hv, ne_eq, not_false_eq_true, and_self, false_and,
        ite_true, ite_false, zero_add, Prod.mk.injEq]
      refine ⟨hpos_eq, ?_, ?_, ?_⟩
      · rw [hu_eq]
      · rw [hu_eq]; ring
      · rw [hu_eq]; ring
    · -- Neither sub-step overlaps: the combined step cannot overlap either.
      have h12_not : ¬ u1 < w2 := by
        intro hlt
        by_cases ht1 : t1 ≤ u1
        · have hu2_le : u2 ≤ u1 := max_le ht1 (le_max_right t0 tBurn)
          exact h2 (lt_of_le_of_lt hu2_le hlt)
        · have hu1_lt_t1 : u1 < t1 := not_le.mp ht1
          have hu1_lt_tot : u1 < tTotal := lt_of_lt_of_le hlt (min_le_right t2 tTotal)
          exact h1 (lt_min hu1_lt_t1 hu1_lt_tot)
      simp only [h1, h2, h12_not, hv, ne_eq, not_false_eq_true, false_and, ite_false,
        add_zero]
      exact Prod.ext hpos_eq rfl

theorem lazyEagerBisimulation : Cascade.lazyEagerBisimulation := by
  intro tBurn tTotal v t0 x0 ts tEnd hpw
  induction ts generalizing t0 x0 with
  | nil =>
    simp only [List.nil_append, eagerAdvanceList]
    rcases hstep : lazyAdvanceStep tBurn tTotal t0 tEnd x0 v with ⟨x1, a1, m1, q1⟩
    simp
  | cons t1 rest ih =>
    simp only [List.cons_append] at hpw ⊢
    rw [List.pairwise_cons] at hpw
    have h01 : t0 ≤ t1 := hpw.1 t1 List.mem_cons_self
    have hpw_tail : List.Pairwise (· ≤ ·) (t1 :: (rest ++ [tEnd])) := hpw.2
    have h1end : t1 ≤ tEnd := by
      have htail := (List.pairwise_cons.mp hpw_tail).1
      exact htail tEnd (List.mem_append_right rest List.mem_cons_self)
    dsimp only [eagerAdvanceList]
    rw [ih t1 (lazyAdvanceStep tBurn tTotal t0 t1 x0 v).1 hpw_tail]
    exact lazyAdvanceStep_merge tBurn tTotal t0 t1 tEnd x0 v h01 h1end

/-! ### Target 8: `refDistTrackerExact` -/

private lemma refDistQuad_eq_sum_sq {d : ℕ} (tAnchor : ℝ) (a b : Vec d) (t : ℝ) :
    refDistQuad tAnchor a b t = ∑ k : Fin d, (a k + (t - tAnchor) * b k) ^ 2 := by
  unfold refDistQuad
  dsimp only
  have hexp : ∀ k : Fin d,
      (a k + (t - tAnchor) * b k) ^ 2 =
        a k ^ 2 + 2 * (t - tAnchor) * (a k * b k) + (t - tAnchor) ^ 2 * b k ^ 2 := by
    intro k; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem refDistTrackerExact : Cascade.refDistTrackerExact := by
  refine ⟨?_, ?_⟩
  · intro d tAnchor t x0 v xRef invS
    dsimp only
    rw [refDistQuad_eq_sum_sq]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro d tAnchor tNow t x0 v xRef invS j vNew
    dsimp only
    rw [refDistQuad_eq_sum_sq]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ite_true]
      ring
    · simp only [Function.update_of_ne hk, hk, ite_false]
      ring

end Cascade.StickyZigZag
