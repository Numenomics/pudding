import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Cascade.Bridges.Rng

/-!
# Box–Muller Domain Bounds, Quadrant-Reduction Identities, & Chunked Philox Continuity

Formalizes the mathematical guarantees behind the vectorized AVX2+FMA `Philox-4x32-10` +
Box–Muller normal generator (`numenomics-core::rng::Substream::fill_normal_f64`):

1. **52-bit Uniform Mapping & Strict Positivity** (`bits52Of_lt`, `uniform52_eq_bit_or_sub`,
   `uniform52_lower_bound`, `uniform52_upper_bound`, `uniform52_mem_Ioo`, `uniform52_log_neg`,
   `boxMuller_radicand_pos`, `boxMuller_radius_pos`, `boxMuller_radius_sq`):
   For any pair of 32-bit Philox words `(w0, w1)`, the 52-bit integer
   `k = (w0 << 20) | (w1 >> 12)` satisfies `k < 2^52`. The centered uniform
   `u(k) = (k + 1/2) / 2^52` coincides algebraically with the IEEE-754 bit-OR subtraction
   `(1 + k / 2^52) - (1 - 2^-53)` and lies strictly in `[2^-53, 1 - 2^-53] ⊂ (0, 1)`.
   Consequently `log(u(k)) < 0`, `-2 * log(u(k)) > 0`, and `sqrt(-2 * log(u(k))) > 0`,
   ruling out `NaN` and `±Inf` in Box–Muller across the entire 52-bit input domain.
2. **Quadrant-Reduction Trigonometric Identities** (`quadrant_sin_eq`, `quadrant_cos_eq`,
   `quadrant_pythagorean`, `quadrant_trig_pythagorean`, `reduced_angle_abs_le`,
   `boxMuller_energy_eq`):
   For any integer quadrant `q : ℤ` and reduced angle `r : ℝ`, `sin(q * (π/2) + r)` and
   `cos(q * (π/2) + r)` are determined exactly by `q mod 4` and `(sin r, cos r)`,
   satisfying `sin² + cos² = 1` and preserving the Box–Muller radial energy
   `z₀² + z₁² = -2 log(u₁)`. When `|4u - q| ≤ 1/2`, the reduced angle `r = 2πu - q(π/2)`
   satisfies `|r| ≤ π/4`.
3. **Chunked Philox Counter Continuity** (`stepN_four_mul_of_empty`,
   `nthWord_chunked_of_empty`, `batch8_counter_advance`, `batch8_word_eq`):
   Starting from an empty buffer (`bufIdx = 4`), evaluating `m` consecutive Philox-4x32-10
   blocks at lanes `lane, lane + 1, ..., lane + (m - 1)` (mod `2^32`) produces the exact
   same `4 * m` 32-bit words as `4 * m` sequential `next_u32` calls and advances
   `subdrawLane` by `m` (in particular, `m = 8` for the 8-lane AVX2 generator advances
   `subdrawLane` by `8` and leaves `bufIdx = 4`).
-/

namespace Cascade.Bridges.BoxMullerBounds

open Real Cascade.Rng Cascade.RngProofs

/-! ## 1. 52-bit Uniform Mapping & Box–Muller Positivity -/

/-- The 52-bit integer assembled from two 32-bit Philox words `(w0, w1)`:
`((w0 as u64) << 20) | ((w1 as u64) >> 12)`. -/
def bits52Of (w0 w1 : U32) : BitVec 64 :=
  (w0.setWidth 64 <<< 20) ||| (w1.setWidth 64 >>> 12)

/-- Every 52-bit uniform integer extracted from `(w0, w1)` is strictly less than `2^52`. -/
theorem bits52Of_lt (w0 w1 : U32) : (bits52Of w0 w1).toNat < 2 ^ 52 := by
  have hw0 := w0.isLt
  have hw1 := w1.isLt
  have hlo : (w1.setWidth 64 >>> 12).toNat < 2 ^ 20 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : w1.toNat < 2 ^ 64)]
    omega
  have hhi : (w0.setWidth 64 <<< 20).toNat = w0.toNat <<< 20 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : w0.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [bits52Of, BitVec.toNat_or, hhi]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  omega

/-- Centered 52-bit uniform mapping `u(k) = (k + 1/2) / 2^52`. -/
noncomputable def uniform52 (k : ℕ) : ℝ :=
  ((k : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ^ 52

/-- Exact algebraic equivalence between `uniform52 k` and the IEEE-754 bit-OR trick
`(1 + k / 2^52) - (1 - 2^-53)` used in the AVX2 uniform converter. -/
theorem uniform52_eq_bit_or_sub (k : ℕ) :
    uniform52 k = (1 + (k : ℝ) / (2 : ℝ) ^ 52) - (1 - (1 : ℝ) / (2 : ℝ) ^ 53) := by
  unfold uniform52
  ring

/-- Lower bound: `uniform52 k ≥ 2^-53` for every `k : ℕ`. -/
theorem uniform52_lower_bound (k : ℕ) : (1 : ℝ) / (2 : ℝ) ^ 53 ≤ uniform52 k := by
  unfold uniform52
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Upper bound: `uniform52 k ≤ 1 - 2^-53` for every `k < 2^52`. -/
theorem uniform52_upper_bound {k : ℕ} (hk : k < 2 ^ 52) :
    uniform52 k ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ 53 := by
  unfold uniform52
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ 52 := by
    have hnat : k + 1 ≤ 2 ^ 52 := hk
    exact_mod_cast hnat
  linarith

/-- Strict open-interval containment `0 < u(k) < 1` for every `k < 2^52`. -/
theorem uniform52_mem_Ioo {k : ℕ} (hk : k < 2 ^ 52) :
    0 < uniform52 k ∧ uniform52 k < 1 := by
  have hlo := uniform52_lower_bound k
  have hhi := uniform52_upper_bound hk
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ 53 := by positivity
  constructor <;> linarith

/-- Strictly negative logarithm `log(u(k)) < 0` for every `k < 2^52`. -/
theorem uniform52_log_neg {k : ℕ} (hk : k < 2 ^ 52) :
    Real.log (uniform52 k) < 0 := by
  obtain ⟨hpos, hlt⟩ := uniform52_mem_Ioo hk
  exact Real.log_neg hpos hlt

/-- Strictly positive Box–Muller radicand `-2 * log(u(k)) > 0` for every `k < 2^52`. -/
theorem boxMuller_radicand_pos {k : ℕ} (hk : k < 2 ^ 52) :
    0 < -2 * Real.log (uniform52 k) := by
  have h := uniform52_log_neg hk
  linarith

/-- Strictly positive Box–Muller radius `sqrt(-2 * log(u(k))) > 0` for every `k < 2^52`. -/
theorem boxMuller_radius_pos {k : ℕ} (hk : k < 2 ^ 52) :
    0 < Real.sqrt (-2 * Real.log (uniform52 k)) :=
  Real.sqrt_pos.mpr (boxMuller_radicand_pos hk)

/-- Exact squaring identity `sqrt(-2 * log(u(k)))^2 = -2 * log(u(k))`. -/
theorem boxMuller_radius_sq {k : ℕ} (hk : k < 2 ^ 52) :
    (Real.sqrt (-2 * Real.log (uniform52 k))) ^ 2 = -2 * Real.log (uniform52 k) :=
  Real.sq_sqrt (le_of_lt (boxMuller_radicand_pos hk))

/-! ## 2. Quadrant-Reduction Trigonometric Identities -/

/-- Reconstruct `sin(q * π/2 + r)` from `(sin r, cos r)` and `q mod 4`. -/
def quadrantSin (q : ℤ) (s c : ℝ) : ℝ :=
  if q % 4 = 0 then s
  else if q % 4 = 1 then c
  else if q % 4 = 2 then -s
  else -c

/-- Reconstruct `cos(q * π/2 + r)` from `(sin r, cos r)` and `q mod 4`. -/
def quadrantCos (q : ℤ) (s c : ℝ) : ℝ :=
  if q % 4 = 0 then c
  else if q % 4 = 1 then -s
  else if q % 4 = 2 then -c
  else s

private lemma sin_add_two_pi_mul_int (x : ℝ) (m : ℤ) :
    Real.sin (x + m * (2 * Real.pi)) = Real.sin x := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using Real.sin_add_int_mul_two_pi x m

private lemma cos_add_two_pi_mul_int (x : ℝ) (m : ℤ) :
    Real.cos (x + m * (2 * Real.pi)) = Real.cos x := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using Real.cos_add_int_mul_two_pi x m

/-- Exact quadrant reduction for sine: for every `q : ℤ` and `r : ℝ`,
`sin(q * (π / 2) + r) = quadrantSin q (sin r) (cos r)`. -/
theorem quadrant_sin_eq (q : ℤ) (r : ℝ) :
    Real.sin ((q : ℝ) * (Real.pi / 2) + r) = quadrantSin q (Real.sin r) (Real.cos r) := by
  have hdiv : (q : ℝ) = ((q % 4 : ℤ) : ℝ) + 4 * ((q / 4 : ℤ) : ℝ) := by
    have h := (Int.emod_add_mul_ediv q 4).symm
    exact_mod_cast h
  have harg : (q : ℝ) * (Real.pi / 2) + r =
      (((q % 4 : ℤ) : ℝ) * (Real.pi / 2) + r) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; ring
  rw [harg, sin_add_two_pi_mul_int]
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp [quadrantSin, h]
  · simp only [quadrantSin, h, one_ne_zero, ↓reduceIte, Int.cast_one, one_mul]
    rw [add_comm, Real.sin_add_pi_div_two]
  · simp only [quadrantSin, h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Int.cast_ofNat]
    have e : (2 : ℝ) * (Real.pi / 2) + r = r + Real.pi := by ring
    rw [e, Real.sin_add_pi]
  · simp only [quadrantSin, h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Int.cast_ofNat, show (3 : ℤ) ≠ 2 by omega]
    have e : (3 : ℝ) * (Real.pi / 2) + r = (r + Real.pi / 2) + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_add_pi_div_two]

/-- Exact quadrant reduction for cosine: for every `q : ℤ` and `r : ℝ`,
`cos(q * (π / 2) + r) = quadrantCos q (sin r) (cos r)`. -/
theorem quadrant_cos_eq (q : ℤ) (r : ℝ) :
    Real.cos ((q : ℝ) * (Real.pi / 2) + r) = quadrantCos q (Real.sin r) (Real.cos r) := by
  have hdiv : (q : ℝ) = ((q % 4 : ℤ) : ℝ) + 4 * ((q / 4 : ℤ) : ℝ) := by
    have h := (Int.emod_add_mul_ediv q 4).symm
    exact_mod_cast h
  have harg : (q : ℝ) * (Real.pi / 2) + r =
      (((q % 4 : ℤ) : ℝ) * (Real.pi / 2) + r) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; ring
  rw [harg, cos_add_two_pi_mul_int]
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp [quadrantCos, h]
  · simp only [quadrantCos, h, one_ne_zero, ↓reduceIte, Int.cast_one, one_mul]
    rw [add_comm, Real.cos_add_pi_div_two]
  · simp only [quadrantCos, h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Int.cast_ofNat]
    have e : (2 : ℝ) * (Real.pi / 2) + r = r + Real.pi := by ring
    rw [e, Real.cos_add_pi]
  · simp only [quadrantCos, h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Int.cast_ofNat, show (3 : ℤ) ≠ 2 by omega]
    have e : (3 : ℝ) * (Real.pi / 2) + r = (r + Real.pi / 2) + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]

/-- Algebraic sum-of-squares preservation for quadrant reconstruction. -/
theorem quadrant_pythagorean (q : ℤ) (s c : ℝ) :
    quadrantSin q s c ^ 2 + quadrantCos q s c ^ 2 = s ^ 2 + c ^ 2 := by
  unfold quadrantSin quadrantCos
  split_ifs <;> ring

/-- Exact Pythagorean identity after quadrant reduction. -/
theorem quadrant_trig_pythagorean (q : ℤ) (r : ℝ) :
    Real.sin ((q : ℝ) * (Real.pi / 2) + r) ^ 2 +
      Real.cos ((q : ℝ) * (Real.pi / 2) + r) ^ 2 = 1 := by
  rw [quadrant_sin_eq, quadrant_cos_eq, quadrant_pythagorean, Real.sin_sq_add_cos_sq]

/-- Nearest-quadrant reduction maps `θ = 2π u` into `|r| ≤ π / 4`. -/
theorem reduced_angle_abs_le {u : ℝ} {q : ℤ} (hq : |4 * u - (q : ℝ)| ≤ 1 / 2) :
    |2 * Real.pi * u - (q : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 := by
  have hfac : 2 * Real.pi * u - (q : ℝ) * (Real.pi / 2) = (4 * u - (q : ℝ)) * (Real.pi / 2) := by
    ring
  rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have hpi : 0 < Real.pi / 2 := by positivity
  nlinarith

/-- Box–Muller radial energy identity: `(r cos θ)² + (r sin θ)² = -2 log(u(k₁))`. -/
theorem boxMuller_energy_eq {k₁ : ℕ} (hk₁ : k₁ < 2 ^ 52) (θ : ℝ) :
    (Real.sqrt (-2 * Real.log (uniform52 k₁)) * Real.cos θ) ^ 2 +
      (Real.sqrt (-2 * Real.log (uniform52 k₁)) * Real.sin θ) ^ 2 =
      -2 * Real.log (uniform52 k₁) := by
  have hsq := boxMuller_radius_sq hk₁
  calc
    (Real.sqrt (-2 * Real.log (uniform52 k₁)) * Real.cos θ) ^ 2 +
        (Real.sqrt (-2 * Real.log (uniform52 k₁)) * Real.sin θ) ^ 2
      = (Real.sqrt (-2 * Real.log (uniform52 k₁))) ^ 2 *
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (Real.sqrt (-2 * Real.log (uniform52 k₁))) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = -2 * Real.log (uniform52 k₁) := by rw [mul_one, hsq]

/-! ## 3. Chunked Philox Counter Continuity -/

/-- The `j`-th Philox block starting from `s.subdrawLane` (wrapping modulo `2^32`). -/
def blockWords (s : Rng.Substream) (j : ℕ) : Ctr4 :=
  block (ctrOf (s.subdrawLane + BitVec.ofNat 32 j) s.stepIdx s.chainId) s.key

/-- Substream state after consuming `m` complete 4-word Philox blocks from an empty buffer. -/
def advanceBlocks (s : Rng.Substream) : ℕ → Rng.Substream
  | 0 => s
  | m + 1 =>
      { s with
        buffer := blockWords s m
        subdrawLane := s.subdrawLane + BitVec.ofNat 32 (m + 1)
        bufIdx := 4 }

private lemma bitvec32_add_ofNat_zero (x : U32) :
    x + BitVec.ofNat 32 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

private lemma bitvec32_add_ofNat_succ (x : U32) (m : ℕ) :
    x + BitVec.ofNat 32 m + (1 : U32) = x + BitVec.ofNat 32 (m + 1) := by
  rw [BitVec.add_assoc, ofNat_succ]

/-- Four sequential `next_u32` calls from an empty buffer (`bufIdx = 4`) evaluate one
Philox block at `s.subdrawLane`, advance `subdrawLane` by `1`, and return to `bufIdx = 4`. -/
theorem stepN_four_of_empty (s : Rng.Substream) (hbuf : s.bufIdx = 4) :
    stepN s 4 =
      { s with
        buffer := block (ctrOf s.subdrawLane s.stepIdx s.chainId) s.key
        subdrawLane := s.subdrawLane + 1
        bufIdx := 4 } := by
  simp [stepN, Function.iterate_succ_apply', Substream.nextU32, Substream.refill, hbuf]

/-- Consuming `4 * m` words sequentially from an empty buffer matches `advanceBlocks s m`,
advancing `subdrawLane` by `m` (modulo `2^32`) and leaving `bufIdx = 4`. -/
theorem stepN_four_mul_of_empty (s : Rng.Substream) (hbuf : s.bufIdx = 4) (m : ℕ) :
    stepN s (4 * m) = advanceBlocks s m := by
  induction m with
  | zero =>
    simp [stepN, advanceBlocks]
  | succ m ih =>
    have hsplit : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hsplit, stepN, Function.iterate_add_apply, ← stepN, ← stepN, ih]
    cases m with
    | zero =>
      simp only [advanceBlocks, stepN_four_of_empty s hbuf, blockWords, bitvec32_add_ofNat_zero]
      rfl
    | succ k =>
      simp only [advanceBlocks]
      rw [stepN_four_of_empty _ rfl]
      simp only [blockWords]
      congr 1
      exact bitvec32_add_ofNat_succ s.subdrawLane (k + 1)

/-- Every word `4 * j + w` (`w < 4`) drawn sequentially from an empty buffer equals word `w`
of the Philox block at counter lane `s.subdrawLane + j` (modulo `2^32`). -/
theorem nthWord_chunked_of_empty (s : Rng.Substream) (hbuf : s.bufIdx = 4)
    (j w : ℕ) (hw : w < 4) :
    s.nthWord (4 * j + w) = (blockWords s j).get w := by
  rw [nthWord_eq, show 4 * j + w = w + 4 * j by omega, stepN,
    Function.iterate_add_apply, ← stepN, ← stepN, stepN_four_mul_of_empty s hbuf j]
  have hstate : (advanceBlocks s j).bufIdx = 4 ∧
      (advanceBlocks s j).subdrawLane = s.subdrawLane + BitVec.ofNat 32 j ∧
      (advanceBlocks s j).stepIdx = s.stepIdx ∧
      (advanceBlocks s j).chainId = s.chainId ∧
      (advanceBlocks s j).key = s.key := by
    cases j with
    | zero =>
      simp [advanceBlocks, hbuf]
    | succ k =>
      simp [advanceBlocks]
  obtain ⟨hb, hl, hs, hc, hk⟩ := hstate
  have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw4 with rfl | rfl | rfl | rfl
  · simp [stepN, Substream.nextU32, Substream.refill, blockWords, hb, hl, hs, hc, hk]
  · simp [stepN, Substream.nextU32, Substream.refill, blockWords, hb, hl, hs, hc, hk]
  · simp [stepN, Substream.nextU32, Substream.refill, blockWords, hb, hl, hs, hc, hk]
  · simp [stepN, Substream.nextU32, Substream.refill, blockWords, hb, hl, hs, hc, hk]

/-- 8-block AVX2 batch counter continuity: generating 8 consecutive Philox blocks advances
`subdrawLane` by exactly `8` (modulo `2^32`) and leaves `bufIdx = 4`. -/
theorem batch8_counter_advance (s : Rng.Substream) (hbuf : s.bufIdx = 4) :
    (stepN s 32).subdrawLane = s.subdrawLane + 8 ∧ (stepN s 32).bufIdx = 4 := by
  have h := stepN_four_mul_of_empty s hbuf 8
  change stepN s 32 = advanceBlocks s 8 at h
  rw [h]
  simp [advanceBlocks]

/-- 8-block AVX2 batch word-stream equivalence: all 32 words emitted by 8 parallel Philox
blocks `c, c + 1, ..., c + 7` are bit-identical to 32 sequential `next_u32` calls. -/
theorem batch8_word_eq (s : Rng.Substream) (hbuf : s.bufIdx = 4) (j : Fin 8) (w : Fin 4) :
    s.nthWord (4 * j.val + w.val) = (blockWords s j.val).get w.val :=
  nthWord_chunked_of_empty s hbuf j.val w.val w.isLt

end Cascade.Bridges.BoxMullerBounds
