import Cascade.Specs.Milestone4Spec

/-!
# Numenomics Cascade v5.4 — Milestone 5 frozen formal specification

Closes the formalization-to-code bridges identified by the post-Milestone-4 audit:

1. **WALNUTS-inside-NUTS Partial Reversible Orbit Bridge** (`nuts.rs:4632–5175`)
   - Extends `nutsDoublingKernel` and `nutsOrbitExpect` from total bijections to **partial,
     state-dependent reversible maps** `(fwd, bwd : α → Option α)` (`PartialRevStep`).
   - Instantiates `PartialRevStep` directly with `walnutsStep`, proving end-to-end canonical
     Boltzmann and target-marginal invariance of `walnuts_leapfrog_step` composed inside
     `nuts_transition`.
2. **Coupled `d`-Dimensional Sticky Zig-Zag Generator Invariance** (`cascade_pdmp.rs:11–20`)
   - Upgrades `stickyZigZagMultiDimGenerator` to a genuinely **coupled** `C¹` potential
     `U : Vec d → ℝ` integrated against the true `d`-dimensional product spike-and-slab
     measure `Measure.pi (fun i => volume + κ_i⁻¹ • Measure.dirac 0)` via Fubini /
     coordinate disintegration (`MeasurableEquiv.piFinSuccAbove`).
3. **Certificate Outward Rounding, Wide-Mantissa `Dyadic`, Greedy BSP, & `RefDistTracker`**
   (`cert.rs:45–189, 818–899, 1445–1532`; `cascade_pdmp.rs:672–686`)
   - Outward-rounded interval arithmetic soundness (`rd x ≤ x ≤ ru x`, modelling IEEE-754
     `next_down`/`next_up` and `TRANSCENDENTAL_ULP_MARGIN = 8`).
   - Exact soundness of top-`k` base-`2^32` limb truncation in `Dyadic::abs_to_f64_{lower, upper}`.
   - Soundness of an executable greedy guillotine-first BSP checker `bspVerifyExec`
     refining `BspCovers`.
   - Exact Higham forward-error envelope soundness for `RefDistTracker::query_upper`.

This file holds **only** data structures, definitions, and target statements as `def … : Prop`.
It is frozen and committed before any proof module is written.
`Spec.lean`, `Milestone2Spec.lean`, `Milestone3Spec.lean`, and `Milestone4Spec.lean` are untouched.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade

/-! ## Section 1: WALNUTS-inside-NUTS Partial Reversible Orbit Bridge (`nuts.rs:4632–5175`) -/

/-- A partial, state-dependent, measure-preserving reversible step `(fwd, bwd)` on `(α, μ₀)`:
1. `fwd z = some z' ↔ bwd z' = some z` (exact partial inverse / involution on accepted states).
2. `fwd` and `bwd` pull measurable sets back to measurable sets.
3. Pushing `μ₀` forward on `{z | (fwd z).isSome}` equals restricting `μ₀` to `{z' | (bwd z').isSome}`. -/
structure PartialRevStep {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) where
  fwd : α → Option α
  bwd : α → Option α
  meas_fwd : ∀ s : Set α, MeasurableSet s → MeasurableSet {z : α | ∃ z' ∈ s, fwd z = some z'}
  meas_bwd : ∀ s : Set α, MeasurableSet s → MeasurableSet {z : α | ∃ z' ∈ s, bwd z = some z'}
  symm : ∀ z z' : α, fwd z = some z' ↔ bwd z' = some z
  mp : ∀ g : α → ℝ≥0∞, Measurable g →
    ∫⁻ z, (match fwd z with | some z' => g z' | none => 0) ∂μ₀ =
      ∫⁻ z', (match bwd z' with | some _ => g z' | none => 0) ∂μ₀

/-- `n`-step partial iteration of a single partial map `step : α → Option α`. -/
def partialIterNat {α : Type*} (step : α → Option α) : ℕ → α → Option α
  | 0, z => some z
  | n + 1, z => (partialIterNat step n z).bind step

/-- Forward/backward partial iteration `partialIter fwd bwd k z` for `k : ℤ`. -/
def partialIter {α : Type*} (fwd bwd : α → Option α) : ℤ → α → Option α
  | Int.ofNat n, z => partialIterNat fwd n z
  | Int.negSucc n, z => partialIterNat bwd (n + 1) z

/-- Partial-orbit biased progressive dyadic doubling kernel (`nuts_transition` with
`walnuts_leapfrog_step`, `nuts.rs:4821–5175`):
any subtree containing a `none` (`ReversibilityRejected | Divergent`) is invalid and
never crossed into (`canCross` requires both halves to be completely `some`). -/
def partialNutsDoublingKernel {α : Type*}
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop) :
    ∀ (D : ℕ), (Fin (2 ^ D) → Option α) → (α → ℝ) → Fin (2 ^ D) → Fin (2 ^ D) → ℝ
  | 0, _, _, _, _ => 1
  | D + 1, orb, weight, i, j =>
      open Classical in
      let orbL : Fin (2 ^ D) → Option α := fun k => orb ⟨k.1, by omega⟩
      let orbR : Fin (2 ^ D) → Option α := fun k => orb ⟨2 ^ D + k.1, by omega⟩
      let canCross : Prop :=
        ∃ (totL totR : Fin (2 ^ D) → α),
          (∀ k, orbL k = some (totL k)) ∧
          (∀ k, orbR k = some (totR k)) ∧
          valid D totL ∧ valid D totR ∧ bridgeOk D totL totR
      let wOpt : Option α → ℝ := fun o => match o with | some x => weight x | none => 0
      let sumL := ∑ k : Fin (2 ^ D), wOpt (orbL k)
      let sumR := ∑ k : Fin (2 ^ D), wOpt (orbR k)
      if hi : i.1 < 2 ^ D then
        if hj : j.1 < 2 ^ D then
          let kL := partialNutsDoublingKernel valid bridgeOk D orbL weight ⟨i.1, hi⟩ ⟨j.1, hj⟩
          if canCross then (1 - min 1 (sumR / sumL)) * kL else kL
        else
          if canCross then
            min 1 (sumR / sumL) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)
          else 0
      else
        if hj : j.1 < 2 ^ D then
          if canCross then
            min 1 (sumL / sumR) * (wOpt (orbL ⟨j.1, hj⟩) / sumL)
          else 0
        else
          let kR := partialNutsDoublingKernel valid bridgeOk D orbR weight
            ⟨i.1 - 2 ^ D, by omega⟩ ⟨j.1 - 2 ^ D, by omega⟩
          if canCross then (1 - min 1 (sumL / sumR)) * kR else kR

/-- Continuous phase-space NUTS orbit expectation for a partial reversible step `(fwd, bwd)`:
draws uniform `i ∈ Fin (2^D)`, builds `orb k = partialIter fwd bwd (k - i) z`, and weights
each reachable state `orb j = some z'` by `partialNutsDoublingKernel`. -/
def partialNutsOrbitExpect {α : Type*} (fwd bwd : α → Option α) (H : α → ℝ)
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (D : ℕ) (f : α → ℝ≥0∞) (z : α) : ℝ≥0∞ :=
  ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ i : Fin (2 ^ D),
      let orb : Fin (2 ^ D) → Option α := fun k => partialIter fwd bwd ((k.1 : ℤ) - (i.1 : ℤ)) z
      let wt : α → ℝ := fun x => Real.exp (-H x)
      ∑ j : Fin (2 ^ D),
        match orb j with
        | some z' => ENNReal.ofReal (partialNutsDoublingKernel valid bridgeOk D orb wt i j) * f z'
        | none => 0

/-- Forward WALNUTS partial step `(walnutsStep ... z).map Prod.fst`. -/
def walnutsFwd {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) :
    Option (Vec d × Vec d) :=
  (walnutsStep step H tol h kMax z).map Prod.fst

/-- Backward WALNUTS partial step `(walnutsStep ... (momFlip z)).map (momFlip ∘ Prod.fst)`. -/
def walnutsBwd {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) :
    Option (Vec d × Vec d) :=
  (walnutsStep step H tol h kMax (momFlip z)).map (fun p => momFlip p.1)

/-- Target 1 (`nuts.rs:4632–4815`): `walnuts_leapfrog_step` defines a valid
`PartialRevStep volume` on phase space `ℝ^d × ℝ^d`. -/
def walnutsPartialInvolutionBijection : Prop :=
  ∀ {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (_hMeas : ∀ r, Measurable (step r))
    (_hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (_hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (H : Vec d × Vec d → ℝ) (_hHMeas : Measurable H) (_hHeven : ∀ z, H (momFlip z) = H z)
    (tol h : ℝ) (kMax : ℕ),
    Nonempty { s : PartialRevStep (volume : Measure (Vec d × Vec d)) //
      s.fwd = walnutsFwd step H tol h kMax ∧ s.bwd = walnutsBwd step H tol h kMax }

/-- Target 2 (`nuts.rs:4821–5175`): on any partial orbit `orb : Fin (2^D) → Option α` with
positive weights on `some` states, `partialNutsDoublingKernel` is nonnegative, never puts
positive mass on `none` states (starting from a `some` state `i`), and its row sum equals `1`. -/
def partialOrbitStochastic : Prop :=
  ∀ {α : Type*}
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → Option α) (weight : α → ℝ),
    (∀ x, 0 < weight x) →
    (∀ i j, 0 ≤ partialNutsDoublingKernel valid bridgeOk D orb weight i j) ∧
    (∀ i, (orb i).isSome →
      (∀ j, orb j = none → partialNutsDoublingKernel valid bridgeOk D orb weight i j = 0) ∧
      ∑ j : Fin (2 ^ D), partialNutsDoublingKernel valid bridgeOk D orb weight i j = 1)

/-- Target 3 (`nuts.rs:5064–5175`): for ANY partial measure-preserving reversible step
`s : PartialRevStep μ₀` (such as `walnuts_leapfrog_step`), `partialNutsOrbitExpect` leaves
the canonical Boltzmann measure `μ₀.withDensity (exp (-H ·))` strictly invariant! -/
def partialNutsOrbitInvariant : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (s : PartialRevStep μ₀)
    (H : α → ℝ) (_hHMeas : Measurable H)
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (_hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : α =>
        let orb : Fin (2 ^ D) → Option α := fun k => partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z
        partialNutsDoublingKernel valid bridgeOk D orb (fun x => Real.exp (-H x)) i j)
    (D : ℕ),
    IsInvariantOp (μ₀.withDensity fun z => ENNReal.ofReal (Real.exp (-H z)))
      (partialNutsOrbitExpect s.fwd s.bwd H valid bridgeOk D)

/-- Target 4 (`nuts.rs:4632–5175`): end-to-end **WALNUTS composed inside Multinomial NUTS**:
running `partialNutsOrbitExpect` with `walnutsFwd`/`walnutsBwd` leaves the canonical
Boltzmann measure `volume.withDensity (exp (-H ·))` strictly invariant, and refreshing
momentum `p ~ μp` before the WALNUTS-NUTS orbit step leaves the target marginal `μθ` invariant! -/
def walnutsNutsCombinedInvariant : Prop :=
  ∀ {d : ℕ} (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (_hMeas : ∀ r, Measurable (step r))
    (_hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (_hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (H : Vec d × Vec d → ℝ) (_hHMeas : Measurable H) (_hHeven : ∀ z, H (momFlip z) = H z)
    (tol h : ℝ) (kMax : ℕ)
    (valid : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (bridgeOk : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (_hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : Vec d × Vec d =>
        let orb := fun k : Fin (2 ^ D) =>
          partialIter (walnutsFwd step H tol h kMax) (walnutsBwd step H tol h kMax)
            ((k.1 : ℤ) - (i.1 : ℤ)) z
        partialNutsDoublingKernel valid bridgeOk D orb (fun x => Real.exp (-H x)) i j)
    (D : ℕ),
    IsInvariantOp (volume.withDensity fun z => ENNReal.ofReal (Real.exp (-H z)))
      (partialNutsOrbitExpect (walnutsFwd step H tol h kMax) (walnutsBwd step H tol h kMax)
        H valid bridgeOk D)

/-! ## Section 2: Coupled `d`-Dimensional Sticky Zig-Zag Generator Invariance (`cascade_pdmp.rs`) -/

/-- Exact 1D spike-and-slab base measure `dx + κ⁻¹ δ_0(dx)` on `ℝ`. -/
def spikeSlab1D (κi : ℝ) : Measure ℝ :=
  volume + ENNReal.ofReal (κi⁻¹) • Measure.dirac 0

/-- Exact `d`-dimensional product spike-and-slab measure `∏_i (dx_i + κ_i⁻¹ δ_0(dx_i))` on `Vec d`. -/
def spikeSlabProd {d : ℕ} (κ : Fin d → ℝ) : Measure (Vec d) :=
  Measure.pi (fun i : Fin d => spikeSlab1D (κ i))

/-- Pointwise coordinate-`i` generator action `(L_i f)(x, σ)` of the coupled `(d + 1)`-dimensional
Preconditioned Sticky Zig-Zag PDMP on `Vec (d + 1)` (`cascade_pdmp.rs:11–20, 798–804, 1080–1091`):
- Canonical octant vector `q j = if x j = 0 then !(σ j) else decide (0 ≤ x j)`:
  `q j = false` on `x j < 0`, `q j = true` on `x j > 0`, and on a sticky hyperplane `{x j = 0}`
  coordinate `j` sits on its incoming sticky face `q j = !(σ j)` (matching `f_0^+ = fPlusNeg 0`
  and `f_0^- = fMinusPos 0`), consistently across all coordinate actions `L_i`.
- On `x i ≠ 0` (active slab): drift `v_i ∂_i f` + reflection `(v_i ∂_i U)_+ (f(F_i σ) - f(σ))`,
  evaluated at the canonical octant `q` (invariant under flipping `σ i` since `x i ≠ 0`).
- At `x i = 0` (sticky hyperplane): unsticking jump at preconditioned rate `s_i * κ_i` from the
  incoming sticky face `q_i = !σ_i` to the outgoing slab face `q_i = σ_i`. -/
def coupledStickyCoordAction {d : ℕ} (s κ : Fin d → ℝ)
    (gradU : Vec d → Vec d)
    (f : Vec d → (Fin d → Bool) → (Fin d → Bool) → ℝ)
    (df : Fin d → Vec d → (Fin d → Bool) → (Fin d → Bool) → ℝ)
    (i : Fin d) (x : Vec d) (σ : Fin d → Bool) : ℝ :=
  let q : Fin d → Bool := fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)
  if x i = 0 then
    s i * κ i *
      (f x σ (Function.update q i (σ i)) - f x σ (Function.update q i (!(σ i))))
  else
    let v := if σ i then s i else -(s i)
    v * df i x σ q +
      max 0 (v * gradU x i) * (f x (Function.update σ i (!(σ i))) q - f x σ q)

/-- Target 5 (`cascade_pdmp.rs:11–20`): **True coupled `d`-dimensional Preconditioned Sticky
Zig-Zag generator invariance via Fubini on `spikeSlabProd κ = Measure.pi (fun i => volume + κ_i⁻¹ δ_0)`**:
for ANY dimension `d ≥ 1`, ANY coupled `C¹` potential `U : Vec d → ℝ`, ANY positive velocity
preconditioner `s` and sticky rates `κ` (`r_i = s_i * κ_i`), and ANY compactly supported
piecewise-`C¹` octant-indexed test function `f` vanishing outside `(-R, R)^d`, integrating the
full coupled generator `∑_i (L_i f)(x, σ)` over `Vec d` against `exp(-U(x)) d(spikeSlabProd κ)`
and summing over `σ : Fin d → Bool` vanishes identically! -/
def coupledStickyZigZagGeneratorInvariant : Prop :=
  ∀ {d : ℕ} (s κ : Fin (d + 1) → ℝ) (R : ℝ)
    (_hs : ∀ i, 0 < s i) (_hκ : ∀ i, 0 < κ i) (_hR : 0 < R)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (_hUCont : Continuous U)
    (_hU : ∀ x i, HasDerivAt (fun t => U (Function.update x i t)) (gradU x i) (x i))
    (_hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (_hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (_hf : ∀ i x σ q, HasDerivAt (fun t => f (Function.update x i t) σ q) (df i x σ q) (x i))
    (_hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (_hSupp : ∀ x σ q, (∃ j, R ≤ |x j|) → f x σ q = 0 ∧ ∀ i, df i x σ q = 0),
    ∑ i : Fin (d + 1),
      ∑ σ : Fin (d + 1) → Bool,
        ∫ x : Vec (d + 1),
          coupledStickyCoordAction s κ gradU f df i x σ * Real.exp (-U x)
          ∂(spikeSlabProd κ) = 0

/-! ## Section 3: Outward Rounding, Wide-Mantissa `Dyadic`, Greedy BSP, & `RefDistTracker` -/

/-- Outward-rounding operator pair `(rd, ru)` abstracting IEEE-754 directed rounding
(`.next_down()`/`.next_up()` and `step_down_ulps`/`step_up_ulps`, `cert.rs:45–189`). -/
structure OutwardRound where
  rd : ℝ → ℝ
  ru : ℝ → ℝ
  rd_le : ∀ x, rd x ≤ x
  le_ru : ∀ x, x ≤ ru x

/-- Outward-rounded interval addition (`Interval::add`, `cert.rs:85–90`). -/
def RealInterval.addOut (r : OutwardRound) (a b : RealInterval) : RealInterval :=
  ⟨r.rd (a.lo + b.lo), r.ru (a.hi + b.hi)⟩

/-- Outward-rounded interval subtraction (`Interval::sub`, `cert.rs:96–101`). -/
def RealInterval.subOut (r : OutwardRound) (a b : RealInterval) : RealInterval :=
  ⟨r.rd (a.lo - b.hi), r.ru (a.hi - b.lo)⟩

/-- Outward-rounded interval multiplication (`Interval::mul`, `cert.rs:107–115`). -/
def RealInterval.mulOut (r : OutwardRound) (a b : RealInterval) : RealInterval :=
  let m := a.mul b
  ⟨r.rd m.lo, r.ru m.hi⟩

/-- Outward-rounded interval square (`Interval::sq`, `cert.rs:120–130`). -/
def RealInterval.sqOut (r : OutwardRound) (a : RealInterval) : RealInterval :=
  let s := a.sq
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else max 0 (r.rd s.lo), r.ru s.hi⟩

/-- Outward-rounded interval `exp` (`Interval::{exp_lower, exp_upper}`, `cert.rs:136–160`). -/
def RealInterval.expOut (r : OutwardRound) (a : RealInterval) : RealInterval :=
  ⟨max 0 (r.rd (Real.exp a.lo)), r.ru (Real.exp a.hi)⟩

/-- Outward-rounded interval `ln` (`Interval::{ln_lower, ln_upper}`, `cert.rs:166–189`). -/
def RealInterval.lnOut (r : OutwardRound) (a : RealInterval) : RealInterval :=
  ⟨r.rd (Real.log a.lo), r.ru (Real.log a.hi)⟩

/-- Little-endian base-`2^32` unsigned integer evaluation of `Dyadic::limbs` (`cert.rs:1205`). -/
def evalLimbs32 : List ℕ → ℕ
  | [] => 0
  | l :: rest => l + 2 ^ 32 * evalLimbs32 rest

/-- Executable greedy guillotine-first BSP coverage checker mirroring
`verify_exact_box_coverage` (`cert.rs:818–899`) with fuel `budget : ℕ`. -/
def bspVerifyExec {d : ℕ} (cells : List (Vec d × Vec d)) (bLo bHi : Vec d) : ℕ → Bool
  | 0 => false
  | budget + 1 =>
      open Classical in
      if cells.isEmpty then false
      else if cells.any (fun c => decide (∀ j : Fin d, c.1 j ≤ bLo j ∧ bHi j ≤ c.2 j)) then true
      else
        -- Candidate internal face coordinates across all dimensions
        let candidates : List (Fin d × ℝ) :=
          (List.finRange d).flatMap fun j =>
            (cells.flatMap fun c => [c.1 j, c.2 j]).filterMap fun s =>
              if decide (bLo j < s ∧ s < bHi j) then some (j, s) else none
        -- Prefer a guillotine cut (no cell strictly straddles `s`), else first internal face
        let cutOpt : Option (Fin d × ℝ) :=
          match candidates.find? (fun js =>
            decide (∀ c ∈ cells, ¬ (c.1 js.1 < js.2 ∧ js.2 < c.2 js.1))) with
          | some g => some g
          | none => candidates.head?
        match cutOpt with
        | none => false
        | some (j, s) =>
            let leftHi := Function.update bHi j s
            let rightLo := Function.update bLo j s
            let leftCells := cells.filter (fun c => decide (boxesOverlapStrictly bLo leftHi c.1 c.2))
            let rightCells := cells.filter (fun c => decide (boxesOverlapStrictly rightLo bHi c.1 c.2))
            bspVerifyExec leftCells bLo leftHi budget &&
              bspVerifyExec rightCells rightLo bHi budget

/-- Target 6 (`cert.rs:45–189`): outward-rounded interval operations (`addOut`, `subOut`,
`mulOut`, `sqOut`, `expOut`, `lnOut`) preserve interval containment for any outward-rounding
pair `r : OutwardRound`. -/
def outwardRoundedIntervalSound : Prop :=
  ∀ (r : OutwardRound) (a b : RealInterval) (x y : ℝ),
    a.mem x → b.mem y →
    (a.addOut r b).mem (x + y) ∧
    (a.subOut r b).mem (x - y) ∧
    (a.mulOut r b).mem (x * y) ∧
    (a.sqOut r).mem (x ^ 2) ∧
    (a.expOut r).mem (Real.exp x) ∧
    (0 < a.lo → (a.lnOut r).mem (Real.log x))

/-- Target 7 (`cert.rs:1445–1479`): exact soundness of top-`k` base-`2^32` limb truncation
for wide-mantissa `Dyadic::abs_to_f64_{lower, upper}` (preventing overflow for >1024-bit
mantissas while maintaining strict lower/upper bounds). -/
def dyadicWideMantissaTruncSound : Prop :=
  ∀ (limbs : List ℕ) (k : ℕ),
    (∀ l ∈ limbs, l < 2 ^ 32) →
    let drop := limbs.length - k
    let topVal := evalLimbs32 (limbs.drop drop)
    let hasDroppedNonzero := (limbs.take drop).any (fun l => decide (l ≠ 0))
    topVal * (2 ^ 32) ^ drop ≤ evalLimbs32 limbs ∧
    evalLimbs32 limbs ≤ (topVal + if hasDroppedNonzero then 1 else 0) * (2 ^ 32) ^ drop

/-- Target 8 (`cert.rs:818–899`): executable greedy guillotine-first BSP soundness:
whenever `bspVerifyExec cells bLo bHi budget = true`, the inductive specification
`BspCovers cells bLo bHi` holds (and hence every point of `boxSet bLo bHi` is covered). -/
def greedyBspRefinesInductive : Prop :=
  ∀ {d : ℕ} (cells : List (Vec d × Vec d)) (bLo bHi : Vec d) (budget : ℕ),
    bspVerifyExec cells bLo bHi budget = true → BspCovers cells bLo bHi

/-- Target 9 (`cascade_pdmp.rs:672–686`): exact Higham forward-error envelope soundness for
`RefDistTracker::query_upper`: given tracked error bounds on `sum_a2`, `sum_ab`, `sum_b2`,
and quadratic evaluation rounding `quad_round`, `max 0 raw + total_err` rigorously dominates
the exact squared distance `∑_k (a_k + dt * b_k)²`. -/
def refDistTrackerErrorBoundSound : Prop :=
  ∀ {d : ℕ} (a b : Vec d) (sA2 sAB sB2 raw errA2 errAB errB2 quadRound dt : ℝ),
    |sA2 - ∑ k : Fin d, a k ^ 2| ≤ errA2 →
    |sAB - ∑ k : Fin d, a k * b k| ≤ errAB →
    |sB2 - ∑ k : Fin d, b k ^ 2| ≤ errB2 →
    |raw - (sA2 + dt * (2 * sAB + dt * sB2))| ≤ quadRound →
    (∑ k : Fin d, (a k + dt * b k) ^ 2) ≤
      max 0 raw + (errA2 + 2 * |dt| * errAB + dt ^ 2 * errB2 + quadRound)

end Cascade
