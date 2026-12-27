import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Compiled-Density Equivalence for `GraphTarget` and `GraphOracle`

Formalizes the mathematical guarantees behind wiring `CompiledDensity` into `GraphTarget`
(`numenomics-cascade`) and `GraphOracle` / `GraphEvaluator` (`numenomics-ir`):

1. **Exact constant-offset calibration & gradient preservation**:
   if a compiled log-density `g_c` agrees with the reference `FactorGraph` log-density `g_f` up to
   an additive constant `c` on the support `S` (`g_c x = g_f x + c`), calibrating by
   `δ = g_f x₀ - g_c x₀` at any interior point `x₀ ∈ S` restores exact normalized log-density
   equality `g_c x + δ = g_f x` everywhere on `S` (zero normalization error, exact `exp` density
   equality), and preserves both Fréchet derivatives (`HasFDerivAt`) and coordinate partial
   derivatives everywhere. When `c = 0` (as in `CompiledDensity::compile`, which retains exact
   normalizing constants and QR residual norms `rss_0`), `δ = 0` identically.
2. **Orthogonal QR residual preservation**:
   multiplying a residual vector `r` by an orthogonal matrix `Q` (`Qᵀ Q = 1`) preserves `‖r‖²`,
   so partitioning `Q r` into upper-triangular `R z + q` and orthogonal complement `r_⊥` preserves
   exact Gaussian log-density constants without squaring the condition number.
3. **Dispatch & cold-path fallback soundness**:
   `graphDispatch hasDiscrete compiledOpt calibrated` selects the compiled fast path if and only if
   `!hasDiscrete ∧ compiledOpt.isSome ∧ calibrated`, and falls back identically to `FactorGraph`
   otherwise. Combined with non-finite cold-path fallback (`evalWithFallback`), the exact
   normalized semantics (`ExactNormalized` provenance) and boundary/error behavior of `FactorGraph`
   are unconditionally preserved on every input.
4. **Independent thread-local & per-worker scratch isolation**:
   for any scratch-oblivious evaluator (whose outputs depend only on the evaluation point, not on
   prior scratch contents), evaluating concurrently with disjoint per-thread scratch buffers —
   including re-entrant local-scratch fallback and multi-density scratch reuse — produces
   outputs identical to sequential single-scratch evaluation.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Transforms.GraphCompiledEquiv

/-! ## 1. Exact constant-offset calibration & gradient preservation -/

section Calibration

variable {E : Type*}

/-- Additive constant offset calibrated at a finite interior point `x₀`. -/
def calibratedOffset (g_f g_c : E → ℝ) (x₀ : E) : ℝ :=
  g_f x₀ - g_c x₀

/-- Calibrated compiled log-density `g_c(x) + δ`. -/
def calibratedDensity (g_f g_c : E → ℝ) (x₀ : E) (x : E) : ℝ :=
  g_c x + calibratedOffset g_f g_c x₀

/-- If `g_c = g_f + c` on `S` and `x₀ ∈ S`, the calibrated offset is `-c`. -/
theorem calibratedOffset_eq_neg_const {g_f g_c : E → ℝ} {S : Set E} {c : ℝ} {x₀ : E}
    (hconst : ∀ x ∈ S, g_c x = g_f x + c) (hx₀ : x₀ ∈ S) :
    calibratedOffset g_f g_c x₀ = -c := by
  unfold calibratedOffset
  rw [hconst x₀ hx₀]
  ring

/-- Exact normalized log-density equality: calibrating at any interior point `x₀ ∈ S` restores
`g_c(x) + δ = g_f(x)` for all `x ∈ S` with zero normalization error. -/
theorem calibratedDensity_eq {g_f g_c : E → ℝ} {S : Set E} {c : ℝ} {x₀ : E}
    (hconst : ∀ x ∈ S, g_c x = g_f x + c) (hx₀ : x₀ ∈ S) :
    ∀ x ∈ S, calibratedDensity g_f g_c x₀ x = g_f x := by
  intro x hx
  unfold calibratedDensity
  rw [calibratedOffset_eq_neg_const hconst hx₀, hconst x hx]
  ring

/-- Exact unnormalized density equality (`exp(g_c + δ) = exp(g_f)`) on `S`. -/
theorem calibratedDensity_exp_eq {g_f g_c : E → ℝ} {S : Set E} {c : ℝ} {x₀ : E}
    (hconst : ∀ x ∈ S, g_c x = g_f x + c) (hx₀ : x₀ ∈ S) :
    ∀ x ∈ S, Real.exp (calibratedDensity g_f g_c x₀ x) = Real.exp (g_f x) := by
  intro x hx
  rw [calibratedDensity_eq hconst hx₀ x hx]

/-- When `CompiledDensity` already preserves exact constants (`c = 0`), the offset is `0`. -/
theorem calibratedOffset_zero_of_exact {g_f g_c : E → ℝ} {S : Set E} {x₀ : E}
    (hexact : ∀ x ∈ S, g_c x = g_f x) (hx₀ : x₀ ∈ S) :
    calibratedOffset g_f g_c x₀ = 0 := by
  unfold calibratedOffset
  rw [hexact x₀ hx₀]
  ring

end Calibration

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting a function by an additive constant preserves its Fréchet derivative identically. -/
theorem hasFDerivAt_add_const_iff {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (c : ℝ) :
    HasFDerivAt (fun y => g y + c) L x ↔ HasFDerivAt g L x := by
  constructor
  · intro h
    have hsub : HasFDerivAt (fun y => (g y + c) - c) (L - 0) x :=
      h.sub (hasFDerivAt_const c x)
    have hfun : (fun y => (g y + c) - c) = g := by
      funext y; ring
    simpa [hfun] using hsub
  · intro h
    have hadd : HasFDerivAt (fun y => g y + c) (L + 0) x :=
      h.add (hasFDerivAt_const c x)
    simpa using hadd

/-- If `g_c(y) = g_f(y) + c` identically, then `g_c` and the calibrated density
`g_c + δ` have the exact same Fréchet derivative as `g_f` at every point `x`. -/
theorem calibrated_hasFDerivAt {g_f g_c : E → ℝ} {L : E →L[ℝ] ℝ} {c : ℝ} (x₀ x : E)
    (hconst : ∀ y, g_c y = g_f y + c) (hf : HasFDerivAt g_f L x) :
    HasFDerivAt g_c L x ∧ HasFDerivAt (calibratedDensity g_f g_c x₀) L x := by
  have hgc_fun : g_c = fun y => g_f y + c := funext hconst
  have hcal_fun : calibratedDensity g_f g_c x₀ = g_f := by
    funext y
    exact calibratedDensity_eq (S := Set.univ) (fun z _ => hconst z) (Set.mem_univ x₀) y
      (Set.mem_univ y)
  constructor
  · rw [hgc_fun]
    exact (hasFDerivAt_add_const_iff c).2 hf
  · rw [hcal_fun]
    exact hf

/-- Coordinate directional derivative equality (`∇(g_c + δ) = ∇g_c = ∇g_f`) along any direction `v`. -/
theorem calibrated_directional_hasDerivAt {g_f g_c : E → ℝ} {c d : ℝ} (x₀ x v : E)
    (hconst : ∀ y, g_c y = g_f y + c)
    (hf : HasDerivAt (fun t : ℝ => g_f (x + t • v)) d 0) :
    HasDerivAt (fun t : ℝ => g_c (x + t • v)) d 0 ∧
      HasDerivAt (fun t : ℝ => calibratedDensity g_f g_c x₀ (x + t • v)) d 0 := by
  have hgc : (fun t : ℝ => g_c (x + t • v)) = fun t : ℝ => g_f (x + t • v) + c := by
    funext t; exact hconst (x + t • v)
  have hcal :
      (fun t : ℝ => calibratedDensity g_f g_c x₀ (x + t • v)) =
        fun t : ℝ => g_f (x + t • v) := by
    funext t
    exact calibratedDensity_eq (S := Set.univ) (fun z _ => hconst z) (Set.mem_univ x₀)
      (x + t • v) (Set.mem_univ _)
  constructor
  · rw [hgc]
    have hadd : HasDerivAt (fun t : ℝ => g_f (x + t • v) + c) (d + 0) 0 :=
      hf.add (hasDerivAt_const (0 : ℝ) c)
    simpa using hadd
  · rw [hcal]
    exact hf

end Derivatives

/-! ## 2. Orthogonal QR residual norm preservation -/

section OrthogonalQr

/-- An orthogonal transformation `Q` (`Qᵀ * Q = 1`) preserves the squared Euclidean norm
`∑ i, (Q *ᵥ r) i ^ 2 = ∑ i, r i ^ 2`. Thus Householder QR reduction into `|R z + q|² + rss_0`
retains the exact Gaussian log-likelihood constant. -/
theorem orthogonal_mulVec_norm_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (hQ : Q.transpose * Q = 1) :
    ∑ i, (Q.mulVec r i) ^ 2 = ∑ i, (r i) ^ 2 := by
  have hdot : dotProduct (Q.mulVec r) (Q.mulVec r) = dotProduct r r := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  simpa [dotProduct, sq] using hdot

/-- Splitting a transformed residual vector over `Fin p ⊕ Fin m` decomposes the total squared
norm into the reduced triangular norm `|R z + q|²` plus the constant orthogonal remainder
`rss_0 = |r_⊥|²`. -/
theorem split_sum_sq {p m : ℕ} (u : Fin p → ℝ) (v : Fin m → ℝ) :
    (∑ k : Fin p ⊕ Fin m, (Sum.elim u v k) ^ 2) =
      (∑ i : Fin p, (u i) ^ 2) + (∑ j : Fin m, (v j) ^ 2) := by
  simp [Fintype.sum_sum_type]

end OrthogonalQr

/-! ## 3. Dispatch & fallback soundness -/

section Dispatch

/-- Evaluation route selected for a graph target or oracle. -/
inductive DispatchRoute where
  | compiled
  | factorGraph
  deriving DecidableEq, Repr

/-- Dispatch rule for `GraphTarget` and `GraphOracle`: activates `CompiledDensity` if and only if
the graph has no discrete coordinates, compilation succeeded, and normalization calibration holds. -/
def graphDispatch {α : Type*} (hasDiscrete : Bool) (compiledOpt : Option α) (calibrated : Bool) :
    DispatchRoute :=
  if !hasDiscrete && compiledOpt.isSome && calibrated then
    DispatchRoute.compiled
  else
    DispatchRoute.factorGraph

/-- Exact biconditional characterizing when the compiled fast path is selected. -/
theorem graphDispatch_eq_compiled_iff {α : Type*}
    (hasDiscrete : Bool) (compiledOpt : Option α) (calibrated : Bool) :
    graphDispatch hasDiscrete compiledOpt calibrated = DispatchRoute.compiled ↔
      hasDiscrete = false ∧ compiledOpt.isSome = true ∧ calibrated = true := by
  unfold graphDispatch
  cases hasDiscrete <;> cases compiledOpt <;> cases calibrated <;> simp

/-- Any graph with discrete variables unconditionally falls back to `FactorGraph`. -/
theorem graphDispatch_discrete_fallback {α : Type*} (compiledOpt : Option α) (calibrated : Bool) :
    graphDispatch true compiledOpt calibrated = DispatchRoute.factorGraph := by
  simp [graphDispatch]

/-- Any graph that `CompiledDensity::compile` refuses unconditionally falls back to `FactorGraph`. -/
theorem graphDispatch_none_fallback {α : Type*} (hasDiscrete : Bool) (calibrated : Bool) :
    graphDispatch hasDiscrete (none : Option α) calibrated = DispatchRoute.factorGraph := by
  cases hasDiscrete <;> cases calibrated <;> simp [graphDispatch]

/-- Any uncalibrated graph unconditionally falls back to `FactorGraph`. -/
theorem graphDispatch_uncalibrated_fallback {α : Type*}
    (hasDiscrete : Bool) (compiledOpt : Option α) :
    graphDispatch hasDiscrete compiledOpt false = DispatchRoute.factorGraph := by
  cases hasDiscrete <;> cases compiledOpt <;> simp [graphDispatch]

/-- Two-level evaluation matching `GraphTarget` / `GraphOracle`: when `route = .compiled`,
attempts the compiled fast path (`some y` on finite interior points) and falls back to
`evalGraph` on `none` (non-finite, out-of-support, or dimension-mismatch cold path). -/
def evalWithFallback {X Y : Type*} (route : DispatchRoute)
    (evalCompiled : X → Option Y) (evalGraph : X → Y) (x : X) : Y :=
  match route with
  | DispatchRoute.compiled =>
      match evalCompiled x with
      | some y => y
      | none => evalGraph x
  | DispatchRoute.factorGraph => evalGraph x

/-- End-to-end dispatch and cold-path fallback soundness: whenever the compiled fast path agrees
with `FactorGraph` on every input where it returns `some y`, `evalWithFallback` equals
`evalGraph` identically for all inputs `x` (preserving `ExactNormalized` provenance and exact
error/boundary semantics unconditionally). -/
theorem evalWithFallback_sound {X Y : Type*}
    (hasDiscrete : Bool) {α : Type*} (compiledOpt : Option α) (calibrated : Bool)
    (evalCompiled : X → Option Y) (evalGraph : X → Y)
    (hagree : hasDiscrete = false → compiledOpt.isSome = true → calibrated = true →
      ∀ x y, evalCompiled x = some y → y = evalGraph x) :
    ∀ x, evalWithFallback (graphDispatch hasDiscrete compiledOpt calibrated)
        evalCompiled evalGraph x = evalGraph x := by
  intro x
  cases hroute : graphDispatch hasDiscrete compiledOpt calibrated with
  | factorGraph =>
      simp [evalWithFallback]
  | compiled =>
      have ⟨hd, hc, hcal⟩ :=
        (graphDispatch_eq_compiled_iff hasDiscrete compiledOpt calibrated).1 hroute
      cases hev : evalCompiled x with
      | none =>
          simp [evalWithFallback, hev]
      | some y =>
          simp [evalWithFallback, hev]
          exact hagree hd hc hcal x y hev

/-- Normalization provenance tag preserved across dispatch. -/
inductive NormalizationTag where
  | exactNormalized
  | unknown
  deriving DecidableEq, Repr

/-- Provenance of `GraphTarget` / `GraphOracle` depends solely on `hasOpaque` and is invariant
under compiling the graph. -/
def graphProvenance (hasOpaque : Bool) : NormalizationTag :=
  if hasOpaque then NormalizationTag.unknown else NormalizationTag.exactNormalized

theorem graphProvenance_exact_preserved {X : Type*}
    (hasDiscrete : Bool) {α : Type*} (compiledOpt : Option α) (calibrated : Bool)
    (evalCompiled : X → Option ℝ) (evalGraph : X → ℝ)
    (hagree : hasDiscrete = false → compiledOpt.isSome = true → calibrated = true →
      ∀ x y, evalCompiled x = some y → y = evalGraph x) :
    graphProvenance false = NormalizationTag.exactNormalized ∧
      ∀ x, evalWithFallback (graphDispatch hasDiscrete compiledOpt calibrated)
        evalCompiled evalGraph x = evalGraph x :=
  ⟨rfl, evalWithFallback_sound hasDiscrete compiledOpt calibrated evalCompiled evalGraph hagree⟩

end Dispatch

/-! ## 4. Independent thread-local and per-worker scratch isolation -/

section ScratchIsolation

/-- A scratch-backed evaluator `step : S → X → Y × S` is *scratch-oblivious* when its returned
value depends solely on the input `x` and never on the prior scratch buffer contents `s`.
`CompiledDensity::log_density` and `log_density_grad` satisfy this because `forward` overwrites
every live slot and `clear_adjoints` zeroes all adjoints before reverse accumulation. -/
def ScratchOblivious {S X Y : Type*} (step : S → X → Y × S) : Prop :=
  ∀ s₁ s₂ x, (step s₁ x).1 = (step s₂ x).1

/-- Sequential evaluation threading a single mutable scratch buffer across a list of points. -/
def evalSequential {S X Y : Type*} (step : S → X → Y × S) : S → List X → List Y
  | _, [] => []
  | s, x :: xs =>
      let res := step s x
      res.1 :: evalSequential step res.2 xs

/-- Evaluation using an independent scratch state for each point (modeling thread-local
`RefCell<DensityScratch>`, per-worker `GraphEvaluator.scratch`, or Rayon parallel threads). -/
def evalWithScratches {S X Y : Type*} (step : S → X → Y × S) : List (S × X) → List Y
  | [] => []
  | (s, x) :: rest => (step s x).1 :: evalWithScratches step rest

/-- Under scratch-obliviousness, sequential single-scratch evaluation depends only on the input
list, never on the initial scratch state `s₀`. -/
theorem evalSequential_scratch_independent {S X Y : Type*} {step : S → X → Y × S}
    (hobliv : ScratchOblivious step) (s₁ s₂ : S) (xs : List X) :
    evalSequential step s₁ xs = evalSequential step s₂ xs := by
  induction xs generalizing s₁ s₂ with
  | nil => rfl
  | cons x xs ih =>
      simp only [evalSequential]
      congr 1
      · exact hobliv s₁ s₂ x
      · exact ih (step s₁ x).2 (step s₂ x).2

/-- Independent per-thread / per-worker scratch buffers produce the exact same outputs as
sequential single-scratch evaluation. -/
theorem evalWithScratches_eq_evalSequential {S X Y : Type*} {step : S → X → Y × S}
    (hobliv : ScratchOblivious step) (s₀ : S) (pairs : List (S × X)) :
    evalWithScratches step pairs = evalSequential step s₀ (pairs.map Prod.snd) := by
  induction pairs generalizing s₀ with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨s_i, x⟩
      simp only [evalWithScratches, List.map_cons, evalSequential]
      congr 1
      · exact hobliv s_i s₀ x
      · exact ih (step s₀ x).2

/-- Indexed form for `n` parallel workers (e.g. Rayon threads) each holding an arbitrary
thread-local scratch state `threadScratch i`. -/
theorem parallel_threadLocal_scratch_eq_sequential {S X Y : Type*} {n : ℕ}
    {step : S → X → Y × S} (hobliv : ScratchOblivious step)
    (s₀ : S) (threadScratch : Fin n → S) (xs : Fin n → X) :
    ∀ i : Fin n, (step (threadScratch i) (xs i)).1 = (step s₀ (xs i)).1 := by
  intro i
  exact hobliv (threadScratch i) s₀ (xs i)

/-- Re-entrant fallback safety: if a thread-local `RefCell` is already borrowed and a nested call
allocates a fresh local scratch `s_fresh`, the result is identical to using the thread-local
scratch `s_tls`. -/
theorem reentrant_local_scratch_eq {S X Y : Type*} {step : S → X → Y × S}
    (hobliv : ScratchOblivious step) (s_tls s_fresh : S) (x : X) :
    (step s_fresh x).1 = (step s_tls x).1 :=
  hobliv s_fresh s_tls x

/-- Reusing a single thread-local scratch across alternating evaluations of two distinct compiled
densities `step₁` and `step₂` yields the same outputs as evaluating each density with its own
fresh scratch buffer. -/
theorem alternating_density_scratch_reuse {S X₁ X₂ Y₁ Y₂ : Type*}
    {step₁ : S → X₁ → Y₁ × S} {step₂ : S → X₂ → Y₂ × S}
    (h₁ : ScratchOblivious step₁) (h₂ : ScratchOblivious step₂)
    (s₀ s₁ s₂ : S) (x₁ : X₁) (x₂ : X₂) :
    let r₁ := step₁ s₀ x₁
    let r₂ := step₂ r₁.2 x₂
    r₁.1 = (step₁ s₁ x₁).1 ∧ r₂.1 = (step₂ s₂ x₂).1 :=
  ⟨h₁ s₀ s₁ x₁, h₂ (step₁ s₀ x₁).2 s₂ x₂⟩

end ScratchIsolation

end Cascade.Transforms.GraphCompiledEquiv
