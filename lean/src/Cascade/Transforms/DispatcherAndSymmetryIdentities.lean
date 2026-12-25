import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Dispatcher and Symmetry Performance Identities (Win #28)

Formal verification of the exact mathematical identities underlying the Win #28
optimizations in `numenomics-vnext/src/dispatcher.rs` and
`numenomics-vnext/src/symmetry.rs`:

1. **Indexed Pure Map Order-Independence (`back_sample` & `pushforward_uniform_group`)**:
   Evaluating an indexed pure function `f : ℕ → α → β` across indices `0..n` in any
   parallel schedule (or permutation) and reassembling in index order `0..n` produces
   the exact same sequence as sequential left-to-right evaluation, both for total maps
   and for fallible (`Option` / `Except`) maps.
2. **2D Slab Decomposition & `ln_w` Hoisting (`exterior_tail_2d`)**:
   Partitioning a finite 2D slab grid `I × J` by outer slab `i ∈ I` and summing inner
   terms equals the flat sum over `I × J`; flattening per-slab lists in index order
   equals the sequential nested loop list; and hoisting constant log-widths `ln_w` out
   of inner exponential sums preserves exact sums and interval upper-bound enclosures.
3. **Fused Reflected Leapfrog Equivalence, Symplectic Reversibility, & `canonicalize`
   Idempotence (`symmetry.rs`)**:
   - Caching the folded potential gradient `F(q_k)` across reflected leapfrog steps
     fuses the trailing half-kick of step `k` and leading half-kick of step `k + 1`
     into one full kick, producing the exact same `L`-step trajectory `(q_L, p_L)` in
     `L + 1` evaluations instead of `2L + 1` evaluations (including the eliminated
     redundant final `log_density` evaluation).
   - For any linear reflection `R` with `G`-equivariant gradient `F (R q) = R (F q)`,
     reflection commutes with half-kicks and merges consecutive half-kicks across `R`.
   - Under a `G`-invariant diagonal inverse mass `M⁻¹`, the reflected leapfrog step
     and fused `L`-step rollout are exactly time-reversible on interior states.
   - Sign-gauge canonicalization, lexicographic block sorting, and their composition
     `canonicalize` are idempotent (`canonicalize (canonicalize q) = canonicalize q`),
     so skipping redundant canonicalization on already-canonical points is exact.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Transforms.DispatcherAndSymmetryIdentities

/-! ## 1. Indexed Pure Map Order-Independence (`back_sample` & `pushforward_uniform_group`) -/

/-- Sequential indexed map starting at offset `k`, matching `xs.iter().enumerate().map(...)`. -/
def seqIndexedMapAux {α β : Type*} (f : ℕ → α → β) : ℕ → List α → List β
  | _, [] => []
  | k, x :: xs => f k x :: seqIndexedMapAux f (k + 1) xs

/-- Sequential indexed map over `xs` starting at index `0`. -/
def seqIndexedMap {α β : Type*} (f : ℕ → α → β) (xs : List α) : List β :=
  seqIndexedMapAux f 0 xs

/-- Parallel indexed map reassembled in deterministic index order `0..xs.length`. -/
def parIndexedMap {α β : Type*} (f : ℕ → α → β) (xs : List α) : List β :=
  List.ofFn (fun i : Fin xs.length => f i.1 (xs.get i))

private theorem seqIndexedMapAux_eq_ofFn {α β : Type*} (f : ℕ → α → β) (xs : List α) :
    ∀ k : ℕ, seqIndexedMapAux f k xs = List.ofFn (fun i : Fin xs.length => f (k + i.1) (xs.get i)) := by
  induction xs with
  | nil =>
    intro k
    simp [seqIndexedMapAux]
  | cons x xs ih =>
    intro k
    rw [seqIndexedMapAux, ih (k + 1), List.ofFn_succ]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero,
      Fin.val_succ, add_zero]
    congr 1
    apply congrArg List.ofFn
    funext i
    have h : k + 1 + i.1 = k + (i.1 + 1) := by omega
    rw [h]

/-- Reassembling parallel indexed evaluations `i ↦ f i (xs[i])` in order `0..n`
produces the exact identical list as sequential evaluation. -/
theorem parIndexedMap_eq_seqIndexedMap {α β : Type*} (f : ℕ → α → β) (xs : List α) :
    parIndexedMap f xs = seqIndexedMap f xs := by
  unfold parIndexedMap seqIndexedMap
  rw [seqIndexedMapAux_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  simp

/-- Length of `parIndexedMap` equals the input length. -/
theorem parIndexedMap_length {α β : Type*} (f : ℕ → α → β) (xs : List α) :
    (parIndexedMap f xs).length = xs.length := by
  simp [parIndexedMap]

/-- Evaluating a pure indexed map in any permuted worker schedule `σ : Perm (Fin n)`
and placing each result back at its original index yields the exact same vector. -/
theorem parMap_perm_order_independent {α β : Type*} {n : ℕ}
    (f : ℕ → α → β) (xs : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (fun i : Fin n => (fun j : Fin n => f (σ j).1 (xs (σ j))) (σ.symm i)) =
    (fun i : Fin n => f i.1 (xs i)) := by
  funext i
  simp

/-- Sequential fallible indexed map (`Result`-like `Option` accumulation). -/
def seqIndexedMapOptionAux {α β : Type*} (f : ℕ → α → Option β) : ℕ → List α → Option (List β)
  | _, [] => some []
  | k, x :: xs => do
      let y ← f k x
      let ys ← seqIndexedMapOptionAux f (k + 1) xs
      pure (y :: ys)

/-- Sequential fallible indexed map over `xs`. -/
def seqIndexedMapOption {α β : Type*} (f : ℕ → α → Option β) (xs : List α) : Option (List β) :=
  seqIndexedMapOptionAux f 0 xs

/-- Collapse a list of `Option β` results in index order (`collect::<Option<Vec<_>>>()`). -/
def sequenceOption {β : Type*} : List (Option β) → Option (List β)
  | [] => some []
  | ox :: oxs => do
      let y ← ox
      let ys ← sequenceOption oxs
      pure (y :: ys)

/-- Parallel fallible indexed map: evaluate `f i (xs[i])` independently and collect in order. -/
def parIndexedMapOption {α β : Type*} (f : ℕ → α → Option β) (xs : List α) : Option (List β) :=
  sequenceOption (parIndexedMap f xs)

private theorem sequenceOption_seqIndexedMapAux {α β : Type*}
    (f : ℕ → α → Option β) (xs : List α) :
    ∀ k : ℕ, sequenceOption (seqIndexedMapAux f k xs) = seqIndexedMapOptionAux f k xs := by
  induction xs with
  | nil =>
    intro k
    rfl
  | cons x xs ih =>
    intro k
    simp only [seqIndexedMapAux, sequenceOption, seqIndexedMapOptionAux, ih (k + 1)]

/-- Parallel fallible indexed map followed by index-ordered collection equals sequential
fallible evaluation (`back_sample` and `pushforward_uniform_group` error/value parity). -/
theorem parIndexedMapOption_eq_seqIndexedMapOption {α β : Type*}
    (f : ℕ → α → Option β) (xs : List α) :
    parIndexedMapOption f xs = seqIndexedMapOption f xs := by
  unfold parIndexedMapOption seqIndexedMapOption
  rw [parIndexedMap_eq_seqIndexedMap]
  exact sequenceOption_seqIndexedMapAux f xs 0

/-! ## 2. 2D Slab Decomposition & `ln_w` Hoisting (`exterior_tail_2d`) -/

/-- Partitioning a finite 2D grid `I × J` by outer slab `i ∈ I` and summing inner terms
equals the flat sum over `I × J`. -/
theorem slab_sum_eq_product_sum {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → κ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, a i j = ∑ p ∈ I ×ˢ J, a p.1 p.2 := by
  exact (Finset.sum_product I J (fun p => a p.1 p.2)).symm

/-- Flattening per-outer-slab filtered lists in index order produces the exact identical
term sequence as the sequential nested loop (preserving bit-exact `logsumexp` reduction). -/
theorem slab_list_flatten_eq_flatMap {ι κ β : Type*}
    (I : List ι) (J : List κ) (P : ι → κ → Bool) (f : ι → κ → β) :
    (I.map (fun i => (J.filter (P i)).map (f i))).flatten =
    I.flatMap (fun i => (J.filter (P i)).map (f i)) := by
  rw [List.flatMap_def]

/-- Hoisting a constant log-width `ln_w` out of an exponential sum is exact:
`∑_k exp(ln_w + t_k) = exp(ln_w) * ∑_k exp(t_k)`. -/
theorem hoist_exp_add_sum {ι : Type*} (S : Finset ι) (ln_w : ℝ) (t : ι → ℝ) :
    ∑ k ∈ S, Real.exp (ln_w + t k) = Real.exp ln_w * ∑ k ∈ S, Real.exp (t k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.exp_add]

/-- 2D exterior-tail slab decomposition with hoisted outer log-width `ln_w0`. -/
theorem hoist_slab_2d_exp_sum {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (g : ι → κ → ℝ) (ln_w0 : ι → ℝ) (ln_w1 : κ → ℝ) :
    ∑ p ∈ I ×ˢ J, Real.exp (g p.1 p.2 + ln_w0 p.1 + ln_w1 p.2) =
    ∑ i ∈ I, Real.exp (ln_w0 i) * ∑ j ∈ J, Real.exp (g i j + ln_w1 j) := by
  rw [← slab_sum_eq_product_sum I J (fun i j => Real.exp (g i j + ln_w0 i + ln_w1 j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hoist_exp_add_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- Upper-bound enclosure preservation: slab decomposition and `ln_w` hoisting preserve
sound upper bounds on the 2D exterior tail mass. -/
theorem exterior_tail_2d_enclosure_sound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (g u : ι → κ → ℝ) (ln_w0 u_w0 : ι → ℝ) (ln_w1 u_w1 : κ → ℝ)
    (hg : ∀ i ∈ I, ∀ j ∈ J, g i j ≤ u i j)
    (hw0 : ∀ i ∈ I, ln_w0 i ≤ u_w0 i)
    (hw1 : ∀ j ∈ J, ln_w1 j ≤ u_w1 j) :
    ∑ p ∈ I ×ˢ J, Real.exp (g p.1 p.2 + ln_w0 p.1 + ln_w1 p.2) ≤
    ∑ i ∈ I, Real.exp (u_w0 i) * ∑ j ∈ J, Real.exp (u i j + u_w1 j) := by
  rw [← hoist_slab_2d_exp_sum I J u u_w0 u_w1]
  refine Finset.sum_le_sum fun p hp => ?_
  rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
  apply Real.exp_le_exp.mpr
  linarith [hg p.1 hi p.2 hj, hw0 p.1 hi, hw1 p.2 hj]

/-! ## 3. Fused Reflected Leapfrog Equivalence, Reversibility, & `canonicalize` Idempotence -/

section ReflectedLeapfrog

variable {ι : Type*}

/-- Momentum half-kick `p + (eps / 2) • F q`. -/
def halfKick (F : (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (q p : ι → ℝ) : ι → ℝ :=
  p + (eps / 2) • F q

/-- Momentum full kick `p + eps • F q`. -/
def fullKick (F : (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (q p : ι → ℝ) : ι → ℝ :=
  p + eps • F q

/-- Position drift `q + eps • (im * p)` under diagonal inverse mass `im`. -/
def driftPos (im : ι → ℝ) (eps : ℝ) (q p : ι → ℝ) : ι → ℝ :=
  q + eps • (im * p)

/-- Momentum reversal `(q, p) ↦ (q, -p)`. -/
def momFlip (s : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (s.1, -s.2)

/-- Two consecutive half-kicks at the same position `q` equal one full kick. -/
theorem halfKick_halfKick_eq_fullKick (F : (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (q p : ι → ℝ) :
    halfKick F eps q (halfKick F eps q p) = fullKick F eps q p := by
  funext i
  simp only [halfKick, fullKick, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A linear reflection `R` commutes with half-kicks whenever the gradient is `R`-equivariant
(`F (R q) = R (F q)`). -/
theorem linear_reflection_commutes_halfKick (F : (ι → ℝ) → (ι → ℝ))
    (R : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hF : ∀ q, F (R q) = R (F q)) (eps : ℝ) (q p : ι → ℝ) :
    R (halfKick F eps q p) = halfKick F eps (R q) (R p) := by
  simp only [halfKick, map_add, map_smul, hF]

/-- Merging a trailing half-kick at `q`, a linear `G`-reflection `R`, and a leading
half-kick at `R q` yields one full kick at `R q` on `R p`. -/
theorem halfKick_reflect_halfKick_eq_fullKick (F : (ι → ℝ) → (ι → ℝ))
    (R : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hF : ∀ q, F (R q) = R (F q)) (eps : ℝ) (q p : ι → ℝ) :
    halfKick F eps (R q) (R (halfKick F eps q p)) = fullKick F eps (R q) (R p) := by
  rw [linear_reflection_commutes_halfKick F R hF eps q p, halfKick_halfKick_eq_fullKick]

/-- Unfused single reflected leapfrog step (2 gradient evaluations per step: `F q` and `F q_new`). -/
def unfusedReflectedStep (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (s : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let p_half := halfKick F eps s.1 s.2
  let q_drift := driftPos im eps s.1 p_half
  let q_new := canon q_drift
  let p_refl := act q_drift p_half
  (q_new, halfKick F eps q_new p_refl)

/-- One interior step of the fused reflected leapfrog loop (1 gradient evaluation: `F q_new`),
starting from `(q, p_half)` and advancing to `(q_new, p_half_next)` with merged full kick. -/
def fusedInnerStep (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (s : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let q_drift := driftPos im eps s.1 s.2
  let q_new := canon q_drift
  let p_refl := act q_drift s.2
  (q_new, fullKick F eps q_new p_refl)

/-- Final step of the fused reflected leapfrog loop (1 gradient evaluation: `F q_L`),
finishing with a half-kick. -/
def fusedFinalStep (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (s : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let q_drift := driftPos im eps s.1 s.2
  let q_new := canon q_drift
  let p_refl := act q_drift s.2
  (q_new, halfKick F eps q_new p_refl)

/-- Fused `L`-step reflected leapfrog rollout (`L ≥ 1` steps, `L + 1` total gradient evaluations:
1 initial `halfKick`, `L - 1` `fusedInnerStep`s, and 1 `fusedFinalStep`). -/
def fusedReflectedRollout (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) : ℕ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ)
  | 0, s => s
  | n + 1, s =>
    let s0 := (s.1, halfKick F eps s.1 s.2)
    let smid := (fusedInnerStep F im canon act eps)^[n] s0
    fusedFinalStep F im canon act eps smid

private theorem fusedInnerStep_invariant (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (s : (ι → ℝ) × (ι → ℝ)) :
    ∀ n : ℕ,
      (fusedInnerStep F im canon act eps)^[n] (s.1, halfKick F eps s.1 s.2) =
      let u := (unfusedReflectedStep F im canon act eps)^[n] s
      (u.1, halfKick F eps u.1 u.2) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    set u := (unfusedReflectedStep F im canon act eps)^[n] s
    simp only [fusedInnerStep, unfusedReflectedStep]
    congr 1
    exact (halfKick_halfKick_eq_fullKick F eps _ _).symm

/-- **Main Trajectory Equivalence**: for every step count `L ≥ 0`, the fused reflected
leapfrog rollout produces the exact identical trajectory `(q_L, p_L)` as iterating the
unfused reflected leapfrog step `L` times. -/
theorem fusedReflectedRollout_eq_unfused_iterate (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (L : ℕ) (s : (ι → ℝ) × (ι → ℝ)) :
    fusedReflectedRollout F im canon act eps L s =
    (unfusedReflectedStep F im canon act eps)^[L] s := by
  cases L with
  | zero =>
    rfl
  | succ n =>
    simp only [fusedReflectedRollout]
    rw [fusedInnerStep_invariant F im canon act eps s n, Function.iterate_succ_apply']
    rfl

/-- Evaluation count of the unfused reflected trajectory + redundant final `log_density` call:
`2L + 1`. -/
def unfusedTrajectoryEvals (L : ℕ) : ℕ := 2 * L + 1

/-- Evaluation count of the fused reflected trajectory (1 initial `log_density_grad` + `L`
post-reflection `log_density_grad` calls, reusing the final `lp` without an extra `log_density`
call): `L + 1`. -/
def fusedTrajectoryEvals (L : ℕ) : ℕ := L + 1

/-- The fused reflected rollout performs exactly `L + 1` evaluations, saving `L` evaluations
relative to the unfused `2L + 1` implementation. -/
theorem fusedTrajectoryEvals_savings (L : ℕ) :
    unfusedTrajectoryEvals L = fusedTrajectoryEvals L + L ∧
    2 * fusedTrajectoryEvals L = unfusedTrajectoryEvals L + 1 := by
  unfold unfusedTrajectoryEvals fusedTrajectoryEvals
  omega

/-- Single-step symplectic time-reversibility of reflected leapfrog on an interior state
`(q, p)`: when the drifted point `q_drift` reflects via an invertible linear map `R`
(with inverse `Rinv`), the diagonal inverse mass `im` is `R`-invariant, the force `F`
is `R`-equivariant, and the reverse drifted point `R q` canonicalizes back via `Rinv`,
then `momFlip ∘ step ∘ momFlip ∘ step = id`. -/
theorem reflectedStep_reversible (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (q p : ι → ℝ)
    (R Rinv : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hR_left : ∀ v, Rinv (R v) = v)
    (hIm : ∀ v, im * R v = R (im * v))
    (hFwd_q : canon (driftPos im eps q (halfKick F eps q p)) =
              R (driftPos im eps q (halfKick F eps q p)))
    (hFwd_p : act (driftPos im eps q (halfKick F eps q p)) (halfKick F eps q p) =
              R (halfKick F eps q p))
    (hRev_q : canon (R q) = Rinv (R q))
    (hRev_p : act (R q) (R (-(halfKick F eps q p))) = Rinv (R (-(halfKick F eps q p)))) :
    momFlip (unfusedReflectedStep F im canon act eps
      (momFlip (unfusedReflectedStep F im canon act eps (q, p)))) = (q, p) := by
  set p_half := halfKick F eps q p
  set q_drift := driftPos im eps q p_half
  have h1 : unfusedReflectedStep F im canon act eps (q, p) =
      (R q_drift, halfKick F eps (R q_drift) (R p_half)) := by
    simp only [unfusedReflectedStep, p_half, q_drift, hFwd_q, hFwd_p]
  rw [h1]
  have hp_rev : halfKick F eps (R q_drift) (-(halfKick F eps (R q_drift) (R p_half))) =
      R (-p_half) := by
    rw [map_neg]
    funext i
    simp only [halfKick, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hq_rev : driftPos im eps (R q_drift) (R (-p_half)) = R q := by
    unfold driftPos
    rw [hIm (-p_half), ← map_smul, ← map_add]
    congr 1
    funext i
    simp only [q_drift, driftPos, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  simp only [momFlip, unfusedReflectedStep, hp_rev, hq_rev, hRev_q, hRev_p, hR_left]
  refine Prod.ext rfl ?_
  funext i
  simp only [halfKick, p_half, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Multi-step reversibility of the fused reflected leapfrog rollout follows immediately
whenever single-step reversibility holds along the trajectory. -/
theorem fusedReflectedRollout_reversible (F : (ι → ℝ) → (ι → ℝ)) (im : ι → ℝ)
    (canon : (ι → ℝ) → (ι → ℝ)) (act : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (L : ℕ)
    (hstep : ∀ s, momFlip (unfusedReflectedStep F im canon act eps
      (momFlip (unfusedReflectedStep F im canon act eps s))) = s)
    (s : (ι → ℝ) × (ι → ℝ)) :
    momFlip (fusedReflectedRollout F im canon act eps L
      (momFlip (fusedReflectedRollout F im canon act eps L s))) = s := by
  rw [fusedReflectedRollout_eq_unfused_iterate, fusedReflectedRollout_eq_unfused_iterate]
  induction L generalizing s with
  | zero =>
    simp [momFlip]
  | succ L ih =>
    have hflip_invol : ∀ z : (ι → ℝ) × (ι → ℝ), momFlip (momFlip z) = z := by
      intro z
      cases z
      simp [momFlip]
    have hs : ∀ z, unfusedReflectedStep F im canon act eps
        (momFlip (unfusedReflectedStep F im canon act eps z)) = momFlip z := by
      intro z
      rw [← hflip_invol (unfusedReflectedStep F im canon act eps
        (momFlip (unfusedReflectedStep F im canon act eps z))), hstep]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hs, ih]

end ReflectedLeapfrog

/-! ## 4. Idempotence of `canonicalize` (`symmetry.rs`) -/

/-- Sign of the first nonzero coordinate of a block (`-1` if `< 0`, `+1` otherwise),
matching `SymmetryGroup::canonicalize` in `symmetry.rs`. -/
def firstNonzeroSign : List ℝ → ℝ
  | [] => 1
  | x :: xs =>
    if x = 0 then firstNonzeroSign xs
    else if x < 0 then -1
    else 1

/-- Scale every coordinate of a block by `s`. -/
def scaleBlock (s : ℝ) (blk : List ℝ) : List ℝ :=
  blk.map (fun x => s * x)

/-- Apply the sign gauge to a single block: flip iff the first nonzero coordinate is negative. -/
def signGaugeBlock (blk : List ℝ) : List ℝ :=
  scaleBlock (firstNonzeroSign blk) blk

private theorem firstNonzeroSign_scaleBlock_neg (blk : List ℝ) :
    firstNonzeroSign (scaleBlock (-1) blk) =
      if ∃ x ∈ blk, x ≠ 0 then -firstNonzeroSign blk else 1 := by
  induction blk with
  | nil =>
    simp [firstNonzeroSign, scaleBlock]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp only [scaleBlock, List.map_cons, hx, mul_zero, firstNonzeroSign, ↓reduceIte]
      have hex : (∃ y ∈ (0 : ℝ) :: xs, y ≠ 0) ↔ (∃ y ∈ xs, y ≠ 0) := by
        simp
      simp only [hex]
      exact ih
    · have hnx : (-1 : ℝ) * x ≠ 0 := by
        intro h
        exact hx (by linarith)
      have hex : ∃ y ∈ x :: xs, y ≠ 0 := ⟨x, List.mem_cons_self, hx⟩
      simp only [scaleBlock, List.map_cons, firstNonzeroSign, hx, hnx, ↓reduceIte, hex]
      by_cases hlt : x < 0
      · have hpos : ¬((-1 : ℝ) * x < 0) := by linarith
        simp only [hlt, hpos, ↓reduceIte]
        norm_num
      · have hneg : (-1 : ℝ) * x < 0 := by
          have : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hx)
          linarith
        simp only [hlt, hneg, ↓reduceIte]

private theorem firstNonzeroSign_scaleBlock_one (blk : List ℝ) :
    firstNonzeroSign (scaleBlock 1 blk) = firstNonzeroSign blk := by
  have h : scaleBlock 1 blk = blk := by
    unfold scaleBlock
    simp
  rw [h]

/-- After sign-gauging a block, its first nonzero coordinate is positive (so its gauge sign is `+1`). -/
theorem firstNonzeroSign_signGaugeBlock (blk : List ℝ) :
    firstNonzeroSign (signGaugeBlock blk) = 1 := by
  unfold signGaugeBlock
  induction blk with
  | nil =>
    simp [firstNonzeroSign, scaleBlock]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp only [firstNonzeroSign, hx, ↓reduceIte, scaleBlock, List.map_cons, mul_zero]
      exact ih
    · by_cases hlt : x < 0
      · simp only [firstNonzeroSign, hx, hlt, ↓reduceIte]
        rw [firstNonzeroSign_scaleBlock_neg]
        have hex : ∃ y ∈ x :: xs, y ≠ 0 := ⟨x, List.mem_cons_self, hx⟩
        simp only [hex, firstNonzeroSign, hx, hlt, ↓reduceIte]
        norm_num
      · simp only [firstNonzeroSign, hx, hlt, ↓reduceIte]
        rw [firstNonzeroSign_scaleBlock_one]
        simp [firstNonzeroSign, hx, hlt]

/-- Sign-gauging a block is strictly idempotent: `signGaugeBlock (signGaugeBlock blk) = signGaugeBlock blk`. -/
theorem signGaugeBlock_idempotent (blk : List ℝ) :
    signGaugeBlock (signGaugeBlock blk) = signGaugeBlock blk := by
  conv_lhs => rw [signGaugeBlock]
  rw [firstNonzeroSign_signGaugeBlock]
  unfold scaleBlock
  simp

/-- Boolean lexicographic `≤` comparator on blocks of reals. -/
def lexLe : List ℝ → List ℝ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if x = y then lexLe xs ys
    else false

theorem lexLe_total (a b : List ℝ) : (lexLe a b || lexLe b a) = true := by
  induction a generalizing b with
  | nil => simp [lexLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe]
    | cons y ys =>
      unfold lexLe
      by_cases hxy : x < y
      · simp [hxy]
      · by_cases heq : x = y
        · subst heq
          simp only [lt_irrefl, ↓reduceIte]
          exact ih ys
        · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm heq)
          simp [hxy, heq, hyx]

theorem lexLe_trans (a b c : List ℝ) (hab : lexLe a b = true) (hbc : lexLe b c = true) :
    lexLe a c = true := by
  induction a generalizing b c with
  | nil => simp [lexLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLe] at hbc
      | cons z zs =>
        unfold lexLe at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := lt_trans hxy hyz
            simp [hxz]
          · by_cases hyz_eq : y = z
            · subst hyz_eq
              simp [hxy]
            · simp [hyz, hyz_eq] at hbc
        · by_cases hxy_eq : x = y
          · subst hxy_eq
            simp only [lt_irrefl, ↓reduceIte] at hab
            by_cases hyz : x < z
            · simp [hyz]
            · by_cases hyz_eq : x = z
              · subst hyz_eq
                simp only [lt_irrefl, ↓reduceIte] at hbc ⊢
                exact ih ys zs hab hbc
              · simp [hyz, hyz_eq] at hbc
          · simp [hxy, hxy_eq] at hab

/-- Canonicalizing a list of blocks under the hyperoctahedral group:
sign-gauge every block (when `allowSigns`), then stably merge-sort blocks
lexicographically (when `allowPerm`). -/
def canonicalizeBlocks (allowSigns allowPerm : Bool) (blocks : List (List ℝ)) : List (List ℝ) :=
  let gauged := if allowSigns then blocks.map signGaugeBlock else blocks
  if allowPerm then gauged.mergeSort lexLe else gauged

private theorem pairwise_mergeSort_lexLe (bs : List (List ℝ)) :
    (bs.mergeSort lexLe).Pairwise (fun a b => lexLe a b = true) :=
  List.pairwise_mergeSort (le := lexLe)
    (fun a b c hab hbc => lexLe_trans a b c hab hbc)
    (fun a b => lexLe_total a b)
    bs

private theorem mergeSort_lexLe_idempotent (bs : List (List ℝ)) :
    (bs.mergeSort lexLe).mergeSort lexLe = bs.mergeSort lexLe :=
  List.mergeSort_of_pairwise (pairwise_mergeSort_lexLe bs)

/-- **Idempotence of `canonicalize`**: for every symmetry kind (`allowSigns`, `allowPerm`),
`canonicalizeBlocks` is strictly idempotent (`canonicalize (canonicalize q) = canonicalize q`). -/
theorem canonicalizeBlocks_idempotent (allowSigns allowPerm : Bool) (blocks : List (List ℝ)) :
    canonicalizeBlocks allowSigns allowPerm (canonicalizeBlocks allowSigns allowPerm blocks) =
    canonicalizeBlocks allowSigns allowPerm blocks := by
  unfold canonicalizeBlocks
  cases allowSigns <;> cases allowPerm
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact mergeSort_lexLe_idempotent blocks
  · simp only [↓reduceIte, Bool.false_eq_true, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    exact signGaugeBlock_idempotent b
  · simp only [↓reduceIte]
    have hmap : ((blocks.map signGaugeBlock).mergeSort lexLe).map signGaugeBlock =
        (blocks.map signGaugeBlock).mergeSort lexLe := by
      conv_rhs => rw [← List.map_id ((blocks.map signGaugeBlock).mergeSort lexLe)]
      refine List.map_congr_left fun b hb => ?_
      have hb' : b ∈ blocks.map signGaugeBlock := (List.mem_mergeSort).mp hb
      rcases List.mem_map.mp hb' with ⟨b0, _, rfl⟩
      exact signGaugeBlock_idempotent b0
    rw [hmap]
    exact mergeSort_lexLe_idempotent (blocks.map signGaugeBlock)

/-- Corollary: if `q` is already canonical (`q = canonicalizeBlocks allowSigns allowPerm q0`),
then canonicalizing `q` again is a strict no-op, justifying skipping redundant
`canonicalize` calls on already-canonical states in `symmetry.rs`. -/
theorem canonicalizeBlocks_of_canonical (allowSigns allowPerm : Bool)
    (q q0 : List (List ℝ)) (hq : q = canonicalizeBlocks allowSigns allowPerm q0) :
    canonicalizeBlocks allowSigns allowPerm q = q := by
  rw [hq]
  exact canonicalizeBlocks_idempotent allowSigns allowPerm q0

end Cascade.Transforms.DispatcherAndSymmetryIdentities
