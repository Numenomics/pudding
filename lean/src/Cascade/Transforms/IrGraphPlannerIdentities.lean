import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# IR Lifting, Stage-0 Planner, and Star-Coloring Combinatorial Identities

Formal foundations for the `numenomics-ir` lifting, Stage-0 Gaussian/discrete planner,
and Hessian star-coloring optimizations:

1. **Distance-2 / CPR closed-neighborhood coloring equivalence** (`model_graph.rs`):
   For a symmetric irreflexive adjacency list `adj`, no distance-1 or distance-2 neighbors
   share a color if and only if every closed neighborhood `r :: adj r` has pairwise
   distinct colors (equivalently, `((r :: adj r).map c).Nodup`).
2. **Affine restriction lemma** (`model_graph.rs` joint-affine fast path):
   If `f(x) = c₀ + ∑_{i ∈ S} aᵢ xᵢ`, then for any subset `W ⊆ S`, `f` splits into a
   `W`-free offset `c₀ + ∑_{i ∈ S \ W} aᵢ xᵢ` plus the identical linear form
   `∑_{i ∈ W} aᵢ xᵢ` over `W`.
3. **Adjacency-index component gathering & monotone worklist fixpoint soundness**
   (`planner.rs`):
   - Gathering factors touching a coordinate component via the inverted index
     `factors_of_coord` equals scanning all factors for scope intersection.
   - Any monotone pruning sequence (in particular, a dirty-factor worklist) that stops at
     a fixpoint converges to the exact same greatest fixpoint as full-sweep elimination.
   - The dirty-factor worklist invariant preserves factor validity outside the worklist.
4. **Star-coloring multiplicity equivalence** (`graph/structure.rs`):
   For a duplicate-free neighbor list `L` and vertex `u ∈ L`, there exists another
   vertex `w ∈ L` with `w ≠ u` and `c w = c u` if and only if `L.countP (c · == c u) ≥ 2`.
   This justifies both the interior (`adj v`) and endpoint (`adj x`) `O(1)` multiplicity
   checks in greedy star coloring.
-/

open scoped BigOperators

namespace Cascade.Transforms.IrGraphPlannerIdentities

/-! ## 1. Distance-2 / CPR Closed-Neighborhood Coloring Equivalence -/

/-- For a symmetric graph whose closed neighborhoods `r :: adj r` are duplicate-free,
a coloring separates every distance-1 and distance-2 pair if and only if every closed
neighborhood `r :: adj r` has pairwise distinct colors. -/
theorem cpr_dist2_iff_closed_nbhd_pairwise {V : Type*}
    (adj : V → List V) (c : V → ℕ)
    (hsymm : ∀ a b, b ∈ adj a ↔ a ∈ adj b)
    (hnodup : ∀ r, (r :: adj r).Nodup) :
    (∀ a b, a ≠ b → (b ∈ adj a ∨ ∃ r, r ∈ adj a ∧ r ∈ adj b) → c a ≠ c b) ↔
    (∀ r, List.Pairwise (fun x y => c x ≠ c y) (r :: adj r)) := by
  constructor
  · intro hdist2 r
    have hnd := hnodup r
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hne : r ≠ x := fun h => hnd.1 (h ▸ hx)
      exact hdist2 r x hne (Or.inl hx)
    · exact hnd.2.imp_of_mem fun {a} {b} ha hb hne =>
        hdist2 a b hne (Or.inr ⟨r, (hsymm r a).mp ha, (hsymm r b).mp hb⟩)
  · intro hpair a b hne hreach
    rcases hreach with hab | ⟨r, hra, hrb⟩
    · have h := List.pairwise_cons.mp (hpair a)
      exact h.1 b hab
    · have har : a ∈ adj r := (hsymm a r).mp hra
      have hbr : b ∈ adj r := (hsymm b r).mp hrb
      have hadj : List.Pairwise (fun x y => c x ≠ c y) (adj r) :=
        (List.pairwise_cons.mp (hpair r)).2
      have : Std.Symm (fun x y => c x ≠ c y) := ⟨fun _ _ h => h.symm⟩
      exact hadj.forall har hbr hne

/-- Equivalent formulation in terms of duplicate-free color lists per closed neighborhood
`((r :: adj r).map c).Nodup`, directly matching an `O(V + E)` stamp-array uniqueness check. -/
theorem cpr_dist2_iff_closed_nbhd_nodup {V : Type*}
    (adj : V → List V) (c : V → ℕ)
    (hsymm : ∀ a b, b ∈ adj a ↔ a ∈ adj b)
    (hnodup : ∀ r, (r :: adj r).Nodup) :
    (∀ a b, a ≠ b → (b ∈ adj a ∨ ∃ r, r ∈ adj a ∧ r ∈ adj b) → c a ≠ c b) ↔
    (∀ r, ((r :: adj r).map c).Nodup) := by
  rw [cpr_dist2_iff_closed_nbhd_pairwise adj c hsymm hnodup]
  refine forall_congr' fun r => ?_
  simp only [List.Nodup, List.pairwise_map]

/-! ## 2. Affine Restriction Lemma -/

/-- Any affine form `c₀ + ∑_{i ∈ S} aᵢ xᵢ` splits over a subset `W ⊆ S` into the
complement offset `c₀ + ∑_{i ∈ S \ W} aᵢ xᵢ` plus the identical linear combination
`∑_{i ∈ W} aᵢ xᵢ`. -/
theorem affine_restriction_split {ι : Type*} [DecidableEq ι]
    (S W : Finset ι) (hW : W ⊆ S) (c₀ : ℝ) (a x : ι → ℝ) :
    c₀ + ∑ i ∈ S, a i * x i =
      (c₀ + ∑ i ∈ S \ W, a i * x i) + ∑ i ∈ W, a i * x i := by
  rw [← Finset.sum_sdiff hW]
  ring

/-- The complement offset `c₀ + ∑_{i ∈ S \ W} aᵢ xᵢ` depends only on coordinates outside `W`
(it is `W`-free). -/
theorem affine_restriction_offset_w_free {ι : Type*} [DecidableEq ι]
    (S W : Finset ι) (c₀ : ℝ) (a x y : ι → ℝ)
    (hxy : ∀ i, i ∉ W → x i = y i) :
    c₀ + ∑ i ∈ S \ W, a i * x i = c₀ + ∑ i ∈ S \ W, a i * y i := by
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hxy i (Finset.mem_sdiff.mp hi).2]

/-- Varying only coordinates in `W ⊆ S` changes `c₀ + ∑_{i ∈ S} aᵢ xᵢ` by
`∑_{i ∈ W} aᵢ (xᵢ - yᵢ)`, certifying that the `W`-coefficients are identical to `{aᵢ : i ∈ W}`. -/
theorem affine_restriction_diff {ι : Type*} [DecidableEq ι]
    (S W : Finset ι) (hW : W ⊆ S) (c₀ : ℝ) (a x y : ι → ℝ)
    (hxy : ∀ i, i ∉ W → x i = y i) :
    (c₀ + ∑ i ∈ S, a i * x i) - (c₀ + ∑ i ∈ S, a i * y i) =
      ∑ i ∈ W, a i * (x i - y i) := by
  rw [affine_restriction_split S W hW c₀ a x,
    affine_restriction_split S W hW c₀ a y,
    affine_restriction_offset_w_free S W c₀ a x y hxy]
  have hsub :
      (∑ i ∈ W, a i * x i) - (∑ i ∈ W, a i * y i) = ∑ i ∈ W, a i * (x i - y i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-! ## 3. Adjacency-Index Component Gathering & Monotone Worklist Fixpoint Soundness -/

/-- Set-level adjacency-index component gathering: scanning all factors whose scope meets
`comp` yields the exact union `⋃ c ∈ comp, factors_of_coord c`. -/
theorem comp_factors_eq_biUnion {C F : Type*}
    (scope : F → Set C) (factors_of_coord : C → Set F)
    (hidx : ∀ c f, f ∈ factors_of_coord c ↔ c ∈ scope f)
    (comp : Set C) :
    {f | ∃ c ∈ comp, c ∈ scope f} = ⋃ c ∈ comp, factors_of_coord c := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hidx]

/-- Finite-set adjacency-index component gathering: filtering `all_factors` for scope
intersection with `comp` equals `comp.biUnion factors_of_coord`. -/
theorem comp_factors_finset_eq_biUnion {C F : Type*} [DecidableEq C] [DecidableEq F]
    (all_factors : Finset F) (scope : F → Finset C) (factors_of_coord : C → Finset F)
    (hidx : ∀ c f, f ∈ factors_of_coord c ↔ f ∈ all_factors ∧ c ∈ scope f)
    (comp : Finset C) :
    all_factors.filter (fun f => ∃ c ∈ comp, c ∈ scope f) =
      comp.biUnion factors_of_coord := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_biUnion, hidx]
  constructor
  · rintro ⟨hf, c, hc, hcf⟩
    exact ⟨c, hc, hf, hcf⟩
  · rintro ⟨c, hc, hf, hcf⟩
    exact ⟨hf, c, hc, hcf⟩

/-- One full-sweep pruning pass keeping coordinates satisfying `keep S`. -/
def sweepStep {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (S : Finset C) : Finset C :=
  S.filter (fun c => keep S c = true)

lemma sweepStep_subset {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (S : Finset C) :
    sweepStep keep S ⊆ S :=
  Finset.filter_subset _ _

lemma sweepStep_mono {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool)
    (hmono : ∀ ⦃S T : Finset C⦄, S ⊆ T → ∀ c, keep S c = true → keep T c = true)
    ⦃S T : Finset C⦄ (hST : S ⊆ T) :
    sweepStep keep S ⊆ sweepStep keep T := by
  intro c hc
  rw [sweepStep, Finset.mem_filter] at hc ⊢
  exact ⟨hST hc.1, hmono hST c hc.2⟩

lemma sweepStep_iterate_subset {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (S : Finset C) :
    ∀ k, (sweepStep keep)^[k] S ⊆ S
  | 0 => Finset.Subset.rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (sweepStep_subset keep _).trans (sweepStep_iterate_subset keep S k)

lemma sweepStep_iterate_mono {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool)
    (hmono : ∀ ⦃S T : Finset C⦄, S ⊆ T → ∀ c, keep S c = true → keep T c = true) :
    ∀ k ⦃S T : Finset C⦄, S ⊆ T → (sweepStep keep)^[k] S ⊆ (sweepStep keep)^[k] T
  | 0, _, _, hST => hST
  | k + 1, _, _, hST => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sweepStep_mono keep hmono (sweepStep_iterate_mono keep hmono k hST)

lemma sweepStep_iterate_fixpoint_of_eq {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (S : Finset C) (k : ℕ)
    (heq : (sweepStep keep)^[k + 1] S = (sweepStep keep)^[k] S) :
    ∀ m, (sweepStep keep)^[k + m] S = (sweepStep keep)^[k] S
  | 0 => rfl
  | m + 1 => by
      calc (sweepStep keep)^[k + (m + 1)] S
          = sweepStep keep ((sweepStep keep)^[k + m] S) := by
              rw [← Nat.add_assoc, Function.iterate_succ_apply']
        _ = sweepStep keep ((sweepStep keep)^[k] S) := by
              rw [sweepStep_iterate_fixpoint_of_eq keep S k heq m]
        _ = (sweepStep keep)^[k + 1] S := (Function.iterate_succ_apply' _ _ _).symm
        _ = (sweepStep keep)^[k] S := heq

/-- Full-sweep elimination on a finite set `S₀` stabilizes within at most `S₀.card` sweeps
at an exact fixpoint `F = (sweepStep keep)^[S₀.card] S₀`. -/
theorem full_sweep_reaches_fixpoint {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (S₀ : Finset C) :
    sweepStep keep ((sweepStep keep)^[S₀.card] S₀) = (sweepStep keep)^[S₀.card] S₀ := by
  by_contra hne
  have hlt : ∀ k ≤ S₀.card, ((sweepStep keep)^[k + 1] S₀).card < ((sweepStep keep)^[k] S₀).card := by
    intro k hk
    have hsub : (sweepStep keep)^[k + 1] S₀ ⊆ (sweepStep keep)^[k] S₀ := by
      rw [Function.iterate_succ_apply']
      exact sweepStep_subset keep _
    have hne_k : (sweepStep keep)^[k + 1] S₀ ≠ (sweepStep keep)^[k] S₀ := by
      intro heq
      have hfix := sweepStep_iterate_fixpoint_of_eq keep S₀ k heq (S₀.card - k)
      rw [Nat.add_sub_cancel' hk] at hfix
      have hfix1 := sweepStep_iterate_fixpoint_of_eq keep S₀ k heq (S₀.card - k + 1)
      have hidx : k + (S₀.card - k + 1) = S₀.card + 1 := by omega
      rw [hidx, Function.iterate_succ_apply'] at hfix1
      exact hne (hfix1.trans hfix.symm)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_k⟩)
  have hbound : ∀ k ≤ S₀.card + 1, ((sweepStep keep)^[k] S₀).card + k ≤ S₀.card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ S₀.card := by omega
      have h1 := ih (by omega)
      have h2 := hlt k hk_le
      omega
  have hcontra := hbound (S₀.card + 1) (le_refl _)
  omega

/-- A monotone worklist step drops only coordinates whose predicate `keep T` is already
false (allowing arbitrary subset/worklist scheduling rather than a full sweep). -/
def ValidWorklistStep {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool) (T T' : Finset C) : Prop :=
  T' ⊆ T ∧ ∀ c ∈ T, keep T c = true → c ∈ T'

/-- Any valid worklist pruning trace `T 0, ..., T n` starting at `S₀` preserves the
full-sweep fixpoint as a subset at every step, and upon reaching a fixpoint `sweepStep keep (T n) = T n`
equals the exact full-sweep fixpoint `(sweepStep keep)^[S₀.card] S₀`. -/
theorem worklist_fixpoint_eq_full_sweep {C : Type*} [DecidableEq C]
    (keep : Finset C → C → Bool)
    (hmono : ∀ ⦃S T : Finset C⦄, S ⊆ T → ∀ c, keep S c = true → keep T c = true)
    (S₀ : Finset C) (n : ℕ) (T : ℕ → Finset C)
    (hinit : T 0 = S₀)
    (hsteps : ∀ i < n, ValidWorklistStep keep (T i) (T (i + 1)))
    (hdone : sweepStep keep (T n) = T n) :
    T n = (sweepStep keep)^[S₀.card] S₀ := by
  set F := (sweepStep keep)^[S₀.card] S₀
  have hF_fix : sweepStep keep F = F := full_sweep_reaches_fixpoint keep S₀
  have hF_sub : ∀ i ≤ n, F ⊆ T i := by
    intro i hi
    induction i with
    | zero =>
      rw [hinit]
      exact sweepStep_iterate_subset keep S₀ S₀.card
    | succ i ih =>
      have hprev : F ⊆ T i := ih (by omega)
      have hstep := hsteps i (by omega)
      intro c hc
      have hkcF : keep F c = true := by
        have hc' : c ∈ sweepStep keep F := hF_fix.symm ▸ hc
        exact (Finset.mem_filter.mp hc').2
      exact hstep.2 c (hprev hc) (hmono hprev c hkcF)
  have hT_sub_S0 : ∀ i ≤ n, T i ⊆ S₀ := by
    intro i hi
    induction i with
    | zero => rw [hinit]
    | succ i ih => exact (hsteps i (by omega)).1.trans (ih (by omega))
  have hTn_iter : ∀ k, (sweepStep keep)^[k] (T n) = T n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hdone]
  have hTn_sub_F : T n ⊆ F := by
    have h := sweepStep_iterate_mono keep hmono S₀.card (hT_sub_S0 n (le_refl n))
    simpa only [hTn_iter] using h
  exact Finset.Subset.antisymm hTn_sub_F (hF_sub n (le_refl n))

/-- Dirty-factor worklist invariant: if a factor's validity depends only on the active
candidate coordinates inside its scope, then dropping a set `D` of coordinates preserves
validity for every factor outside `⋃ c ∈ D, factors_of_coord c`. -/
theorem worklist_dirty_invariant {C F : Type*} [DecidableEq C] [DecidableEq F]
    (scope : F → Finset C) (factors_of_coord : C → Finset F)
    (hidx : ∀ c f, f ∈ factors_of_coord c ↔ c ∈ scope f)
    (valid : Finset C → F → Prop)
    (hlocal : ∀ S T f, (scope f ∩ S = scope f ∩ T) → (valid S f ↔ valid T f))
    (S D : Finset C) (Q : Finset F)
    (hinv : ∀ f, f ∉ Q → valid S f) :
    ∀ f, f ∉ (Q ∪ D.biUnion factors_of_coord) → valid (S \ D) f := by
  intro f hf
  rw [Finset.mem_union, not_or] at hf
  have hf_not_dirty : ∀ c ∈ D, c ∉ scope f := by
    intro c hc hcf
    apply hf.2
    rw [Finset.mem_biUnion]
    exact ⟨c, hc, (hidx c f).mpr hcf⟩
  have hinter : scope f ∩ S = scope f ∩ (S \ D) := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hcf, hcS⟩
      exact ⟨hcf, hcS, fun hcD => hf_not_dirty c hcD hcf⟩
    · rintro ⟨hcf, hcS, _⟩
      exact ⟨hcf, hcS⟩
  exact (hlocal S (S \ D) f hinter).mp (hinv f hf.1)

/-! ## 4. Star Coloring Multiplicity Equivalence -/

/-- For a duplicate-free list `L` and a member `u ∈ L`, there exists another element
`w ∈ L` (`w ≠ u`) with the same color `c w = c u` if and only if at least two elements of
`L` have color `c u`. -/
theorem exists_other_same_color_iff_countP_ge_two {V : Type*} [DecidableEq V]
    (L : List V) (hnd : L.Nodup) (c : V → ℕ) {u : V} (hu : u ∈ L) :
    (∃ w ∈ L, w ≠ u ∧ c w = c u) ↔ L.countP (fun w => c w == c u) ≥ 2 := by
  induction L with
  | nil => cases hu
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not_mem, hl_nd⟩
    by_cases hau : a = u
    · subst hau
      simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨w, hw, hwu, hcw⟩
        rcases List.mem_cons.mp hw with rfl | hwl
        · exact absurd rfl hwu
        · have hpos : 0 < l.countP (fun w => c w == c a) :=
            List.countP_pos_iff.mpr ⟨w, hwl, beq_iff_eq.mpr hcw⟩
          omega
      · intro hge
        have hpos : 0 < l.countP (fun w => c w == c a) := by omega
        rcases List.countP_pos_iff.mp hpos with ⟨w, hwl, hcw⟩
        exact ⟨w, List.mem_cons_of_mem a hwl, fun h => ha_not_mem (h ▸ hwl), beq_iff_eq.mp hcw⟩
    · have hul : u ∈ l := by
        rcases List.mem_cons.mp hu with rfl | hwl
        · exact absurd rfl hau
        · exact hwl
      by_cases hca : c a = c u
      · simp only [List.countP_cons, beq_iff_eq.mpr hca, ↓reduceIte]
        constructor
        · intro _
          have hpos : 0 < l.countP (fun w => c w == c u) :=
            List.countP_pos_iff.mpr ⟨u, hul, beq_self_eq_true _⟩
          omega
        · intro _
          exact ⟨a, List.mem_cons_self, hau, hca⟩
      · have hbeq : (c a == c u) = false := beq_false_of_ne hca
        simp only [List.countP_cons, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← ih hl_nd hul]
        constructor
        · rintro ⟨w, hw, hwu, hcw⟩
          rcases List.mem_cons.mp hw with rfl | hwl
          · exact absurd hcw hca
          · exact ⟨w, hwl, hwu, hcw⟩
        · rintro ⟨w, hwl, hwu, hcw⟩
          exact ⟨w, List.mem_cons_of_mem a hwl, hwu, hcw⟩

/-- Interior star-coloring multiplicity equivalence (`w - v - x - y` with `c w = c x`):
for `x ∈ adj v`, `x` shares its color with another neighbor `w ∈ adj v` iff color `c x`
appears at least twice in `adj v`. -/
theorem star_coloring_interior_multiplicity_iff {V : Type*} [DecidableEq V]
    (adj : V → List V) (hnd : ∀ v, (adj v).Nodup) (c : V → ℕ)
    {v x : V} (hx : x ∈ adj v) :
    (∃ w ∈ adj v, w ≠ x ∧ c w = c x) ↔ (adj v).countP (fun w => c w == c x) ≥ 2 :=
  exists_other_same_color_iff_countP_ge_two (adj v) (hnd v) c hx

/-- Endpoint star-coloring multiplicity equivalence (`v - w - x - y` with `c y = c w`):
for `w ∈ adj x`, `x` has another neighbor `y ∈ adj x` with `c y = c w` iff color `c w`
appears at least twice in `adj x`. -/
theorem star_coloring_endpoint_multiplicity_iff {V : Type*} [DecidableEq V]
    (adj : V → List V) (hnd : ∀ x, (adj x).Nodup) (c : V → ℕ)
    {x w : V} (hw : w ∈ adj x) :
    (∃ y ∈ adj x, y ≠ w ∧ c y = c w) ↔ (adj x).countP (fun y => c y == c w) ≥ 2 :=
  exists_other_same_color_iff_countP_ge_two (adj x) (hnd x) c hw

end Cascade.Transforms.IrGraphPlannerIdentities
