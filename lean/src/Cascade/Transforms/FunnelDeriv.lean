import Cascade.Specs.PilotSpec

/-!
# `T_nc`: Jacobian, determinant, log-determinant and reverse-mode VJP

All four results are conditional on the scalar fact `Spec.logSigma_hasDerivAt`
(proved elsewhere); only its first conjunct, `HasDerivAt logSigma dLogSigma`, is used.

## Method

The Rust forward fold writes coordinate `i` exactly once, when `i` is processed, and it
reads `u i` at that moment. So, as long as the not-yet-processed coordinates still hold
`u`, the fold is the composition of the *elementary maps*

  `E_i x = update x i (μ̂_i x + σ_i(x_{p(i)}) · x_i)`   (children; `E_i = id` on `R`),

i.e. `apply = Phi order` with `Phi (i :: l) = Phi l ∘ E_i`, and `logDet = Lsum order`
with `Lsum (i :: l) x = G_i x + Lsum l (E_i x)`, `G_i x = log σ_i(x_{p(i)})`
(`foldl_fwdStep`). The chain rule gives explicit derivatives
`dPhi (i :: l) x = dPhi l (E_i x) ∘ DE_i x` and
`dLsum (i :: l) x = DG_i x + dLsum l (E_i x) ∘ DE_i x`, where `DE_i x` is the identity
with row `i` replaced by `rowD` (`v ↦ Σ w_a v_a + σ v_i + x_i σ (log σ)' v_p`).

Every structural fact is an induction over a *suffix* `l` of `order`, using the predicate
`Good l`: `l` is duplicate-free and, for each `i` in `l` with a `FunnelChild`, the scale
parent and all location parents of `i` do not occur in the part of `l` from `i` on.
`Valid` implies `Good order` (`good_order`).

* Triangularity (`dPhi_tri`) and the diagonal (`dPhi_diag`): `dPhi l x` fixes coordinates
  outside `l`; `DE_i e_j = e_j` for later `j`; `(DE_i e_i)_i = σ_i(x_p)`, and `x_p` equals
  the final `θ_p` because `p` is never written after `i`.
* Determinant: lower-triangular after reindexing by position in `order`.
* VJP (`vjp_aux`). Invariant, for the suffix `l` started at state `x` (`θ = Phi l x`):
  after the reverse sweep over `l.reverse` from `(g, gU0)`, giving `(adj, gU)`, the vector
  `comb l (adj, gU) := k ↦ if k ∈ l then gU k else adj k` is the gradient of
  `y ↦ ℓ(Phi l y) + Lsum l y` at `x`, i.e. for every `v`
  `Σ_k comb_k v_k = Σ_j g_j (dPhi l x v)_j + dLsum l x v`.
  One sweep step (`step_pair`) is the transpose of `DE_i` plus `∇G_i`; Rust's
  not zeroing `adj[i]` is harmless because `comb` reads `gU` on processed coordinates.
-/

noncomputable section

open Real

namespace Cascade.FunnelDeriv

open FunnelTransform

variable {d : ℕ}

/-! ### Generic linear-algebra helpers -/

/-- Coordinate projection `v ↦ v k`. -/
abbrev prj (k : Fin d) : Vec d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k

/-- The continuous linear map `v ↦ update v i (φ v)`. -/
def updCLM (i : Fin d) (φ : Vec d →L[ℝ] ℝ) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun k => if k = i then φ else prj k

@[simp] lemma updCLM_apply (i : Fin d) (φ : Vec d →L[ℝ] ℝ) (v : Vec d) :
    updCLM i φ v = Function.update v i (φ v) := by
  funext k
  by_cases h : k = i
  · subst h; simp [updCLM]
  · simp [updCLM, h]

lemma hasFDerivAt_update {f : Vec d → ℝ} {φ : Vec d →L[ℝ] ℝ} {x : Vec d} (i : Fin d)
    (hf : HasFDerivAt f φ x) :
    HasFDerivAt (fun y => Function.update y i (f y)) (updCLM i φ) x := by
  refine hasFDerivAt_pi'' fun k => ?_
  by_cases h : k = i
  · subst h
    have e : (ContinuousLinearMap.proj k).comp (updCLM k φ) = φ := by
      ext v; simp
    simpa [e] using hf
  · have e : (ContinuousLinearMap.proj k).comp (updCLM i φ) = prj k := by
      ext v; simp [h]
    simpa [e, Function.update_apply, h] using hasFDerivAt_apply (𝕜 := ℝ) k x

lemma sum_update_mul (w v : Vec d) (i : Fin d) (b : ℝ) :
    ∑ k, Function.update w i b k * v k = ∑ k, w k * v k + (b - w i) * v i := by
  have h : ∀ k, Function.update w i b k * v k =
      w k * v k + (if k = i then (b - w i) * v i else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  simp [h, Finset.sum_add_distrib]

lemma sum_mul_update (w v : Vec d) (i : Fin d) (b : ℝ) :
    ∑ k, w k * Function.update v i b k = ∑ k, w k * v k + w i * (b - v i) := by
  rw [Finset.sum_congr rfl fun k _ => mul_comm (w k) (Function.update v i b k), sum_update_mul,
    Finset.sum_congr rfl fun k _ => mul_comm (v k) (w k)]
  ring

/-- If a matrix is lower triangular with respect to the position of indices in a
duplicate-free list that lists every index, its determinant is the product of its
diagonal. -/
lemma det_of_lower_wrt_list (l : List (Fin d)) (hnd : l.Nodup) (hall : ∀ x, x ∈ l)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k j, l.idxOf k < l.idxOf j → A k j = 0) :
    A.det = ∏ i, A i i := by
  let e : Fin d ≃ Fin l.length := (List.Nodup.getEquivOfForallMemList l hnd hall).symm
  rw [← Matrix.det_reindex_self e A, Matrix.det_of_isLowerTriangular]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.prod_comp e.symm (fun i => A i i)
  · intro p q hpq
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    apply hA
    have hpq' : p < q := hpq
    simp only [e, Equiv.symm_symm, List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem,
      hnd.idxOf_getElem]
    exact hpq'

/-! ### Location parents -/

/-- `Σ_{(a, w, _) ∈ L} w • proj a`, the derivative of `μ̂`. -/
def locLin (L : List (Fin d × ℝ × ℝ)) : Vec d →L[ℝ] ℝ := (L.map fun e => e.2.1 • prj e.1).sum

@[simp] lemma locLin_apply (L : List (Fin d × ℝ × ℝ)) (v : Vec d) :
    locLin L v = (L.map fun e => e.2.1 * v e.1).sum := by
  induction L with
  | nil => simp [locLin]
  | cons e L ih => simp only [locLin] at ih ⊢; simp [ih]

lemma locLin_single (L : List (Fin d × ℝ × ℝ)) (j : Fin d) (hj : ∀ e ∈ L, e.1 ≠ j) :
    locLin L (Pi.single j 1) = 0 := by
  rw [locLin_apply]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  simp [hj e he]

lemma hasFDerivAt_locFoldl (L : List (Fin d × ℝ × ℝ)) {a : Vec d → ℝ} {a' : Vec d →L[ℝ] ℝ}
    {x : Vec d} (ha : HasFDerivAt a a' x) :
    HasFDerivAt (fun y => L.foldl (fun acc e => acc + e.2.1 * (y e.1 - e.2.2)) (a y))
      (a' + locLin L) x := by
  induction L generalizing a a' with
  | nil => simpa [locLin] using ha
  | cons e L ih =>
    have h1 : HasFDerivAt (fun y => a y + e.2.1 * (y e.1 - e.2.2)) (a' + e.2.1 • prj e.1) x :=
      ha.add (((hasFDerivAt_apply (𝕜 := ℝ) e.1 x).sub_const e.2.2).const_mul e.2.1)
    simpa [locLin, add_assoc] using ih h1

lemma hasFDerivAt_muHat (ch : FunnelChild d) (x : Vec d) :
    HasFDerivAt ch.muHat (locLin ch.locParents) x := by
  have h := hasFDerivAt_locFoldl ch.locParents (hasFDerivAt_const ch.locOffset x)
  rw [zero_add] at h
  exact h

/-- The location-parent loop of the VJP step: `adj[a] += c * w` for each `(a, w, _)`. -/
def locFold (L : List (Fin d × ℝ × ℝ)) (c : ℝ) (a : Vec d) : Vec d :=
  L.foldl (fun a e => Function.update a e.1 (a e.1 + c * e.2.1)) a

lemma locFold_apply_of (L : List (Fin d × ℝ × ℝ)) (c : ℝ) (a : Vec d) (k : Fin d)
    (hk : ∀ e ∈ L, e.1 ≠ k) : locFold L c a k = a k := by
  induction L generalizing a with
  | nil => rfl
  | cons e L ih =>
    simp only [locFold, List.foldl_cons] at ih ⊢
    rw [ih _ (fun e' he' => hk e' (List.mem_cons_of_mem _ he'))]
    exact Function.update_of_ne (hk e (List.mem_cons_self ..)).symm _ _

lemma locFold_pair (L : List (Fin d × ℝ × ℝ)) (c : ℝ) (a v : Vec d) :
    ∑ k, locFold L c a k * v k = ∑ k, a k * v k + c * (L.map fun e => e.2.1 * v e.1).sum := by
  induction L generalizing a with
  | nil => simp [locFold]
  | cons e L ih =>
    simp only [locFold] at ih ⊢
    rw [List.foldl_cons, ih, sum_update_mul]
    simp only [List.map_cons, List.sum_cons]
    ring

/-! ### `childSlot` -/

lemma childSlot_spec {F : FunnelTransform d} {i : Fin d} {ch : FunnelChild d}
    (h : F.childSlot i = some ch) : ch ∈ F.children ∧ ch.childIdx = i := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this)

/-- With duplicate-free child indices, a product over coordinates of a per-slot factor
is the product over the `children` list. -/
lemma prod_childSlot {M : Type*} [CommMonoid M] (f : FunnelChild d → M) :
    ∀ (o : List (Fin d)) (cs : List (FunnelChild d)), (cs.map (·.childIdx)).Nodup →
      ∏ i, (match (⟨o, cs⟩ : FunnelTransform d).childSlot i with
            | none => 1
            | some ch => f ch) = (cs.map f).prod
  | o, [], _ => by simp [childSlot]
  | o, c :: cs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnil : ∀ i, c.childIdx = i → cs.filter (fun ch => ch.childIdx = i) = [] := by
      intro i hi
      rw [List.filter_eq_nil_iff]
      intro a ha hai
      exact hnd.1 (List.mem_map.2 ⟨a, ha, by simpa [hi] using hai⟩)
    have hslot : ∀ i, (⟨o, c :: cs⟩ : FunnelTransform d).childSlot i =
        if c.childIdx = i then some c else (⟨o, cs⟩ : FunnelTransform d).childSlot i := by
      intro i
      by_cases hi : c.childIdx = i
      · simp [childSlot, hi, hnil i hi]
      · simp [childSlot, hi]
    have h1 : (match (⟨o, cs⟩ : FunnelTransform d).childSlot c.childIdx with
            | none => 1
            | some ch => f ch) = 1 := by
      simp [childSlot, hnil c.childIdx rfl]
    have key : ∀ i, (match (⟨o, c :: cs⟩ : FunnelTransform d).childSlot i with
            | none => 1
            | some ch => f ch) =
        (if i = c.childIdx then f c else 1) *
          (match (⟨o, cs⟩ : FunnelTransform d).childSlot i with
            | none => 1
            | some ch => f ch) := by
      intro i
      rw [hslot i]
      by_cases hi : c.childIdx = i
      · subst hi; simp [h1]
      · simp [hi, Ne.symm hi]
    rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib,
      prod_childSlot f o cs hnd.2, List.map_cons, List.prod_cons]
    simp

/-! ### Elementary maps and their derivatives -/

variable (F : FunnelTransform d)

/-- The elementary in-place map of step `i`. -/
def E (i : Fin d) (x : Vec d) : Vec d :=
  match F.childSlot i with
  | none => x
  | some ch => Function.update x i (ch.muHat x + ch.sigma (x ch.parentIdx) * x i)

/-- Row `i` of `D E_i(x)`. -/
def rowD (ch : FunnelChild d) (i : Fin d) (x : Vec d) : Vec d →L[ℝ] ℝ :=
  locLin ch.locParents + (ch.sigma (x ch.parentIdx) • prj i +
    x i • ((ch.sigma (x ch.parentIdx) * ch.dLogSigma (x ch.parentIdx)) • prj ch.parentIdx))

@[simp] lemma rowD_apply (ch : FunnelChild d) (i : Fin d) (x v : Vec d) :
    rowD ch i x v = (ch.locParents.map fun e => e.2.1 * v e.1).sum +
      (ch.sigma (x ch.parentIdx) * v i +
        x i * (ch.sigma (x ch.parentIdx) * ch.dLogSigma (x ch.parentIdx) * v ch.parentIdx)) := by
  simp [rowD]

/-- `D E_i(x)`. -/
def DE (i : Fin d) (x : Vec d) : Vec d →L[ℝ] Vec d :=
  match F.childSlot i with
  | none => ContinuousLinearMap.id ℝ (Vec d)
  | some ch => updCLM i (rowD ch i x)

/-- The log-det increment of step `i`. -/
def G (i : Fin d) (x : Vec d) : ℝ :=
  match F.childSlot i with
  | none => 0
  | some ch => ch.logSigma (x ch.parentIdx)

/-- `D G_i(x)`. -/
def DG (i : Fin d) (x : Vec d) : Vec d →L[ℝ] ℝ :=
  match F.childSlot i with
  | none => 0
  | some ch => ch.dLogSigma (x ch.parentIdx) • prj ch.parentIdx

/-- The diagonal Jacobian entry of step `i`. -/
def H (i : Fin d) (θ : Vec d) : ℝ :=
  match F.childSlot i with
  | none => 1
  | some ch => ch.sigma (θ ch.parentIdx)

/-- Composition of the elementary maps along `l`. -/
def Phi : List (Fin d) → Vec d → Vec d
  | [], x => x
  | i :: l, x => Phi l (E F i x)

/-- Accumulated log-det along `l`. -/
def Lsum : List (Fin d) → Vec d → ℝ
  | [], _ => 0
  | i :: l, x => G F i x + Lsum l (E F i x)

/-- Derivative of `Phi l` at `x`. -/
def dPhi : List (Fin d) → Vec d → (Vec d →L[ℝ] Vec d)
  | [], _ => ContinuousLinearMap.id ℝ (Vec d)
  | i :: l, x => (dPhi l (E F i x)).comp (DE F i x)

/-- Derivative of `Lsum l` at `x`. -/
def dLsum : List (Fin d) → Vec d → (Vec d →L[ℝ] ℝ)
  | [], _ => 0
  | i :: l, x => DG F i x + (dLsum l (E F i x)).comp (DE F i x)

/-- Suffix invariant of `order` (see the module docstring). -/
def Good : List (Fin d) → Prop
  | [] => True
  | i :: l => i ∉ l ∧
      (∀ ch, F.childSlot i = some ch →
        ch.parentIdx ∉ i :: l ∧ ∀ e ∈ ch.locParents, e.1 ∉ i :: l) ∧
      Good l

lemma E_apply_ne (i : Fin d) (x : Vec d) (k : Fin d) (hk : k ≠ i) : E F i x k = x k := by
  rcases h : F.childSlot i with _ | ch <;> simp [E, h, Function.update_of_ne hk]

lemma DE_apply_ne (i : Fin d) (x v : Vec d) (k : Fin d) (hk : k ≠ i) : DE F i x v k = v k := by
  rcases h : F.childSlot i with _ | ch <;> simp [DE, h, Function.update_of_ne hk]

lemma Phi_apply_not_mem : ∀ (l : List (Fin d)) (x : Vec d) (k : Fin d), k ∉ l → Phi F l x k = x k
  | [], _, _, _ => rfl
  | i :: l, x, k, hk => by
    simp only [List.mem_cons, not_or] at hk
    simp only [Phi]
    rw [Phi_apply_not_mem l _ k hk.2, E_apply_ne F i x k hk.1]

lemma dPhi_apply_not_mem :
    ∀ (l : List (Fin d)) (x v : Vec d) (k : Fin d), k ∉ l → dPhi F l x v k = v k
  | [], _, _, _, _ => rfl
  | i :: l, x, v, k, hk => by
    simp only [List.mem_cons, not_or] at hk
    simp only [dPhi, ContinuousLinearMap.comp_apply]
    rw [dPhi_apply_not_mem l _ _ k hk.2, DE_apply_ne F i x v k hk.1]

/-- The scale parent of a processed child keeps its value until the end of the suffix. -/
lemma Phi_parent {i : Fin d} {l : List (Fin d)} (hg : Good F (i :: l)) {ch : FunnelChild d}
    (h : F.childSlot i = some ch) (x : Vec d) :
    Phi F l (E F i x) ch.parentIdx = x ch.parentIdx := by
  have hp := (hg.2.1 ch h).1
  simp only [List.mem_cons, not_or] at hp
  rw [Phi_apply_not_mem F l _ _ hp.2, E_apply_ne F i x _ hp.1]

lemma DE_single_ne (i j : Fin d) (x : Vec d) (hji : j ≠ i)
    (hp : ∀ ch, F.childSlot i = some ch → j ≠ ch.parentIdx ∧ ∀ e ∈ ch.locParents, e.1 ≠ j) :
    DE F i x (Pi.single j 1) = Pi.single j 1 := by
  rcases h : F.childSlot i with _ | ch
  · simp [DE, h]
  · obtain ⟨hjp, hloc⟩ := hp ch h
    have hrow : rowD ch i x (Pi.single j 1) = 0 := by
      rw [rowD, add_apply, locLin_single _ _ hloc]
      simp [Ne.symm hji, Ne.symm hjp]
    simp only [DE, h, updCLM_apply, hrow]
    funext k
    by_cases hk : k = i
    · subst hk; simp [Ne.symm hji]
    · simp [Function.update_of_ne hk]

lemma DE_single_self (i : Fin d) (x : Vec d)
    (hp : ∀ ch, F.childSlot i = some ch → i ≠ ch.parentIdx ∧ ∀ e ∈ ch.locParents, e.1 ≠ i) :
    DE F i x (Pi.single i 1) i = H F i x := by
  rcases h : F.childSlot i with _ | ch
  · simp [DE, H, h]
  · obtain ⟨hip, hloc⟩ := hp ch h
    have hrow : rowD ch i x (Pi.single i 1) = ch.sigma (x ch.parentIdx) := by
      rw [rowD, add_apply, locLin_single _ _ hloc]
      simp [Ne.symm hip]
    simp [DE, H, h, hrow]

/-! ### Validity gives `Good order` -/

lemma good_of_idx (l : List (Fin d)) (hnd : l.Nodup)
    (h : ∀ i ∈ l, ∀ ch, F.childSlot i = some ch → ∀ k,
      (k = ch.parentIdx ∨ ∃ e ∈ ch.locParents, e.1 = k) → k ∈ l → l.idxOf k < l.idxOf i) :
    Good F l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    refine ⟨hnd.1, fun ch hch => ⟨fun hp => ?_, fun e he hel => ?_⟩, ih hnd.2 ?_⟩
    · have := h i List.mem_cons_self ch hch _ (Or.inl rfl) hp
      simp at this
    · have := h i List.mem_cons_self ch hch _ (Or.inr ⟨e, he, rfl⟩) hel
      simp at this
    · intro i' hi' ch hch k hk hkl
      have := h i' (List.mem_cons_of_mem _ hi') ch hch k hk (List.mem_cons_of_mem _ hkl)
      have hik : i ≠ k := fun hik => hnd.1 (hik ▸ hkl)
      have hii : i ≠ i' := fun hii => hnd.1 (hii ▸ hi')
      rw [List.idxOf_cons_ne _ hik, List.idxOf_cons_ne _ hii] at this
      omega

lemma good_order (hF : F.Valid) : Good F F.order := by
  refine good_of_idx F F.order hF.order_nodup fun i _ ch hch k hk _ => ?_
  obtain ⟨hmem, hci⟩ := childSlot_spec hch
  rcases hk with rfl | ⟨e, he, rfl⟩
  · simpa [hci] using hF.parent_before ch hmem
  · have hiC : i ∈ F.childIdxs := List.mem_map.2 ⟨ch, hmem, hci⟩
    exact hF.R_before_C _ i (hF.loc_in_R ch hmem e he).1 hiC

/-! ### The forward fold is the composition -/

lemma foldl_fwdStep (u : Vec d) :
    ∀ (l : List (Fin d)) (x : Vec d) (s : ℝ), l.Nodup → (∀ j ∈ l, x j = u j) →
      l.foldl (F.fwdStep u) (x, s) = (Phi F l x, s + Lsum F l x)
  | [], x, s, _, _ => by simp [Phi, Lsum]
  | i :: l, x, s, hnd, hx => by
    rw [List.nodup_cons] at hnd
    have hi : x i = u i := hx i List.mem_cons_self
    have hx' : ∀ j ∈ l, E F i x j = u j := fun j hj => by
      rw [E_apply_ne F i x j (fun h => hnd.1 (h ▸ hj))]
      exact hx j (List.mem_cons_of_mem _ hj)
    have key : F.fwdStep u (x, s) i = (E F i x, s + G F i x) := by
      rcases h : F.childSlot i with _ | ch
      · simp [FunnelTransform.fwdStep, E, G, h]
      · simp [FunnelTransform.fwdStep, E, G, h, hi, FunnelChild.sigma]
    rw [List.foldl_cons, key, foldl_fwdStep u l _ _ hnd.2 hx']
    simp [Phi, Lsum, add_assoc]

lemma apply_eq (hF : F.Valid) (u : Vec d) : F.apply u = Phi F F.order u := by
  simp [FunnelTransform.apply, FunnelTransform.forward,
    foldl_fwdStep F u F.order u 0 hF.order_nodup (fun _ _ => rfl)]

lemma logDet_eq (hF : F.Valid) (u : Vec d) : F.logDet u = Lsum F F.order u := by
  simp [FunnelTransform.logDet, FunnelTransform.forward,
    foldl_fwdStep F u F.order u 0 hF.order_nodup (fun _ _ => rfl)]

/-- `Lsum` is the sum of the per-step increments evaluated at the final state. -/
lemma Lsum_eq : ∀ (l : List (Fin d)) (x : Vec d), Good F l →
    Lsum F l x = (l.map fun i => G F i (Phi F l x)).sum
  | [], _, _ => by simp [Lsum]
  | i :: l, x, hg => by
    simp only [Lsum, Phi, List.map_cons, List.sum_cons]
    rw [Lsum_eq l (E F i x) hg.2.2]
    congr 1
    rcases h : F.childSlot i with _ | ch
    · simp [G, h]
    · simp [G, h, Phi_parent F hg h x]

/-! ### Derivatives (conditional on the scalar derivative of `logSigma`) -/

section Deriv

variable (hD : Spec.logSigma_hasDerivAt)
include hD

lemma hasDerivAt_sigma (ch : FunnelChild d) (t : ℝ) :
    HasDerivAt ch.sigma (ch.sigma t * ch.dLogSigma t) t := by
  exact (hD d ch t).1.exp

lemma hasFDerivAt_row (ch : FunnelChild d) (i : Fin d) (x : Vec d) :
    HasFDerivAt (fun y => ch.muHat y + ch.sigma (y ch.parentIdx) * y i) (rowD ch i x) x := by
  have hs : HasFDerivAt (fun y : Vec d => ch.sigma (y ch.parentIdx))
      ((ch.sigma (x ch.parentIdx) * ch.dLogSigma (x ch.parentIdx)) • prj ch.parentIdx) x :=
    (hasDerivAt_sigma hD ch _).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) ch.parentIdx x)
  exact (hasFDerivAt_muHat ch x).add (hs.mul (hasFDerivAt_apply (𝕜 := ℝ) i x))

lemma hasFDerivAt_E (i : Fin d) (x : Vec d) : HasFDerivAt (E F i) (DE F i x) x := by
  rcases h : F.childSlot i with _ | ch
  · have e1 : E F i = id := by funext y; simp [E, h]
    have e2 : DE F i x = ContinuousLinearMap.id ℝ (Vec d) := by simp [DE, h]
    rw [e1, e2]; exact hasFDerivAt_id x
  · have e1 : E F i = fun y => Function.update y i (ch.muHat y + ch.sigma (y ch.parentIdx) * y i) := by
      funext y; simp [E, h]
    have e2 : DE F i x = updCLM i (rowD ch i x) := by simp [DE, h]
    rw [e1, e2]; exact hasFDerivAt_update i (hasFDerivAt_row hD ch i x)

lemma hasFDerivAt_G (i : Fin d) (x : Vec d) : HasFDerivAt (G F i) (DG F i x) x := by
  rcases h : F.childSlot i with _ | ch
  · have e1 : G F i = fun _ => 0 := by funext y; simp [G, h]
    have e2 : DG F i x = 0 := by simp [DG, h]
    rw [e1, e2]; exact hasFDerivAt_const 0 x
  · have e1 : G F i = fun y => ch.logSigma (y ch.parentIdx) := by funext y; simp [G, h]
    have e2 : DG F i x = ch.dLogSigma (x ch.parentIdx) • prj ch.parentIdx := by simp [DG, h]
    rw [e1, e2]
    exact (hD d ch _).1.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) ch.parentIdx x)

lemma hasFDerivAt_Phi : ∀ (l : List (Fin d)) (x : Vec d), HasFDerivAt (Phi F l) (dPhi F l x) x
  | [], x => hasFDerivAt_id x
  | i :: l, x => (hasFDerivAt_Phi l (E F i x)).comp x (hasFDerivAt_E F hD i x)

lemma hasFDerivAt_Lsum : ∀ (l : List (Fin d)) (x : Vec d), HasFDerivAt (Lsum F l) (dLsum F l x) x
  | [], x => hasFDerivAt_const 0 x
  | i :: l, x =>
    (hasFDerivAt_G F hD i x).add ((hasFDerivAt_Lsum l (E F i x)).comp x (hasFDerivAt_E F hD i x))

lemma fderiv_apply (hF : F.Valid) (u : Vec d) : fderiv ℝ F.apply u = dPhi F F.order u := by
  have e : F.apply = Phi F F.order := funext (apply_eq F hF)
  rw [e]
  exact (hasFDerivAt_Phi F hD F.order u).fderiv

end Deriv

/-! ### Triangularity and the diagonal -/

lemma dPhi_tri : ∀ (l : List (Fin d)) (x : Vec d) (j k : Fin d), Good F l → j ∈ l →
    l.idxOf k < l.idxOf j → dPhi F l x (Pi.single j 1) k = 0
  | [], _, _, _, _, hj, _ => absurd hj List.not_mem_nil
  | i :: l, x, j, k, hg, hj, hlt => by
    obtain ⟨hil, hpar, hgl⟩ := hg
    by_cases hji : j = i
    · subst hji; simp at hlt
    · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left hji
      have hDE : DE F i x (Pi.single j 1) = Pi.single j 1 :=
        DE_single_ne F i j x hji fun ch h =>
          ⟨fun hjp => (hpar ch h).1 (hjp ▸ List.mem_cons_of_mem _ hjl),
            fun e he hej => (hpar ch h).2 e he (hej ▸ List.mem_cons_of_mem _ hjl)⟩
      simp only [dPhi, ContinuousLinearMap.comp_apply, hDE]
      by_cases hki : k = i
      · subst hki
        rw [dPhi_apply_not_mem F l _ _ _ hil]
        simp [Ne.symm hji]
      · rw [List.idxOf_cons_ne _ (Ne.symm hki), List.idxOf_cons_ne _ (Ne.symm hji)] at hlt
        exact dPhi_tri l _ j k hgl hjl (by omega)

lemma dPhi_diag : ∀ (l : List (Fin d)) (x : Vec d) (j : Fin d), Good F l → j ∈ l →
    dPhi F l x (Pi.single j 1) j = H F j (Phi F l x)
  | [], _, _, _, hj => absurd hj List.not_mem_nil
  | i :: l, x, j, hg, hj => by
    have hg0 := hg
    obtain ⟨hil, hpar, hgl⟩ := hg
    by_cases hji : j = i
    · subst hji
      simp only [dPhi, ContinuousLinearMap.comp_apply, Phi]
      rw [dPhi_apply_not_mem F l _ _ _ hil]
      rw [DE_single_self F j x fun ch h =>
        ⟨fun hjp => (hpar ch h).1 (hjp ▸ List.mem_cons_self),
          fun e he hej => (hpar ch h).2 e he (hej ▸ List.mem_cons_self)⟩]
      rcases h : F.childSlot j with _ | ch
      · simp [H, h]
      · simp [H, h, Phi_parent F hg0 h x]
    · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left hji
      have hDE : DE F i x (Pi.single j 1) = Pi.single j 1 :=
        DE_single_ne F i j x hji fun ch h =>
          ⟨fun hjp => (hpar ch h).1 (hjp ▸ List.mem_cons_of_mem _ hjl),
            fun e he hej => (hpar ch h).2 e he (hej ▸ List.mem_cons_of_mem _ hjl)⟩
      simp only [dPhi, ContinuousLinearMap.comp_apply, hDE, Phi]
      exact dPhi_diag l _ j hgl hjl

/-! ### The reverse sweep -/

/-- Processed coordinates are read from `g_u`, the others from `adj`. -/
def comb (l : List (Fin d)) (r : Vec d × Vec d) : Vec d := fun k => if k ∈ l then r.2 k else r.1 k

lemma vjpStep_none {u θ : Vec d} {st : Vec d × Vec d} {i : Fin d} (h : F.childSlot i = none) :
    F.vjpStep u θ st i = (st.1, Function.update st.2 i (st.1 i)) := by
  simp [FunnelTransform.vjpStep, h]

lemma vjpStep_some {u θ : Vec d} {st : Vec d × Vec d} {i : Fin d} {ch : FunnelChild d}
    (h : F.childSlot i = some ch) :
    F.vjpStep u θ st i =
      (locFold ch.locParents (st.1 i) (Function.update st.1 ch.parentIdx
          (st.1 ch.parentIdx + (st.1 i * (ch.dLogSigma (θ ch.parentIdx) *
            ch.sigma (θ ch.parentIdx) * u i) + ch.dLogSigma (θ ch.parentIdx)))),
        Function.update st.2 i (st.1 i * ch.sigma (θ ch.parentIdx))) := by
  simp only [FunnelTransform.vjpStep, h]
  rfl

/-- One reverse step is the transpose of `D E_i` plus `∇ G_i`, in `comb` coordinates. -/
lemma step_pair {u θ x : Vec d} {i : Fin d} {l : List (Fin d)} (hg : Good F (i :: l))
    (hxi : x i = u i) (hθ : ∀ ch, F.childSlot i = some ch → θ ch.parentIdx = x ch.parentIdx)
    (r : Vec d × Vec d) (v : Vec d) :
    ∑ k, comb (i :: l) (F.vjpStep u θ r i) k * v k =
      ∑ k, comb l r k * DE F i x v k + DG F i x v := by
  obtain ⟨hil, hpar, -⟩ := hg
  rcases h : F.childSlot i with _ | ch
  · rw [vjpStep_none F h]
    have e : comb (i :: l) (r.1, Function.update r.2 i (r.1 i)) = comb l r := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [comb, hil]
      · simp [comb, hk]
    simp [e, DE, DG, h]
  · rw [vjpStep_some F h, hθ ch h]
    obtain ⟨hp, hloc⟩ := hpar ch h
    have hadj : ∀ k ∈ i :: l, locFold ch.locParents (r.1 i) (Function.update r.1 ch.parentIdx
          (r.1 ch.parentIdx + (r.1 i * (ch.dLogSigma (x ch.parentIdx) *
            ch.sigma (x ch.parentIdx) * u i) + ch.dLogSigma (x ch.parentIdx)))) k = r.1 k := by
      intro k hk
      rw [locFold_apply_of _ _ _ _ (fun e he hek => hloc e he (hek ▸ hk))]
      exact Function.update_of_ne (fun (hkp : k = ch.parentIdx) => hp (hkp ▸ hk)) _ _
    set adj2 := locFold ch.locParents (r.1 i) (Function.update r.1 ch.parentIdx
          (r.1 ch.parentIdx + (r.1 i * (ch.dLogSigma (x ch.parentIdx) *
            ch.sigma (x ch.parentIdx) * u i) + ch.dLogSigma (x ch.parentIdx)))) with hadj2
    have hcomb : comb (i :: l) (adj2, Function.update r.2 i (r.1 i * ch.sigma (x ch.parentIdx))) =
        Function.update (fun k => comb l r k + (adj2 k - r.1 k)) i
          (r.1 i * ch.sigma (x ch.parentIdx)) := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [comb]
      · by_cases hkl : k ∈ l
        · simp [comb, hki, hkl, hadj k (List.mem_cons_of_mem _ hkl)]
        · simp [comb, hki, hkl]
    have hci : comb l r i = r.1 i := by simp [comb, hil]
    have hai : adj2 i = r.1 i := hadj i List.mem_cons_self
    rw [hcomb, sum_update_mul]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hadj2, locFold_pair, sum_update_mul, ← hadj2, hci, hai]
    simp only [DE, DG, h, updCLM_apply]
    rw [sum_mul_update, hci, rowD_apply, hxi]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

lemma vjp_aux (u g gU0 : Vec d) : ∀ (l : List (Fin d)) (x : Vec d), Good F l →
    (∀ j ∈ l, x j = u j) → ∀ v : Vec d,
      ∑ k, comb l (l.reverse.foldl (F.vjpStep u (Phi F l x)) (g, gU0)) k * v k =
        ∑ j, g j * dPhi F l x v j + dLsum F l x v
  | [], x, _, _, v => by simp [comb, Phi, dPhi, dLsum]
  | i :: l, x, hg, hx, v => by
    have hg0 := hg
    obtain ⟨hil, -, hgl⟩ := hg
    have hxi : x i = u i := hx i List.mem_cons_self
    have hx' : ∀ j ∈ l, E F i x j = u j := fun j hj => by
      rw [E_apply_ne F i x j (fun h => hil (h ▸ hj))]
      exact hx j (List.mem_cons_of_mem _ hj)
    have ih := vjp_aux u g gU0 l (E F i x) hgl hx' (DE F i x v)
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Phi, dPhi, dLsum, ContinuousLinearMap.comp_apply, add_apply]
    rw [step_pair F hg0 hxi (fun ch h => Phi_parent F hg0 h x), ih]
    ring

/-! ### Determinant -/

lemma det_eq (hD : Spec.logSigma_hasDerivAt) (hF : F.Valid) (u : Vec d) :
    (fderiv ℝ F.apply u).det = ∏ i, H F i (F.apply u) := by
  rw [fderiv_apply F hD hF u, apply_eq F hF]
  show LinearMap.det (dPhi F F.order u : Vec d →ₗ[ℝ] Vec d) = _
  rw [← LinearMap.det_toMatrix']
  rw [det_of_lower_wrt_list F.order hF.order_nodup hF.order_complete]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact dPhi_diag F F.order u i (good_order F hF) (hF.order_complete i)
  · intro k j hkj
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact dPhi_tri F F.order u j k (good_order F hF) (hF.order_complete j) hkj

lemma H_eq_exp_G (i : Fin d) (θ : Vec d) : H F i θ = Real.exp (G F i θ) := by
  rcases h : F.childSlot i with _ | ch <;> simp [H, G, h, FunnelChild.sigma]

/-! ### Targets -/

theorem tnc_jacobian_triangular_of (hD : Spec.logSigma_hasDerivAt) :
    Spec.tnc_jacobian_triangular := by
  intro d F hF u i j
  rw [fderiv_apply F hD hF u]
  refine ⟨fun hij => dPhi_tri F F.order u j i (good_order F hF) (hF.order_complete j) hij, ?_⟩
  rw [dPhi_diag F F.order u i (good_order F hF) (hF.order_complete i), ← apply_eq F hF]
  rfl

theorem tnc_det_of (hD : Spec.logSigma_hasDerivAt) : Spec.tnc_det := by
  intro d F hF u
  rw [det_eq F hD hF u]
  refine ⟨?_, Finset.prod_pos fun i _ => by rw [H_eq_exp_G]; exact Real.exp_pos _⟩
  obtain ⟨o, cs⟩ := F
  exact prod_childSlot (fun ch => ch.sigma (FunnelTransform.apply ⟨o, cs⟩ u ch.parentIdx)) o cs
    hF.children_nodup

theorem tnc_logDet_of (hD : Spec.logSigma_hasDerivAt) : Spec.tnc_logDet := by
  intro d F hF u
  rw [det_eq F hD hF u, logDet_eq F hF, Lsum_eq F F.order u (good_order F hF), ← apply_eq F hF]
  simp only [H_eq_exp_G, ← Real.exp_sum, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have huniv : F.order.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hF.order_complete i)
  rw [← List.sum_toFinset _ hF.order_nodup, huniv]

theorem tnc_vjp_of (hD : Spec.logSigma_hasDerivAt) : Spec.tnc_vjp := by
  intro d F hF ℓ u g hℓ
  have e : (fun u' => ℓ (F.apply u') + F.logDet u') =
      fun u' => ℓ (Phi F F.order u') + Lsum F F.order u' := by
    funext u'; rw [apply_eq F hF, logDet_eq F hF]
  rw [e]
  rw [apply_eq F hF] at hℓ ⊢
  have hder := (hℓ.comp u (hasFDerivAt_Phi F hD F.order u)).add
    (hasFDerivAt_Lsum F hD F.order u)
  refine hder.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have key := vjp_aux F u g 0 F.order u (good_order F hF) (fun _ _ => rfl) v
  have hc : comb F.order (F.order.reverse.foldl (F.vjpStep u (Phi F F.order u)) (g, 0)) =
      F.vjp u (Phi F F.order u) g := by
    funext k; simp [comb, FunnelTransform.vjp, hF.order_complete k]
  rw [hc] at key
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [key]

end Cascade.FunnelDeriv
