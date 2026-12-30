import Cascade.Transforms.Shear
import Cascade.Transforms.Pullback
import Cascade.Transforms.GroupWhitening

/-!
# Quadratic+Linear Triangular Shear and `GroupWhitening` Composition

Companion proofs for composing volume-preserving quadratic/linear shears with
`Cascade.Transforms.GroupWhitening` (`run es ∘ sh.apply` and `sh.apply ∘ run es`):

1. **Generic volume-preserving diffeomorphisms** (`measurePreserving_of_hasFDerivAt_det_one`):
   any differentiable bijection on `ℝ^d` with unit Jacobian determinant everywhere preserves
   Lebesgue measure (`MeasurePreserving T volume volume`), via `Cascade.Pullback.pullback_generic`.
2. **General strictly-lower-triangular quadratic+linear shear (`TriangularQuadLinearShear d`)**:
   models `x_j = z_j + Σ_{t ∈ terms, t.child = j} (t.quad * z_{t.parent}^2 + t.lin * z_{t.parent})`
   under `Valid : ∀ t ∈ terms, t.parent < t.child`, with exact forward-substitution inverse,
   smoothness (`ContDiff ℝ n`), unit Jacobian determinant (`(fderiv ℝ sh.apply z).det = 1`,
   `Real.log |(fderiv ℝ sh.apply z).det| = 0`), and Lebesgue measure preservation.
3. **Lebesgue measure preservation for `Cascade.QuadraticShear d`** (from `PilotSpec.lean` /
   `Shear.lean`): reuses `Shear.inverse_apply`, `Shear.apply_inverse`, `Shear.contDiff_shear`,
   and `Shear.det_fderiv_shear` to prove `MeasurePreserving sh.apply volume volume` and
   `lintegral` invariance.
4. **Composition with `GroupWhitening`** in both orders (`run es ∘ sh.apply` with log-Jacobian
   `GroupWhitening.logDet es (sh.apply z)`, and `sh.apply ∘ run es` with log-Jacobian
   `GroupWhitening.logDet es z`) for both `TriangularQuadLinearShear d` and
   `Cascade.QuadraticShear d`: exact composite inverse and bijection, pushforward of the
   pulled-back density (`map_*_base`), exact total-mass and `ENNReal.log` invariance
   (`totalMass_*_eq`), Bochner integrability and integral equality (`integral_*_eq`), and
   frozen-transport bridge identity (`BasinEvidence.log_mass_eq_bridge`).
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace Cascade.Transforms.ShearTransport

/-! ## 1. Volume-preserving diffeomorphisms on `ℝ^d` -/

/-- Any everywhere-differentiable bijection `T : Vec d → Vec d` with `(T' z).det = 1` for all `z`
preserves Lebesgue measure on `Vec d = Fin d → ℝ`. -/
theorem measurePreserving_of_hasFDerivAt_det_one {d : ℕ} (T : Vec d → Vec d)
    (T' : Vec d → (Vec d →L[ℝ] Vec d)) (hT : ∀ z, HasFDerivAt T (T' z) z)
    (hbij : Function.Bijective T) (hdet : ∀ z, (T' z).det = 1) :
    MeasurePreserving T volume volume := by
  have hmeas : Measurable T :=
    (continuous_iff_continuousAt.2 fun z => (hT z).continuousAt).measurable
  have hmap : Measure.map T volume = volume := by
    have hpb := Cascade.Pullback.pullback_generic d T T' hT hbij (fun _ => 1) measurable_const
    have hdens : (fun z => (1 : ℝ≥0∞) * ENNReal.ofReal |(T' z).det|) = (1 : Vec d → ℝ≥0∞) := by
      funext z
      rw [hdet z]
      simp
    simpa only [hdens, show (fun _ : Vec d => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] using hpb
  exact ⟨hmeas, hmap⟩

/-- Lebesgue-integral change of variables for a Lebesgue-measure-preserving map `φ : Vec d → Vec d`:
`∫⁻ z, f (φ z) ∂volume = ∫⁻ x, f x ∂volume` for every measurable `f : Vec d → ℝ≥0∞`. -/
theorem lintegral_of_measurePreserving {d : ℕ} {φ : Vec d → Vec d}
    (hmp : MeasurePreserving φ volume volume) (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (φ z) ∂volume = ∫⁻ x, f x ∂volume := by
  conv_rhs => rw [← hmp.map_eq]
  rw [lintegral_map hf hmp.measurable]

/-- If `φ` preserves Lebesgue measure and `φInv` is a measurable left inverse of `φ`, then
`φInv` also preserves Lebesgue measure. -/
theorem measurePreserving_inverse_of_leftInverse {d : ℕ} {φ φInv : Vec d → Vec d}
    (hmp : MeasurePreserving φ volume volume) (hmeasInv : Measurable φInv)
    (hleft : ∀ z, φInv (φ z) = z) :
    MeasurePreserving φInv volume volume := by
  refine ⟨hmeasInv, ?_⟩
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map hmeasInv hmp.measurable]
  have hcomp : φInv ∘ φ = id := funext hleft
  rw [hcomp, Measure.map_id]

/-! ## 2. Strictly-lower-triangular quadratic+linear shear -/

/-- One term `(child, parent, quad, lin)` of a strictly-lower-triangular quadratic+linear shear,
contributing `quad * z_parent^2 + lin * z_parent` to coordinate `child`. -/
structure QuadLinearTerm (d : ℕ) where
  child : Fin d
  parent : Fin d
  quad : ℝ
  lin : ℝ

/-- General strictly-lower-triangular quadratic+linear shear on `Fin d → ℝ`:
`x_j = z_j + Σ_{t ∈ terms, t.child = j} (t.quad * z_{t.parent}^2 + t.lin * z_{t.parent})`. -/
structure TriangularQuadLinearShear (d : ℕ) where
  terms : List (QuadLinearTerm d)

namespace TriangularQuadLinearShear

variable {d : ℕ} (sh : TriangularQuadLinearShear d)

/-- Strict lower-triangularity: every term reads a strictly earlier parent coordinate `k < j`. -/
def Valid : Prop := ∀ t ∈ sh.terms, t.parent < t.child

/-- Coordinatewise shear displacement:
`δ(z)_j = Σ_{t ∈ terms, t.child = j} (t.quad * z_{t.parent}^2 + t.lin * z_{t.parent})`. -/
def delta (z : Vec d) (j : Fin d) : ℝ :=
  (sh.terms.map fun t => if t.child = j then t.quad * z t.parent ^ 2 + t.lin * z t.parent else 0).sum

/-- Forward shear map `x = z + δ(z)`. -/
def apply (z : Vec d) : Vec d := z + sh.delta z

/-- Exact forward-substitution inverse, solving `z_j = x_j - δ(z)_j` for `j = 0, 1, ..., d - 1`. -/
def inverse (x : Vec d) : Vec d :=
  (List.finRange d).foldl (fun z j => Function.update z j (x j - sh.delta z j)) x

/-- Under `sh.Valid`, `δ(z)_j` depends only on coordinates `z_k` with `k < j`. -/
theorem delta_congr (hv : sh.Valid) {z w : Vec d} {j : Fin d}
    (h : ∀ k < j, z k = w k) : sh.delta z j = sh.delta w j := by
  unfold delta
  congr 1
  apply List.map_congr_left
  intro t ht
  split_ifs with hc
  · rw [h _ (hc ▸ hv t ht)]
  · rfl

/-- The shear displacement vanishes at the origin: `δ(0) = 0`. -/
theorem delta_zero : sh.delta 0 = 0 := by
  funext j
  unfold delta
  induction sh.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Pi.zero_apply] at ih ⊢
    rw [ih, add_zero]
    split_ifs <;> simp

/-- The forward shear fixes the origin: `sh.apply 0 = 0`. -/
theorem apply_zero : sh.apply 0 = 0 := by
  simp [apply, delta_zero]

/-- Exact right inverse: `sh.apply (sh.inverse x) = x` for every `x` under `sh.Valid`. -/
theorem apply_inverse (hv : sh.Valid) (x : Vec d) : sh.apply (sh.inverse x) = x := by
  unfold apply inverse
  have key : ∀ k ≤ d,
      (∀ j : Fin d, j.val < k →
        ((List.finRange d).take k).foldl
            (fun z j => Function.update z j (x j - sh.delta z j)) x j +
          sh.delta (((List.finRange d).take k).foldl
            (fun z j => Function.update z j (x j - sh.delta z j)) x) j = x j) ∧
      (∀ j : Fin d, k ≤ j.val →
        ((List.finRange d).take k).foldl
          (fun z j => Function.update z j (x j - sh.delta z j)) x j = x j) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk' : k < (List.finRange d).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk', List.getElem_finRange,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize ((List.finRange d).take k).foldl
        (fun z j => Function.update z j (x j - sh.delta z j)) x = z at ih1 ih2
      set j₀ : Fin d := Fin.cast List.length_finRange ⟨k, hk'⟩ with hj₀
      have hj₀v : j₀.val = k := rfl
      have hagree : ∀ p : Fin d, p.val < k →
          Function.update z j₀ (x j₀ - sh.delta z j₀) p = z p := fun p hp =>
        Function.update_of_ne (fun h => by rw [h] at hp; omega) _ _
      have hδ : ∀ j : Fin d, j.val ≤ k →
          sh.delta (Function.update z j₀ (x j₀ - sh.delta z j₀)) j = sh.delta z j :=
        fun j hj => sh.delta_congr hv fun p hp => hagree p (lt_of_lt_of_le hp hj)
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [hδ j (by omega)]
        by_cases hjk : j.val < k
        · rw [hagree j hjk, ih1 j hjk]
        · have : j = j₀ := Fin.ext (by omega)
          subst this
          rw [Function.update_self, sub_add_cancel]
      · rw [Function.update_of_ne (fun h => by rw [h] at hj; omega), ih2 j (by omega)]
  have h := (key d le_rfl).1
  rw [List.take_of_length_le (by simp)] at h
  funext j
  exact h j j.isLt

/-- Injectivity of `sh.apply` under `sh.Valid` by strong induction on coordinate index. -/
theorem eq_of_apply_eq (hv : sh.Valid) {z w : Vec d} (h : sh.apply z = sh.apply w) : z = w := by
  suffices H : ∀ k, ∀ j : Fin d, j.val < k → z j = w j from
    funext fun j => H _ j (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have h1 := congrFun h j
    simp only [apply, Pi.add_apply] at h1
    rw [sh.delta_congr hv (w := w) fun p hp => ih p (by have := Fin.lt_def.1 hp; omega)] at h1
    linarith

/-- Exact left inverse: `sh.inverse (sh.apply z) = z` for every `z` under `sh.Valid`. -/
theorem inverse_apply (hv : sh.Valid) (z : Vec d) : sh.inverse (sh.apply z) = z :=
  sh.eq_of_apply_eq hv (sh.apply_inverse hv (sh.apply z))

/-- `sh.apply` is a global bijection on `Vec d` under `sh.Valid`. -/
theorem bijective (hv : sh.Valid) : Function.Bijective sh.apply :=
  Function.bijective_iff_has_inverse.2 ⟨sh.inverse, sh.inverse_apply hv, sh.apply_inverse hv⟩

/-- Smoothness (`ContDiff ℝ n`) of the displacement `sh.delta` for every smoothness order `n`. -/
theorem contDiff_delta {n : WithTop ℕ∞} : ContDiff ℝ n sh.delta := by
  rw [contDiff_pi]
  intro j
  unfold delta
  induction sh.terms with
  | nil => simpa using contDiff_const
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    refine ContDiff.add ?_ ih
    by_cases h : t.child = j
    · simp only [h, ite_true]
      exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ => ℝ) t.parent).pow 2)).add
        (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) t.parent))
    · simpa only [h, ite_false] using contDiff_const

/-- Differentiability of `sh.delta` everywhere on `Vec d`. -/
theorem differentiable_delta : Differentiable ℝ sh.delta :=
  (sh.contDiff_delta (n := 1)).differentiable one_ne_zero

/-- Smoothness (`ContDiff ℝ n`) of the forward shear `sh.apply` for every smoothness order `n`. -/
theorem contDiff_apply {n : WithTop ℕ∞} : ContDiff ℝ n sh.apply :=
  contDiff_id.add sh.contDiff_delta

private theorem contDiff_foldl_step {n : WithTop ℕ∞} (l : List (Fin d))
    (V : Vec d → Vec d) (hV : ContDiff ℝ n V) :
    ContDiff ℝ n fun x =>
      l.foldl (fun z j => Function.update z j (x j - sh.delta z j)) (V x) := by
  induction l generalizing V with
  | nil => simpa using hV
  | cons j l ih =>
    simp only [List.foldl_cons]
    exact ih _ (Cascade.Shear.contDiff_update_fun hV ((_root_.contDiff_apply ℝ (fun _ => ℝ) j).sub
      ((contDiff_pi.1 sh.contDiff_delta j).comp hV)) j)

/-- Smoothness (`ContDiff ℝ n`) of the forward-substitution inverse `sh.inverse` for every `n`. -/
theorem contDiff_inverse {n : WithTop ℕ∞} : ContDiff ℝ n sh.inverse :=
  sh.contDiff_foldl_step (List.finRange d) id contDiff_id

/-- Measurability of the forward shear `sh.apply`. -/
theorem measurable_apply : Measurable sh.apply :=
  (sh.contDiff_apply (n := 0)).continuous.measurable

/-- Measurability of the forward-substitution inverse `sh.inverse`. -/
theorem measurable_inverse : Measurable sh.inverse :=
  (sh.contDiff_inverse (n := 0)).continuous.measurable

/-- Fréchet derivative of `sh.apply` at `z`: `D(sh.apply)(z) = I + D(sh.delta)(z)`. -/
theorem hasFDerivAt_apply (z : Vec d) :
    HasFDerivAt sh.apply (ContinuousLinearMap.id ℝ (Vec d) + fderiv ℝ sh.delta z) z :=
  (hasFDerivAt_id z).add (sh.differentiable_delta z).hasFDerivAt

/-- `D(sh.delta)(z)` is strictly lower-triangular: `∂δ_j/∂z_k = 0` whenever `¬ k < j`. -/
theorem fderiv_delta_single (hv : sh.Valid) (z : Vec d) {j k : Fin d} (hkj : ¬ k < j) :
    fderiv ℝ sh.delta z (Pi.single k 1) j = 0 := by
  have hℓ : HasDerivAt (fun t : ℝ => z + t • (Pi.single k 1 : Vec d))
      (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Vec d)).const_add z
  have h := (sh.differentiable_delta z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hj := hasDerivAt_pi.1 h j
  have hconst : (fun t : ℝ =>
      (sh.delta ∘ fun t : ℝ => z + t • (Pi.single k 1 : Vec d)) t j) =
      fun _ => sh.delta z j := by
    funext t
    simp only [Function.comp]
    apply sh.delta_congr hv
    intro p hp
    have : p ≠ k := by rintro rfl; exact hkj hp
    simp [this]
  rw [hconst] at hj
  exact hj.unique (hasDerivAt_const _ _)

/-- Unit Jacobian determinant everywhere: `(fderiv ℝ sh.apply z).det = 1` under `sh.Valid`. -/
theorem det_fderiv_apply (hv : sh.Valid) (z : Vec d) : (fderiv ℝ sh.apply z).det = 1 := by
  rw [(sh.hasFDerivAt_apply z).fderiv]
  set D := fderiv ℝ sh.delta z with hD
  set N := LinearMap.toMatrix' (D : Vec d →ₗ[ℝ] Vec d) with hN
  have hmat : LinearMap.toMatrix'
      (((ContinuousLinearMap.id ℝ (Vec d) + D : Vec d →L[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d)) =
      1 + N := by
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.coe_id, map_add,
      LinearMap.toMatrix'_id]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hmat,
    Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [Matrix.add_apply, Matrix.one_apply_eq, hN, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, sh.fderiv_delta_single hv z (lt_irrefl i), add_zero]
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij'), zero_add, hN,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact sh.fderiv_delta_single hv z (not_lt.2 hij'.le)

/-- Zero log-Jacobian determinant everywhere: `Real.log |(fderiv ℝ sh.apply z).det| = 0`. -/
theorem log_abs_det_fderiv_apply (hv : sh.Valid) (z : Vec d) :
    Real.log |(fderiv ℝ sh.apply z).det| = 0 := by
  rw [sh.det_fderiv_apply hv z]
  simp

/-- `sh.apply` preserves Lebesgue measure on `Vec d` under `sh.Valid`. -/
theorem measurePreserving_apply (hv : sh.Valid) :
    MeasurePreserving sh.apply volume volume :=
  measurePreserving_of_hasFDerivAt_det_one sh.apply (fderiv ℝ sh.apply)
    (fun z => ((sh.contDiff_apply (n := 1)).differentiable one_ne_zero z).hasFDerivAt)
    (sh.bijective hv) (sh.det_fderiv_apply hv)

/-- `sh.inverse` preserves Lebesgue measure on `Vec d` under `sh.Valid`. -/
theorem measurePreserving_inverse (hv : sh.Valid) :
    MeasurePreserving sh.inverse volume volume :=
  measurePreserving_inverse_of_leftInverse (sh.measurePreserving_apply hv)
    sh.measurable_inverse (sh.inverse_apply hv)

/-- Lebesgue-integral invariance under `sh.apply`:
`∫⁻ z, f (sh.apply z) ∂volume = ∫⁻ x, f x ∂volume` for every measurable `f : Vec d → ℝ≥0∞`. -/
theorem lintegral_apply (hv : sh.Valid) (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (sh.apply z) ∂volume = ∫⁻ x, f x ∂volume :=
  lintegral_of_measurePreserving (sh.measurePreserving_apply hv) f hf

end TriangularQuadLinearShear

/-! ## 3. Lebesgue measure preservation for `PilotSpec.QuadraticShear` -/

namespace QuadraticShear

variable {d : ℕ} (sh : _root_.Cascade.QuadraticShear d)

/-- `Cascade.QuadraticShear.apply` is a global bijection on `Vec d` under `sh.Valid`. -/
theorem bijective (hv : sh.Valid) : Function.Bijective sh.apply :=
  Function.bijective_iff_has_inverse.2
    ⟨sh.inverse, Cascade.Shear.inverse_apply sh hv, Cascade.Shear.apply_inverse sh hv⟩

/-- Measurability of `Cascade.QuadraticShear.apply`. -/
theorem measurable_apply : Measurable sh.apply :=
  (Cascade.Shear.contDiff_shear sh (n := 0)).continuous.measurable

/-- Measurability of `Cascade.QuadraticShear.inverse`. -/
theorem measurable_inverse : Measurable sh.inverse :=
  (Cascade.Shear.contDiff_shearInverse sh (n := 0)).continuous.measurable

/-- Zero log-Jacobian determinant for `Cascade.QuadraticShear.apply` under `sh.Valid`. -/
theorem log_abs_det_fderiv (hv : sh.Valid) (z : Vec d) :
    Real.log |(fderiv ℝ sh.apply z).det| = 0 := by
  rw [Cascade.Shear.det_fderiv_shear sh hv z]
  simp

/-- `Cascade.QuadraticShear.apply` preserves Lebesgue measure on `Vec d` under `sh.Valid`. -/
theorem measurePreserving_apply (hv : sh.Valid) :
    MeasurePreserving sh.apply volume volume :=
  measurePreserving_of_hasFDerivAt_det_one sh.apply (fderiv ℝ sh.apply)
    (fun z => ((Cascade.Shear.contDiff_shear sh (n := 1)).differentiable one_ne_zero z).hasFDerivAt)
    (bijective sh hv) (Cascade.Shear.det_fderiv_shear sh hv)

/-- `Cascade.QuadraticShear.inverse` preserves Lebesgue measure on `Vec d` under `sh.Valid`. -/
theorem measurePreserving_inverse (hv : sh.Valid) :
    MeasurePreserving sh.inverse volume volume :=
  measurePreserving_inverse_of_leftInverse (measurePreserving_apply sh hv)
    (measurable_inverse sh) (Cascade.Shear.inverse_apply sh hv)

/-- Lebesgue-integral invariance under `Cascade.QuadraticShear.apply`:
`∫⁻ z, f (sh.apply z) ∂volume = ∫⁻ x, f x ∂volume` for every measurable `f : Vec d → ℝ≥0∞`. -/
theorem lintegral_apply (hv : sh.Valid) (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (sh.apply z) ∂volume = ∫⁻ x, f x ∂volume :=
  lintegral_of_measurePreserving (measurePreserving_apply sh hv) f hf

end QuadraticShear

/-! ## 4. Generic composition with `GroupWhitening` for volume-preserving bijections -/

section GenericComposition

variable {d : ℕ}

/-! ### 4a. Order `GroupWhitening.run es ∘ φ` (`logDet` at `z` is `GroupWhitening.logDet es (φ z)`) -/

/-- Exact left inverse of `GroupWhitening.run es ∘ φ`. -/
theorem inv_comp_run_comp (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hleft : ∀ z, φInv (φ z) = z) (z : Vec d) :
    (φInv ∘ GroupWhitening.runInv es) ((GroupWhitening.run es ∘ φ) z) = z := by
  simp only [Function.comp_apply, GroupWhitening.runInv_run, hleft]

/-- Exact right inverse of `GroupWhitening.run es ∘ φ`. -/
theorem run_comp_inv_comp (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hright : ∀ x, φ (φInv x) = x) (x : Vec d) :
    (GroupWhitening.run es ∘ φ) ((φInv ∘ GroupWhitening.runInv es) x) = x := by
  simp only [Function.comp_apply, hright, GroupWhitening.run_runInv]

/-- Global bijectivity of `GroupWhitening.run es ∘ φ`. -/
theorem bijective_run_comp (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hleft : ∀ z, φInv (φ z) = z) (hright : ∀ x, φ (φInv x) = x) :
    Function.Bijective (GroupWhitening.run es ∘ φ) :=
  Function.bijective_iff_has_inverse.2
    ⟨φInv ∘ GroupWhitening.runInv es, inv_comp_run_comp es hleft, run_comp_inv_comp es hright⟩

/-- Lebesgue-integral change of variables for `GroupWhitening.run es ∘ φ` where `φ` preserves
Lebesgue measure: the Jacobian factor is `exp (GroupWhitening.logDet es (φ z))` (zero shear
log-Jacobian contribution). -/
theorem lintegral_run_comp_mp (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    ∫⁻ z, p ((GroupWhitening.run es ∘ φ) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (φ z))) ∂volume =
      ∫⁻ u, p u ∂volume := by
  have hmeas : Measurable fun w =>
      p (GroupWhitening.run es w) * ENNReal.ofReal (Real.exp (GroupWhitening.logDet es w)) :=
    (hp.comp (GroupWhitening.measurable_run es)).mul
      (GroupWhitening.measurable_logDet es).exp.ennreal_ofReal
  simp only [Function.comp_apply]
  rw [lintegral_of_measurePreserving hmp _ hmeas]
  exact GroupWhitening.lintegral_run es p hp

/-- Exact pushforward and total-mass preservation for `GroupWhitening.run es ∘ φ` when `φ`
preserves Lebesgue measure. -/
theorem map_run_comp_mp_base (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (GroupWhitening.run es ∘ φ) (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ φ) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (φ z)))) = volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ φ) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (φ z)))) Set.univ =
      (volume.withDensity p) Set.univ := by
  have hcomp_meas : Measurable (GroupWhitening.run es ∘ φ) :=
    (GroupWhitening.measurable_run es).comp hmp.measurable
  have hmap : Measure.map (GroupWhitening.run es ∘ φ) (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ φ) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (φ z)))) = volume.withDensity p := by
    ext s hs
    rw [Measure.map_apply hcomp_meas hs, withDensity_apply _ hs,
      withDensity_apply _ (hcomp_meas hs), ← lintegral_indicator hs,
      ← lintegral_indicator (hcomp_meas hs),
      ← lintegral_run_comp_mp es hmp _ (hp.indicator hs)]
    refine lintegral_congr fun z => ?_
    by_cases hz : GroupWhitening.run es (φ z) ∈ s <;>
      simp [Set.indicator, Set.mem_preimage, Function.comp_apply, hz]
  refine ⟨hmap, ?_⟩
  have hm := congrArg (fun μ : Measure (Vec d) => μ Set.univ) hmap
  simpa only [Measure.map_apply hcomp_meas MeasurableSet.univ, Set.preimage_univ] using hm

/-- Normalizing-constant and log-evidence invariance for `GroupWhitening.run es ∘ φ`. -/
theorem totalMass_run_comp_mp_eq (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ φ) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (φ z)))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal := by
  intro pulled target
  have hmass : pulled Set.univ = target Set.univ := (map_run_comp_mp_base es hmp p hp).2
  have htarget : target Set.univ = ∫⁻ u, p u ∂volume := by
    simp [target, withDensity_apply _ MeasurableSet.univ]
  exact ⟨hmass, hmass.trans htarget, congrArg ENNReal.log hmass,
    congrArg (fun Z => Real.log Z.toReal) hmass⟩

/-- Bochner integrability and exact total-mass/log-evidence equality for
`GroupWhitening.run es ∘ φ`. -/
theorem integral_run_comp_mp_eq (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ φ) z) *
      Real.exp (GroupWhitening.logDet es (φ z))
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) := by
  intro p_z
  have hmeas_pz : Measurable p_z :=
    (hp_meas.comp ((GroupWhitening.measurable_run es).comp hmp.measurable)).mul
      ((GroupWhitening.measurable_logDet es).comp hmp.measurable).exp
  have hnonneg_pz : ∀ z, 0 ≤ p_z z := fun z =>
    mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  have hlint :
      (∫⁻ z, ENNReal.ofReal (p_z z) ∂volume) = ∫⁻ u, ENNReal.ofReal (p u) ∂volume := by
    have hrun := lintegral_run_comp_mp es hmp (fun u => ENNReal.ofReal (p u))
      (ENNReal.measurable_ofReal.comp hp_meas)
    rw [← hrun]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (hp_nonneg _)
  have hfin_orig : (∫⁻ u, ENNReal.ofReal (p u) ∂volume) < ∞ := by
    have hlt := hp_int.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hp_nonneg _)] using hlt
  have hint_pz : Integrable p_z volume := by
    refine ⟨hmeas_pz.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ z, ‖p_z z‖ₑ ∂volume) = ∫⁻ z, ENNReal.ofReal (p_z z) ∂volume :=
      lintegral_congr fun z => Real.eNorm_eq_ofReal (hnonneg_pz z)
    rw [heq, hlint]
    exact hfin_orig
  have hint_eq : (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_pz) hint_pz.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int.aestronglyMeasurable,
      hlint]
  exact ⟨hint_pz, hint_eq, congrArg Real.log hint_eq⟩

/-- Meng–Wong bridge identity (`BasinEvidence.log_mass_eq_bridge`) in frozen composite
`GroupWhitening.run es ∘ φ` coordinates for any Lebesgue-measure-preserving `φ`. -/
theorem bridge_run_comp_mp (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((GroupWhitening.run es ∘ φ) w) * Real.exp (GroupWhitening.logDet es (φ w)))
        q_z c z *
        ((p ((GroupWhitening.run es ∘ φ) z) * Real.exp (GroupWhitening.logDet es (φ z))) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ φ) z) *
      Real.exp (GroupWhitening.logDet es (φ z))
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) := by
  intro p_z Z
  obtain ⟨hint, hmass, -⟩ := integral_run_comp_mp_eq es hmp hp_meas hp_nonneg hp_int
  have hpz_nonneg : ∀ z, 0 ≤ p_z z := fun z => mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  exact ⟨hint, hmass, BasinEvidence.log_mass_eq_bridge volume hpz_nonneg hq_z hc hZ hB⟩

/-! ### 4b. Order `φ ∘ GroupWhitening.run es` (`logDet` at `z` is `GroupWhitening.logDet es z`) -/

/-- Exact left inverse of `φ ∘ GroupWhitening.run es`. -/
theorem inv_comp_mp_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hleft : ∀ z, φInv (φ z) = z) (z : Vec d) :
    (GroupWhitening.runInv es ∘ φInv) ((φ ∘ GroupWhitening.run es) z) = z := by
  simp only [Function.comp_apply, hleft, GroupWhitening.runInv_run]

/-- Exact right inverse of `φ ∘ GroupWhitening.run es`. -/
theorem mp_comp_run_inv_comp (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hright : ∀ x, φ (φInv x) = x) (x : Vec d) :
    (φ ∘ GroupWhitening.run es) ((GroupWhitening.runInv es ∘ φInv) x) = x := by
  simp only [Function.comp_apply, GroupWhitening.run_runInv, hright]

/-- Global bijectivity of `φ ∘ GroupWhitening.run es`. -/
theorem bijective_mp_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    {φ φInv : Vec d → Vec d} (hleft : ∀ z, φInv (φ z) = z) (hright : ∀ x, φ (φInv x) = x) :
    Function.Bijective (φ ∘ GroupWhitening.run es) :=
  Function.bijective_iff_has_inverse.2
    ⟨GroupWhitening.runInv es ∘ φInv, inv_comp_mp_comp_run es hleft, mp_comp_run_inv_comp es hright⟩

/-- Lebesgue-integral change of variables for `φ ∘ GroupWhitening.run es` where `φ` preserves
Lebesgue measure: the Jacobian factor is `exp (GroupWhitening.logDet es z)` (zero shear
log-Jacobian contribution). -/
theorem lintegral_mp_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    ∫⁻ z, p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z)) ∂volume =
      ∫⁻ u, p u ∂volume := by
  calc
    ∫⁻ z, p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z)) ∂volume
      = ∫⁻ w, p (φ w) ∂volume :=
        GroupWhitening.lintegral_run es (p ∘ φ) (hp.comp hmp.measurable)
    _ = ∫⁻ u, p u ∂volume := lintegral_of_measurePreserving hmp p hp

/-- Exact pushforward and total-mass preservation for `φ ∘ GroupWhitening.run es` when `φ`
preserves Lebesgue measure. -/
theorem map_mp_comp_run_base (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (φ ∘ GroupWhitening.run es) (volume.withDensity fun z =>
      p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) = volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) Set.univ =
      (volume.withDensity p) Set.univ := by
  have hcomp_meas : Measurable (φ ∘ GroupWhitening.run es) :=
    hmp.measurable.comp (GroupWhitening.measurable_run es)
  have hmap : Measure.map (φ ∘ GroupWhitening.run es) (volume.withDensity fun z =>
      p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) = volume.withDensity p := by
    ext s hs
    rw [Measure.map_apply hcomp_meas hs, withDensity_apply _ hs,
      withDensity_apply _ (hcomp_meas hs), ← lintegral_indicator hs,
      ← lintegral_indicator (hcomp_meas hs),
      ← lintegral_mp_comp_run es hmp _ (hp.indicator hs)]
    refine lintegral_congr fun z => ?_
    by_cases hz : φ (GroupWhitening.run es z) ∈ s <;>
      simp [Set.indicator, Set.mem_preimage, Function.comp_apply, hz]
  refine ⟨hmap, ?_⟩
  have hm := congrArg (fun μ : Measure (Vec d) => μ Set.univ) hmap
  simpa only [Measure.map_apply hcomp_meas MeasurableSet.univ, Set.preimage_univ] using hm

/-- Normalizing-constant and log-evidence invariance for `φ ∘ GroupWhitening.run es`. -/
theorem totalMass_mp_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((φ ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal := by
  intro pulled target
  have hmass : pulled Set.univ = target Set.univ := (map_mp_comp_run_base es hmp p hp).2
  have htarget : target Set.univ = ∫⁻ u, p u ∂volume := by
    simp [target, withDensity_apply _ MeasurableSet.univ]
  exact ⟨hmass, hmass.trans htarget, congrArg ENNReal.log hmass,
    congrArg (fun Z => Real.log Z.toReal) hmass⟩

/-- Bochner integrability and exact total-mass/log-evidence equality for
`φ ∘ GroupWhitening.run es`. -/
theorem integral_mp_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((φ ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) := by
  intro p_z
  have hmeas_pz : Measurable p_z :=
    (hp_meas.comp (hmp.measurable.comp (GroupWhitening.measurable_run es))).mul
      (GroupWhitening.measurable_logDet es).exp
  have hnonneg_pz : ∀ z, 0 ≤ p_z z := fun z =>
    mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  have hlint :
      (∫⁻ z, ENNReal.ofReal (p_z z) ∂volume) = ∫⁻ u, ENNReal.ofReal (p u) ∂volume := by
    have hrun := lintegral_mp_comp_run es hmp (fun u => ENNReal.ofReal (p u))
      (ENNReal.measurable_ofReal.comp hp_meas)
    rw [← hrun]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (hp_nonneg _)
  have hfin_orig : (∫⁻ u, ENNReal.ofReal (p u) ∂volume) < ∞ := by
    have hlt := hp_int.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hp_nonneg _)] using hlt
  have hint_pz : Integrable p_z volume := by
    refine ⟨hmeas_pz.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ z, ‖p_z z‖ₑ ∂volume) = ∫⁻ z, ENNReal.ofReal (p_z z) ∂volume :=
      lintegral_congr fun z => Real.eNorm_eq_ofReal (hnonneg_pz z)
    rw [heq, hlint]
    exact hfin_orig
  have hint_eq : (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_pz) hint_pz.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int.aestronglyMeasurable,
      hlint]
  exact ⟨hint_pz, hint_eq, congrArg Real.log hint_eq⟩

/-- Meng–Wong bridge identity (`BasinEvidence.log_mass_eq_bridge`) in frozen composite
`φ ∘ GroupWhitening.run es` coordinates for any Lebesgue-measure-preserving `φ`. -/
theorem bridge_mp_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    {φ : Vec d → Vec d} (hmp : MeasurePreserving φ volume volume)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((φ ∘ GroupWhitening.run es) w) * Real.exp (GroupWhitening.logDet es w))
        q_z c z *
        ((p ((φ ∘ GroupWhitening.run es) z) * Real.exp (GroupWhitening.logDet es z)) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((φ ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) := by
  intro p_z Z
  obtain ⟨hint, hmass, -⟩ := integral_mp_comp_run_eq es hmp hp_meas hp_nonneg hp_int
  have hpz_nonneg : ∀ z, 0 ≤ p_z z := fun z => mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  exact ⟨hint, hmass, BasinEvidence.log_mass_eq_bridge volume hpz_nonneg hq_z hc hZ hB⟩

end GenericComposition

/-! ## 5. `GroupWhitening` composed with `TriangularQuadLinearShear` -/

section TriangularQuadLinearShearComposition

variable {d : ℕ}

/-! ### 5a. Order `GroupWhitening.run es ∘ sh.apply` -/

/-- Exact composite inverse and global bijectivity for `GroupWhitening.run es ∘ sh.apply`
where `sh : TriangularQuadLinearShear d` satisfies `sh.Valid`. -/
theorem run_comp_triShear_inverse (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid) :
    (∀ z, (sh.inverse ∘ GroupWhitening.runInv es) ((GroupWhitening.run es ∘ sh.apply) z) = z) ∧
    (∀ x, (GroupWhitening.run es ∘ sh.apply) ((sh.inverse ∘ GroupWhitening.runInv es) x) = x) ∧
    Function.Bijective (GroupWhitening.run es ∘ sh.apply) :=
  ⟨inv_comp_run_comp es (sh.inverse_apply hv),
   run_comp_inv_comp es (sh.apply_inverse hv),
   bijective_run_comp es (sh.inverse_apply hv) (sh.apply_inverse hv)⟩

/-- Pushforward and total-mass preservation for `GroupWhitening.run es ∘ sh.apply`
(`TriangularQuadLinearShear`), with log-Jacobian `GroupWhitening.logDet es (sh.apply z)`. -/
theorem map_run_comp_triShear_base (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (GroupWhitening.run es ∘ sh.apply) (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))) =
      volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))) Set.univ =
      (volume.withDensity p) Set.univ :=
  map_run_comp_mp_base es (sh.measurePreserving_apply hv) p hp

/-- Exact total-mass, `∫⁻`, `ENNReal.log`, and `Real.log` invariance for
`GroupWhitening.run es ∘ sh.apply` (`TriangularQuadLinearShear`). -/
theorem totalMass_run_comp_triShear_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal :=
  totalMass_run_comp_mp_eq es (sh.measurePreserving_apply hv) p hp

/-- Bochner integrability and exact total-mass/log-evidence equality for
`GroupWhitening.run es ∘ sh.apply` (`TriangularQuadLinearShear`). -/
theorem integral_run_comp_triShear_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ sh.apply) z) *
      Real.exp (GroupWhitening.logDet es (sh.apply z))
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) :=
  integral_run_comp_mp_eq es (sh.measurePreserving_apply hv) hp_meas hp_nonneg hp_int

/-- Frozen-transport bridge identity (`BasinEvidence.log_mass_eq_bridge`) for
`GroupWhitening.run es ∘ sh.apply` (`TriangularQuadLinearShear`). -/
theorem bridge_in_frozen_transport_run_comp_triShear (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((GroupWhitening.run es ∘ sh.apply) w) *
          Real.exp (GroupWhitening.logDet es (sh.apply w))) q_z c z *
        ((p ((GroupWhitening.run es ∘ sh.apply) z) *
          Real.exp (GroupWhitening.logDet es (sh.apply z))) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ sh.apply) z) *
      Real.exp (GroupWhitening.logDet es (sh.apply z))
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) :=
  bridge_run_comp_mp es (sh.measurePreserving_apply hv) hp_meas hp_nonneg hp_int hZ hq_z hc hB

/-! ### 5b. Order `sh.apply ∘ GroupWhitening.run es` -/

/-- Exact composite inverse and global bijectivity for `sh.apply ∘ GroupWhitening.run es`
where `sh : TriangularQuadLinearShear d` satisfies `sh.Valid`. -/
theorem triShear_comp_run_inverse (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid) :
    (∀ z, (GroupWhitening.runInv es ∘ sh.inverse) ((sh.apply ∘ GroupWhitening.run es) z) = z) ∧
    (∀ x, (sh.apply ∘ GroupWhitening.run es) ((GroupWhitening.runInv es ∘ sh.inverse) x) = x) ∧
    Function.Bijective (sh.apply ∘ GroupWhitening.run es) :=
  ⟨inv_comp_mp_comp_run es (sh.inverse_apply hv),
   mp_comp_run_inv_comp es (sh.apply_inverse hv),
   bijective_mp_comp_run es (sh.inverse_apply hv) (sh.apply_inverse hv)⟩

/-- Pushforward and total-mass preservation for `sh.apply ∘ GroupWhitening.run es`
(`TriangularQuadLinearShear`), with log-Jacobian `GroupWhitening.logDet es z`. -/
theorem map_triShear_comp_run_base (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (sh.apply ∘ GroupWhitening.run es) (volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) =
      volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) Set.univ =
      (volume.withDensity p) Set.univ :=
  map_mp_comp_run_base es (sh.measurePreserving_apply hv) p hp

/-- Exact total-mass, `∫⁻`, `ENNReal.log`, and `Real.log` invariance for
`sh.apply ∘ GroupWhitening.run es` (`TriangularQuadLinearShear`). -/
theorem totalMass_triShear_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal :=
  totalMass_mp_comp_run_eq es (sh.measurePreserving_apply hv) p hp

/-- Bochner integrability and exact total-mass/log-evidence equality for
`sh.apply ∘ GroupWhitening.run es` (`TriangularQuadLinearShear`). -/
theorem integral_triShear_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((sh.apply ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) :=
  integral_mp_comp_run_eq es (sh.measurePreserving_apply hv) hp_meas hp_nonneg hp_int

/-- Frozen-transport bridge identity (`BasinEvidence.log_mass_eq_bridge`) for
`sh.apply ∘ GroupWhitening.run es` (`TriangularQuadLinearShear`). -/
theorem bridge_in_frozen_transport_triShear_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    (sh : TriangularQuadLinearShear d) (hv : sh.Valid)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((sh.apply ∘ GroupWhitening.run es) w) *
          Real.exp (GroupWhitening.logDet es w)) q_z c z *
        ((p ((sh.apply ∘ GroupWhitening.run es) z) *
          Real.exp (GroupWhitening.logDet es z)) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((sh.apply ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) :=
  bridge_mp_comp_run es (sh.measurePreserving_apply hv) hp_meas hp_nonneg hp_int hZ hq_z hc hB

end TriangularQuadLinearShearComposition

/-! ## 6. `GroupWhitening` composed with `PilotSpec.QuadraticShear` -/

section PilotQuadraticShearComposition

variable {d : ℕ}

/-! ### 6a. Order `GroupWhitening.run es ∘ sh.apply` -/

/-- Exact composite inverse and global bijectivity for `GroupWhitening.run es ∘ sh.apply`
where `sh : Cascade.QuadraticShear d` satisfies `sh.Valid`. -/
theorem run_comp_shear_inverse (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid) :
    (∀ z, (sh.inverse ∘ GroupWhitening.runInv es) ((GroupWhitening.run es ∘ sh.apply) z) = z) ∧
    (∀ x, (GroupWhitening.run es ∘ sh.apply) ((sh.inverse ∘ GroupWhitening.runInv es) x) = x) ∧
    Function.Bijective (GroupWhitening.run es ∘ sh.apply) :=
  ⟨inv_comp_run_comp es (Cascade.Shear.inverse_apply sh hv),
   run_comp_inv_comp es (Cascade.Shear.apply_inverse sh hv),
   bijective_run_comp es (Cascade.Shear.inverse_apply sh hv) (Cascade.Shear.apply_inverse sh hv)⟩

/-- Pushforward and total-mass preservation for `GroupWhitening.run es ∘ sh.apply`
(`Cascade.QuadraticShear`), with log-Jacobian `GroupWhitening.logDet es (sh.apply z)`. -/
theorem map_run_comp_shear_base (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (GroupWhitening.run es ∘ sh.apply) (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))) =
      volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))) Set.univ =
      (volume.withDensity p) Set.univ :=
  map_run_comp_mp_base es (QuadraticShear.measurePreserving_apply sh hv) p hp

/-- Exact total-mass, `∫⁻`, `ENNReal.log`, and `Real.log` invariance for
`GroupWhitening.run es ∘ sh.apply` (`Cascade.QuadraticShear`). -/
theorem totalMass_run_comp_shear_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((GroupWhitening.run es ∘ sh.apply) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es (sh.apply z)))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal :=
  totalMass_run_comp_mp_eq es (QuadraticShear.measurePreserving_apply sh hv) p hp

/-- Bochner integrability and exact total-mass/log-evidence equality for
`GroupWhitening.run es ∘ sh.apply` (`Cascade.QuadraticShear`). -/
theorem integral_run_comp_shear_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ sh.apply) z) *
      Real.exp (GroupWhitening.logDet es (sh.apply z))
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) :=
  integral_run_comp_mp_eq es (QuadraticShear.measurePreserving_apply sh hv) hp_meas hp_nonneg hp_int

/-- Frozen-transport bridge identity (`BasinEvidence.log_mass_eq_bridge`) for
`GroupWhitening.run es ∘ sh.apply` (`Cascade.QuadraticShear`). -/
theorem bridge_in_frozen_transport_comp_shear (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((GroupWhitening.run es ∘ sh.apply) w) *
          Real.exp (GroupWhitening.logDet es (sh.apply w))) q_z c z *
        ((p ((GroupWhitening.run es ∘ sh.apply) z) *
          Real.exp (GroupWhitening.logDet es (sh.apply z))) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((GroupWhitening.run es ∘ sh.apply) z) *
      Real.exp (GroupWhitening.logDet es (sh.apply z))
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) :=
  bridge_run_comp_mp es (QuadraticShear.measurePreserving_apply sh hv)
    hp_meas hp_nonneg hp_int hZ hq_z hc hB

/-! ### 6b. Order `sh.apply ∘ GroupWhitening.run es` -/

/-- Exact composite inverse and global bijectivity for `sh.apply ∘ GroupWhitening.run es`
where `sh : Cascade.QuadraticShear d` satisfies `sh.Valid`. -/
theorem shear_comp_run_inverse (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid) :
    (∀ z, (GroupWhitening.runInv es ∘ sh.inverse) ((sh.apply ∘ GroupWhitening.run es) z) = z) ∧
    (∀ x, (sh.apply ∘ GroupWhitening.run es) ((GroupWhitening.runInv es ∘ sh.inverse) x) = x) ∧
    Function.Bijective (sh.apply ∘ GroupWhitening.run es) :=
  ⟨inv_comp_mp_comp_run es (Cascade.Shear.inverse_apply sh hv),
   mp_comp_run_inv_comp es (Cascade.Shear.apply_inverse sh hv),
   bijective_mp_comp_run es (Cascade.Shear.inverse_apply sh hv) (Cascade.Shear.apply_inverse sh hv)⟩

/-- Pushforward and total-mass preservation for `sh.apply ∘ GroupWhitening.run es`
(`Cascade.QuadraticShear`), with log-Jacobian `GroupWhitening.logDet es z`. -/
theorem map_shear_comp_run_base (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (sh.apply ∘ GroupWhitening.run es) (volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) =
      volume.withDensity p ∧
    (volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))) Set.univ =
      (volume.withDensity p) Set.univ :=
  map_mp_comp_run_base es (QuadraticShear.measurePreserving_apply sh hv) p hp

/-- Exact total-mass, `∫⁻`, `ENNReal.log`, and `Real.log` invariance for
`sh.apply ∘ GroupWhitening.run es` (`Cascade.QuadraticShear`). -/
theorem totalMass_shear_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    (p : Vec d → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p ((sh.apply ∘ GroupWhitening.run es) z) *
        ENNReal.ofReal (Real.exp (GroupWhitening.logDet es z))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∂volume ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal :=
  totalMass_mp_comp_run_eq es (QuadraticShear.measurePreserving_apply sh hv) p hp

/-- Bochner integrability and exact total-mass/log-evidence equality for
`sh.apply ∘ GroupWhitening.run es` (`Cascade.QuadraticShear`). -/
theorem integral_shear_comp_run_eq (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    {p : Vec d → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    let p_z := fun z => p ((sh.apply ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) :=
  integral_mp_comp_run_eq es (QuadraticShear.measurePreserving_apply sh hv) hp_meas hp_nonneg hp_int

/-- Frozen-transport bridge identity (`BasinEvidence.log_mass_eq_bridge`) for
`sh.apply ∘ GroupWhitening.run es` (`Cascade.QuadraticShear`). -/
theorem bridge_in_frozen_transport_shear_comp_run (es : List (GroupWhitening.Edge (Fin d)))
    (sh : _root_.Cascade.QuadraticShear d) (hv : sh.Valid)
    {p q_z : Vec d → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p ((sh.apply ∘ GroupWhitening.run es) w) *
          Real.exp (GroupWhitening.logDet es w)) q_z c z *
        ((p ((sh.apply ∘ GroupWhitening.run es) z) *
          Real.exp (GroupWhitening.logDet es z)) /
          (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p ((sh.apply ∘ GroupWhitening.run es) z) *
      Real.exp (GroupWhitening.logDet es z)
    let Z := ∫ u, p u ∂volume
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) :=
  bridge_mp_comp_run es (QuadraticShear.measurePreserving_apply sh hv)
    hp_meas hp_nonneg hp_int hZ hq_z hc hB

end PilotQuadraticShearComposition

end Cascade.Transforms.ShearTransport
