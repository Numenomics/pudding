import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
# `NumenomicsPPL.V010EllipticalAsis` — Shifted Elliptical Slice & ASIS Interweaving

Formalizes the mathematical soundness invariants for `v0.10.0` Pillar 2 Part C:

## Section 1 — Shifted Elliptical Rotation Invariance (`ellipse_st`)
* `ellipseRot`, `shiftedEllipseRot` — standard and `μ`-shifted elliptical rotations
  `(x, ν) ↦ (μ + (x - μ) cos θ + ν sin θ, -(x - μ) sin θ + ν cos θ)`.
* `ellipseRot_zero`, `ellipseRot_add`, `ellipseRot_neg_inv`, `shiftedEllipseRot_zero`,
  `shiftedEllipseRot_add`, `shiftedEllipseRot_neg_inv` — exact `(ℝ, +)` group action.
* `ellipseRot_norm_sq_eq` — exact Euclidean norm-squared preservation `‖z'‖² + ‖ν'‖² = ‖z‖² + ‖ν‖²`.
* `ellipseRotMat`, `ellipseRotMat_mul`, `ellipseRotMat_orthogonal`, `ellipseRotMat_det` —
  explicit `2 × 2` block matrix representation on `Fin d ⊕ Fin d` proving orthogonality and
  unit determinant `det = 1`.
* `ellipseRotLin_det`, `ellipseRot_measurePreserving`, `shiftedEllipseRot_measurePreserving` —
  exact `LinearMap.det = 1` on `(Fin d → ℝ) × (Fin d → ℝ)` and Lebesgue volume preservation.
* `stdGaussProdMeasure`, `shiftedGaussJointMeasure`, `ellipseRot_preserves_stdGaussProd`,
  `shiftedEllipseRot_preserves_gaussJoint` — exact invariance of `N(μ, L Lᵀ) ⊗ N(0, L Lᵀ)` for
  any center `μ`, covariance factor `L`, and rotation angle `θ`.
* `shiftedEllipseRot_quadForm_eq`, `precGaussJointMeasure`,
  `shiftedEllipseRot_preserves_precGaussJoint` — exact quadratic-form and density-measure
  invariance for any symmetric precision matrix `P = Pᵀ` (covering GMRFs directly in precision
  parameterization).

## Section 2 — Elliptical Slice-Bracket Shrinkage Coupling & Discrete-Orbit Invariance
* `essShrink`, `essShrink_preserves_zero`, `essShrink_subset`, `essShrink_width_lt` — bracket
  nesting, `0`-containment, and strict width contraction for Murray–Adams–MacKay (2010) slice
  shrinkage.
* `essShrink_shift_equivariance`, `essShrinkSeq`, `essShrinkSeq_shift_equivariance` — exact
  reverse-angle bracket-coupling equivariance under shifting by `-θStar` whenever rejected
  proposals lie strictly outside the closed interval `[min 0 θStar, max 0 θStar]`.
* `discreteEllipseSliceKernel`, `discreteEllipseSliceKernel_row_sum`,
  `discreteEllipseSliceKernel_detailed_balance`, `discreteEllipseSliceKernel_invariant` —
  exact detailed balance and slice-measure invariance on any `N`-point discrete elliptical grid.

## Section 3 — ASIS Centered↔Non-Centered Interweaving Kernel Invariance
* `pushforwardKernel`, `asisInterweaveKernel`, `isMarkovKernel_pushforwardKernel`,
  `isMarkovKernel_asisInterweaveKernel`, `pushforwardKernel_apply` — pushforward kernel
  `T_* K_NC = det(T) ∘ₖ K_NC ∘ₖ det(T⁻¹)` and ASIS composition `K_C ∘ₖ (T_* K_NC)` across any
  measurable bijection `T : Y ≃ᵐ X`.
* `pushforwardKernel_invariant`, `asisInterweaveKernel_invariant`,
  `asisInterweaveKernel_rev_invariant`, `asisInterweaveKernel_soundRewrite`,
  `asisInterweaveKernel_iter_invariant` — exact `Measure.bind` invariance of `T_* K_NC`,
  `K_C ∘ₖ (T_* K_NC)`, `(T_* K_NC) ∘ₖ K_C`, `SoundRewrite` packaging, and `n`-step iteration.
* `affineNonCenterEquiv`, `affineNonCenter_asis_invariant` — concrete instantiation on the
  affine non-centering bijection `z ↦ μ + σ • z` (`σ ≠ 0`) on `Fin d → ℝ`.

**Modeling boundary:** Section 1 and Section 3 prove exact measure-theoretic invariance (`Measure.map`
and `Measure.bind`). Section 2 proves the bracket-shrinkage invariants and reverse-angle coupling
equivariance for Murray–Adams–MacKay (2010) shrinkage together with exact detailed balance and
slice invariance on a finite discrete `N`-point elliptical orbit (rather than a continuous-angle
stopping-time rejection-loop kernel).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Shifted Elliptical Rotation Invariance (`ellipse_st`) -/

/-- Standard elliptical rotation `R_θ(z, ν) = (z cos θ + ν sin θ, -z sin θ + ν cos θ)` on
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
def ellipseRot {d : ℕ} (θ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => zν.1 i * Real.cos θ + zν.2 i * Real.sin θ,
   fun i => -zν.1 i * Real.sin θ + zν.2 i * Real.cos θ)

/-- `μ`-shifted elliptical rotation
`(x, ν) ↦ (μ + (x - μ) cos θ + ν sin θ, -(x - μ) sin θ + ν cos θ)`. -/
def shiftedEllipseRot {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => μ i + (xν.1 i - μ i) * Real.cos θ + xν.2 i * Real.sin θ,
   fun i => -(xν.1 i - μ i) * Real.sin θ + xν.2 i * Real.cos θ)

theorem ellipseRot_zero {d : ℕ} (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot 0 zν = zν := by
  rcases zν with ⟨z, ν⟩
  ext i <;> simp [ellipseRot]

theorem ellipseRot_add {d : ℕ} (θ₁ θ₂ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot θ₂ (ellipseRot θ₁ zν) = ellipseRot (θ₁ + θ₂) zν := by
  rcases zν with ⟨z, ν⟩
  ext i <;> simp only [ellipseRot, Real.cos_add, Real.sin_add] <;> ring

theorem ellipseRot_neg_inv {d : ℕ} (θ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot (-θ) (ellipseRot θ zν) = zν := by
  rw [ellipseRot_add, add_neg_cancel, ellipseRot_zero]

theorem shiftedEllipseRot_zero {d : ℕ} (μ : Fin d → ℝ) (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ 0 xν = xν := by
  rcases xν with ⟨x, ν⟩
  ext i <;> simp [shiftedEllipseRot]

theorem shiftedEllipseRot_add {d : ℕ} (μ : Fin d → ℝ) (θ₁ θ₂ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ θ₂ (shiftedEllipseRot μ θ₁ xν) = shiftedEllipseRot μ (θ₁ + θ₂) xν := by
  rcases xν with ⟨x, ν⟩
  ext i <;> simp only [shiftedEllipseRot, Real.cos_add, Real.sin_add] <;> ring

theorem shiftedEllipseRot_neg_inv {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ (-θ) (shiftedEllipseRot μ θ xν) = xν := by
  rw [shiftedEllipseRot_add, add_neg_cancel, shiftedEllipseRot_zero]

/-- **Exact Euclidean Norm-Squared Preservation of `ellipseRot`:**
`‖z'‖² + ‖ν'‖² = ‖z‖² + ‖ν‖²`. -/
theorem ellipseRot_norm_sq_eq {d : ℕ} (θ : ℝ) (z ν : Fin d → ℝ) :
    (∑ i : Fin d, (ellipseRot θ (z, ν)).1 i ^ 2) +
      (∑ i : Fin d, (ellipseRot θ (z, ν)).2 i ^ 2) =
    (∑ i : Fin d, z i ^ 2) + (∑ i : Fin d, ν i ^ 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [ellipseRot]
  linear_combination (z i ^ 2 + ν i ^ 2) * htrig

/-- Explicit `2 × 2` block matrix representation of `ellipseRot θ` on `Fin d ⊕ Fin d`. -/
def ellipseRotMat (d : ℕ) (θ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Real.cos θ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.sin θ • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((-Real.sin θ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.cos θ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem ellipseRotMat_mul (d : ℕ) (θ₁ θ₂ : ℝ) :
    ellipseRotMat d θ₁ * ellipseRotMat d θ₂ = ellipseRotMat d (θ₁ + θ₂) := by
  unfold ellipseRotMat
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Real.cos_add]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Real.sin_add]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Real.sin_add]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Real.cos_add]
    ring

theorem ellipseRotMat_orthogonal (d : ℕ) (θ : ℝ) :
    ellipseRotMat d θ * (ellipseRotMat d θ)ᵀ = 1 := by
  have htr : (ellipseRotMat d θ)ᵀ = ellipseRotMat d (-θ) := by
    unfold ellipseRotMat
    rw [Matrix.fromBlocks_transpose]
    simp [Matrix.transpose_smul, Matrix.transpose_one, Real.cos_neg, Real.sin_neg]
  rw [htr, ellipseRotMat_mul, add_neg_cancel]
  unfold ellipseRotMat
  simp [Real.cos_zero, Real.sin_zero, Matrix.fromBlocks_one]

/-- **Exact Unit Determinant of the Elliptical Rotation Block Matrix:**
`det (ellipseRotMat d θ) = 1` (and `|det (ellipseRotMat d θ)| = 1`). -/
theorem ellipseRotMat_det (d : ℕ) (θ : ℝ) :
    (ellipseRotMat d θ).det = 1 := by
  have hsq : (ellipseRotMat d θ).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (ellipseRotMat_orthogonal d θ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  have hnonneg : 0 ≤ (ellipseRotMat d θ).det := by
    have hhalf : ellipseRotMat d θ = ellipseRotMat d (θ / 2) * ellipseRotMat d (θ / 2) := by
      rw [ellipseRotMat_mul, add_halves]
    rw [hhalf, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

/-- Linear-map view of `ellipseRot θ` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
def ellipseRotLin (d : ℕ) (θ : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) where
  toFun := ellipseRot θ
  map_add' p q := by
    rcases p with ⟨z₁, ν₁⟩; rcases q with ⟨z₂, ν₂⟩
    ext i <;> simp only [ellipseRot, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  map_smul' c p := by
    rcases p with ⟨z, ν⟩
    ext i <;> simp only [ellipseRot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

private def flipSndLin (d : ℕ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) where
  toFun p := (p.1, -p.2)
  map_add' p q := by
    rcases p with ⟨z₁, ν₁⟩; rcases q with ⟨z₂, ν₂⟩
    ext i
    · rfl
    · simp only [Prod.snd_add, Pi.neg_apply, Pi.add_apply]; ring
  map_smul' c p := by
    rcases p with ⟨z, ν⟩
    ext i
    · rfl
    · simp only [Prod.smul_snd, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **Exact Linear-Map Determinant on `(Fin d → ℝ) × (Fin d → ℝ)`:**
`LinearMap.det (ellipseRotLin d θ) = 1`. -/
theorem ellipseRotLin_det (d : ℕ) (θ : ℝ) :
    LinearMap.det (ellipseRotLin d θ) = 1 := by
  have hcomp : ∀ α β : ℝ,
      ellipseRotLin d β ∘ₗ ellipseRotLin d α = ellipseRotLin d (α + β) := fun α β =>
    LinearMap.ext fun p => ellipseRot_add α β p
  have hzero : ellipseRotLin d 0 = LinearMap.id :=
    LinearMap.ext fun p => ellipseRot_zero p
  have hJsq : flipSndLin d ∘ₗ flipSndLin d = LinearMap.id :=
    LinearMap.ext fun ⟨z, ν⟩ => by
      change (z, -(-ν)) = (z, ν)
      simp
  have hJconj : flipSndLin d ∘ₗ ellipseRotLin d θ ∘ₗ flipSndLin d = ellipseRotLin d (-θ) :=
    LinearMap.ext fun ⟨z, ν⟩ => by
      ext i
      · simp only [LinearMap.comp_apply, flipSndLin, ellipseRotLin, LinearMap.coe_mk,
          AddHom.coe_mk, ellipseRot, Pi.neg_apply, Real.cos_neg, Real.sin_neg]
        ring
      · simp only [LinearMap.comp_apply, flipSndLin, ellipseRotLin, LinearMap.coe_mk,
          AddHom.coe_mk, ellipseRot, Pi.neg_apply, Real.cos_neg, Real.sin_neg]
        ring
  have hdetJsq : LinearMap.det (flipSndLin d) * LinearMap.det (flipSndLin d) = 1 := by
    rw [← LinearMap.det_comp, hJsq, LinearMap.det_id]
  have hdetNeg : LinearMap.det (ellipseRotLin d (-θ)) = LinearMap.det (ellipseRotLin d θ) := by
    rw [← hJconj, LinearMap.det_comp, LinearMap.det_comp]
    have : LinearMap.det (flipSndLin d) *
        (LinearMap.det (ellipseRotLin d θ) * LinearMap.det (flipSndLin d)) =
        (LinearMap.det (flipSndLin d) * LinearMap.det (flipSndLin d)) *
          LinearMap.det (ellipseRotLin d θ) := by ring
    rw [this, hdetJsq, one_mul]
  have hsq : LinearMap.det (ellipseRotLin d θ) ^ 2 = 1 := by
    have h1 : LinearMap.det (ellipseRotLin d (-θ)) * LinearMap.det (ellipseRotLin d θ) = 1 := by
      rw [← LinearMap.det_comp, hcomp, add_neg_cancel, hzero, LinearMap.det_id]
    rw [hdetNeg] at h1
    simpa [sq] using h1
  have hnonneg : 0 ≤ LinearMap.det (ellipseRotLin d θ) := by
    have hhalf : ellipseRotLin d θ = ellipseRotLin d (θ / 2) ∘ₗ ellipseRotLin d (θ / 2) := by
      rw [hcomp, add_halves]
    rw [hhalf, LinearMap.det_comp]
    exact mul_self_nonneg _
  nlinarith

private lemma measurable_ellipseRot {d : ℕ} (θ : ℝ) : Measurable (ellipseRot (d := d) θ) := by
  refine (measurable_pi_iff.mpr fun i => ?_).prodMk (measurable_pi_iff.mpr fun i => ?_)
  · exact (((measurable_pi_apply i).comp measurable_fst).mul measurable_const).add
      (((measurable_pi_apply i).comp measurable_snd).mul measurable_const)
  · exact ((((measurable_pi_apply i).comp measurable_fst).neg).mul measurable_const).add
      (((measurable_pi_apply i).comp measurable_snd).mul measurable_const)

private lemma measurable_shiftedEllipseRot {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ) :
    Measurable (shiftedEllipseRot μ θ) := by
  refine (measurable_pi_iff.mpr fun i => ?_).prodMk (measurable_pi_iff.mpr fun i => ?_)
  · exact (measurable_const.add
      ((((measurable_pi_apply i).comp measurable_fst).sub measurable_const).mul
        measurable_const)).add
      (((measurable_pi_apply i).comp measurable_snd).mul measurable_const)
  · exact (((((measurable_pi_apply i).comp measurable_fst).sub measurable_const).neg).mul
        measurable_const).add
      (((measurable_pi_apply i).comp measurable_snd).mul measurable_const)

/-- **Lebesgue Volume Preservation of `ellipseRot θ`:**
`ellipseRot θ` preserves `volume.prod volume` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem ellipseRot_measurePreserving {d : ℕ} (θ : ℝ) :
    MeasurePreserving (ellipseRot (d := d) θ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)
  have hmat_det : LinearMap.det (ellipseRotMat d θ).mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin, ellipseRotMat_det]
    exact one_ne_zero
  have hmat_meas : Measurable (ellipseRotMat d θ).mulVecLin := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun v : Fin d ⊕ Fin d → ℝ => ∑ j, ellipseRotMat d θ i j * v j)
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)
  have hmat_mp : MeasurePreserving (ellipseRotMat d θ).mulVecLin
      (volume : Measure (Fin d ⊕ Fin d → ℝ)) (volume : Measure (Fin d ⊕ Fin d → ℝ)) := by
    refine ⟨hmat_meas, ?_⟩
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Fin d ⊕ Fin d → ℝ)) hmat_det
    rw [Matrix.det_mulVecLin, ellipseRotMat_det, inv_one, abs_one, ENNReal.ofReal_one,
      one_smul] at h
    exact h
  have hcomp : ellipseRot (d := d) θ = e ∘ (ellipseRotMat d θ).mulVecLin ∘ e.symm := by
    funext ⟨z, ν⟩
    ext i
    · change z i * Real.cos θ + ν i * Real.sin θ =
        ((ellipseRotMat d θ) *ᵥ (e.symm (z, ν))) (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ellipseRotMat,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change z i * Real.cos θ + ν i * Real.sin θ = Real.cos θ * z i + Real.sin θ * ν i
      ring
    · change -z i * Real.sin θ + ν i * Real.cos θ =
        ((ellipseRotMat d θ) *ᵥ (e.symm (z, ν))) (Sum.inr i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ellipseRotMat,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change -z i * Real.sin θ + ν i * Real.cos θ = (-Real.sin θ) * z i + Real.cos θ * ν i
      ring
  have hvol : ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) =
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) :=
    (Measure.volume_eq_prod (Fin d → ℝ) (Fin d → ℝ)).symm
  rw [hcomp, hvol]
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).comp
    (hmat_mp.comp (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin d => ℝ)))

/-- **Lebesgue Volume Preservation of `shiftedEllipseRot μ θ`:**
`shiftedEllipseRot μ θ` preserves `volume.prod volume` for every center `μ : Fin d → ℝ`. -/
theorem shiftedEllipseRot_measurePreserving {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ) :
    MeasurePreserving (shiftedEllipseRot μ θ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  let tFwd : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun p => p + (μ, 0)
  let tBwd : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun p => p + (-μ, 0)
  have hcomp : shiftedEllipseRot μ θ = tFwd ∘ ellipseRot θ ∘ tBwd := by
    funext ⟨x, ν⟩
    ext i
    · simp only [Function.comp_apply, shiftedEllipseRot, ellipseRot, tFwd, tBwd,
        Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero]
      ring
    · simp only [Function.comp_apply, shiftedEllipseRot, ellipseRot, tFwd, tBwd,
        Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero]
      ring
  rw [hcomp]
  have hmp1 : MeasurePreserving tFwd
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) :=
    measurePreserving_add_right _ (μ, 0)
  have hmp2 : MeasurePreserving tBwd
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) :=
    measurePreserving_add_right _ (-μ, 0)
  exact hmp1.comp ((ellipseRot_measurePreserving θ).comp hmp2)

/-- Standard product Gaussian density `(2π)^{-d} exp(-½ (‖z‖² + ‖ν‖²))` on
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
def stdGaussProdPdf (d : ℕ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((2 * Real.pi) ^ (-(d : ℤ)) *
      Real.exp (-(1 / 2 : ℝ) * ((∑ i : Fin d, zν.1 i ^ 2) + (∑ i : Fin d, zν.2 i ^ 2))))

/-- Standard joint Gaussian measure `N(0, I_d) ⊗ N(0, I_d)` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
def stdGaussProdMeasure (d : ℕ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))).withDensity
    (stdGaussProdPdf d)

/-- Affine pushforward map `(z, ν) ↦ (μ + L *ᵥ z, L *ᵥ ν)` generating `N(μ, L Lᵀ) ⊗ N(0, L Lᵀ)`. -/
def affineGaussFactorMap {d : ℕ} (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (zν : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (μ + L *ᵥ zν.1, L *ᵥ zν.2)

/-- Factored joint Gaussian measure `N(μ, L Lᵀ) ⊗ N(0, L Lᵀ)` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
def shiftedGaussJointMeasure {d : ℕ} (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (stdGaussProdMeasure d).map (affineGaussFactorMap μ L)

private lemma measurable_affineGaussFactorMap {d : ℕ} (μ : Fin d → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (affineGaussFactorMap μ L) := by
  have hmul : Measurable (fun v : Fin d → ℝ => L *ᵥ v) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun v : Fin d → ℝ => ∑ j : Fin d, L i j * v j)
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)
  exact (measurable_const.add (hmul.comp measurable_fst)).prodMk (hmul.comp measurable_snd)

/-- **Exact Invariance of `N(0, I_d) ⊗ N(0, I_d)` under `ellipseRot θ`:** -/
theorem ellipseRot_preserves_stdGaussProd {d : ℕ} (θ : ℝ) :
    (stdGaussProdMeasure d).map (ellipseRot (d := d) θ) = stdGaussProdMeasure d := by
  ext s hs
  unfold stdGaussProdMeasure
  have hmeas : Measurable (ellipseRot (d := d) θ) := measurable_ellipseRot θ
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hinv_mp := ellipseRot_measurePreserving (d := d) (-θ)
  have hpdf_inv : ∀ p, stdGaussProdPdf d (ellipseRot θ p) = stdGaussProdPdf d p := by
    rintro ⟨z, ν⟩
    unfold stdGaussProdPdf
    rw [ellipseRot_norm_sq_eq θ z ν]
  have hpre : ∫⁻ p in ellipseRot θ ⁻¹' s, stdGaussProdPdf d p
      ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) =
      ∫⁻ p in ellipseRot θ ⁻¹' s, stdGaussProdPdf d (ellipseRot θ p)
      ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
    refine setLIntegral_congr_fun (hmeas hs) fun p _ => (hpdf_inv p).symm
  rw [hpre]
  have hmp := ellipseRot_measurePreserving (d := d) θ
  have hmeas_pdf : Measurable (stdGaussProdPdf d) := by
    unfold stdGaussProdPdf
    refine ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp ?_))
    exact measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp measurable_fst).pow_const 2).add
        (Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp measurable_snd).pow_const 2))
  rw [← setLIntegral_map hs hmeas_pdf hmeas, hmp.map_eq]

/-- **Exact Invariance of the Factored Joint Gaussian `N(μ, L Lᵀ) ⊗ N(0, L Lᵀ)` under
`shiftedEllipseRot μ θ`:** holds for every center `μ`, covariance factor `L` (including SPD
`Σ = L Lᵀ`), and angle `θ : ℝ`. -/
theorem shiftedEllipseRot_preserves_gaussJoint {d : ℕ}
    (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) :
    (shiftedGaussJointMeasure μ L).map (shiftedEllipseRot μ θ) =
      shiftedGaussJointMeasure μ L := by
  unfold shiftedGaussJointMeasure
  have hmeas_aff := measurable_affineGaussFactorMap μ L
  have hmeas_rot := measurable_shiftedEllipseRot μ θ
  have hequiv : shiftedEllipseRot μ θ ∘ affineGaussFactorMap μ L =
      affineGaussFactorMap μ L ∘ ellipseRot θ := by
    funext ⟨z, ν⟩
    ext i
    · simp only [Function.comp_apply, shiftedEllipseRot, affineGaussFactorMap, ellipseRot,
        Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsub : μ i + (∑ j : Fin d, L i j * z j) - μ i = ∑ j : Fin d, L i j * z j := by ring
      rw [hsub, add_assoc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [Function.comp_apply, shiftedEllipseRot, affineGaussFactorMap, ellipseRot,
        Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsub : μ i + (∑ j : Fin d, L i j * z j) - μ i = ∑ j : Fin d, L i j * z j := by ring
      rw [hsub, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [Measure.map_map hmeas_rot hmeas_aff, hequiv,
    ← Measure.map_map hmeas_aff (measurable_ellipseRot θ), ellipseRot_preserves_stdGaussProd]

/-- **Precision-Matrix Quadratic-Form Invariance under `shiftedEllipseRot μ θ`:**
For any symmetric precision matrix `P` (`Pᵀ = P`, e.g., `P = Σ⁻¹` of a GMRF),
`(x' - μ)ᵀ P (x' - μ) + ν'ᵀ P ν' = (x - μ)ᵀ P (x - μ) + νᵀ P ν`. -/
theorem shiftedEllipseRot_quadForm_eq {d : ℕ} (μ : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (θ : ℝ) (x ν : Fin d → ℝ) :
    let p' := shiftedEllipseRot μ θ (x, ν)
    (p'.1 - μ) ⬝ᵥ (P *ᵥ (p'.1 - μ)) + p'.2 ⬝ᵥ (P *ᵥ p'.2) =
      (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) + ν ⬝ᵥ (P *ᵥ ν) := by
  intro p'
  set u : Fin d → ℝ := x - μ
  have hu' : p'.1 - μ = Real.cos θ • u + Real.sin θ • ν := by
    ext i
    simp only [p', shiftedEllipseRot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    ring
  have hν' : p'.2 = (-Real.sin θ) • u + Real.cos θ • ν := by
    ext i
    simp only [p', shiftedEllipseRot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    ring
  have hcross : ν ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ ν) := by
    calc
      ν ⬝ᵥ (P *ᵥ u) = (ν ᵥ* P) ⬝ᵥ u := dotProduct_mulVec ν P u
      _ = (Pᵀ *ᵥ ν) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
      _ = (P *ᵥ ν) ⬝ᵥ u := by rw [hPsym]
      _ = u ⬝ᵥ (P *ᵥ ν) := dotProduct_comm _ _
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hu', hν']
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
  linear_combination (u ⬝ᵥ (P *ᵥ u) + ν ⬝ᵥ (P *ᵥ ν)) * htrig

/-- Density-defined joint Gaussian measure in precision form for symmetric `P = Σ⁻¹`
and scalar prefactor `c`: `c * exp(-½ ((x - μ)ᵀ P (x - μ) + νᵀ P ν))`. -/
def precGaussJointMeasure {d : ℕ} (μ : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))).withDensity
    (fun p => ENNReal.ofReal
      (c * Real.exp (-(1 / 2 : ℝ) *
        ((p.1 - μ) ⬝ᵥ (P *ᵥ (p.1 - μ)) + p.2 ⬝ᵥ (P *ᵥ p.2)))))

/-- **Precision-Parameterized Quadratic-Exponential Measure Invariance (GMRFs):**
For any symmetric matrix `P = Pᵀ`, center `μ`, real scalar `c`, and angle `θ`,
`shiftedEllipseRot μ θ` preserves `precGaussJointMeasure μ P c`. (Interpreting this measure
as a normalized joint Gaussian probability measure additionally requires positive definiteness
of `P` and the matching normalization constant `c`.) -/
theorem shiftedEllipseRot_preserves_precGaussJoint {d : ℕ} (μ : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (c θ : ℝ) :
    (precGaussJointMeasure μ P c).map (shiftedEllipseRot μ θ) =
      precGaussJointMeasure μ P c := by
  ext s hs
  unfold precGaussJointMeasure
  set pdf : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (c * Real.exp (-(1 / 2 : ℝ) *
      ((p.1 - μ) ⬝ᵥ (P *ᵥ (p.1 - μ)) + p.2 ⬝ᵥ (P *ᵥ p.2))))
  have hmeas_rot := measurable_shiftedEllipseRot μ θ
  have hmeas_quad : Measurable (fun v : Fin d → ℝ => v ⬝ᵥ (P *ᵥ v)) := by
    change Measurable (fun v : Fin d → ℝ => ∑ i : Fin d, v i * (∑ j : Fin d, P i j * v j))
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_pi_apply i).mul
        (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j))
  have hmeas_pdf : Measurable pdf := by
    refine ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp ?_))
    exact measurable_const.mul
      ((hmeas_quad.comp (measurable_fst.sub measurable_const)).add
        (hmeas_quad.comp measurable_snd))
  have hpdf_inv : ∀ p, pdf (shiftedEllipseRot μ θ p) = pdf p := by
    rintro ⟨x, ν⟩
    dsimp only [pdf]
    rw [shiftedEllipseRot_quadForm_eq μ P hPsym θ x ν]
  rw [Measure.map_apply hmeas_rot hs, withDensity_apply _ (hmeas_rot hs), withDensity_apply _ hs]
  have hpre : ∫⁻ p in shiftedEllipseRot μ θ ⁻¹' s, pdf p
      ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) =
      ∫⁻ p in shiftedEllipseRot μ θ ⁻¹' s, pdf (shiftedEllipseRot μ θ p)
      ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) :=
    setLIntegral_congr_fun (hmeas_rot hs) fun p _ => (hpdf_inv p).symm
  rw [hpre, ← setLIntegral_map hs hmeas_pdf hmeas_rot,
    (shiftedEllipseRot_measurePreserving μ θ).map_eq]

/-! ## Section 2: Elliptical Slice-Bracket Shrinkage Coupling & Discrete-Orbit Invariance -/

/-- Murray–Adams–MacKay (2010) elliptical slice bracket shrinkage update:
shrinks `[a, b]` toward `0` upon rejecting proposal angle `φ`. -/
def essShrink (a b φ : ℝ) : ℝ × ℝ :=
  if φ < 0 then (φ, b) else (a, φ)

/-- Multi-step bracket shrinkage over a sequence of rejected proposal angles `φs`. -/
def essShrinkSeq (a b : ℝ) : List ℝ → ℝ × ℝ
  | [] => (a, b)
  | φ :: rest =>
    let ab' := essShrink a b φ
    essShrinkSeq ab'.1 ab'.2 rest

theorem essShrink_preserves_zero {a b φ : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (essShrink a b φ).1 ≤ 0 ∧ 0 ≤ (essShrink a b φ).2 := by
  unfold essShrink
  split_ifs with h
  · exact ⟨h.le, hb⟩
  · exact ⟨ha, not_lt.mp h⟩

theorem essShrink_subset {a b φ : ℝ} (ha : a ≤ φ) (hb : φ ≤ b) :
    a ≤ (essShrink a b φ).1 ∧ (essShrink a b φ).2 ≤ b := by
  unfold essShrink
  split_ifs
  · exact ⟨ha, le_rfl⟩
  · exact ⟨le_rfl, hb⟩

theorem essShrink_width_lt {a b φ : ℝ} (ha : a < φ) (hb : φ < b) :
    (essShrink a b φ).2 - (essShrink a b φ).1 < b - a := by
  unfold essShrink
  split_ifs <;> linarith

/-- **Exact Reverse-Angle Bracket-Coupling Equivariance (Single Step):**
Whenever a rejected angle `φ` lies strictly outside the closed interval `[min 0 θStar, max 0 θStar]`
(`φ < min 0 θStar ∨ max 0 θStar < φ`), shrinking the reverse bracket `[a - θStar, b - θStar]`
at `φ - θStar` yields the exact `-θStar`-shifted forward shrunken bracket. -/
theorem essShrink_shift_equivariance (a b θStar φ : ℝ)
    (hout : φ < min 0 θStar ∨ max 0 θStar < φ) :
    essShrink (a - θStar) (b - θStar) (φ - θStar) =
      ((essShrink a b φ).1 - θStar, (essShrink a b φ).2 - θStar) := by
  unfold essShrink
  rcases hout with hlt | hgt
  · have h1 : φ < 0 := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : φ - θStar < 0 := sub_lt_zero.mpr (lt_of_lt_of_le hlt (min_le_right _ _))
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (φ < 0) := not_lt.mpr (le_trans (le_max_left _ _) hgt.le)
    have h2 : ¬ (φ - θStar < 0) :=
      not_lt.mpr (sub_nonneg.mpr (le_trans (le_max_right _ _) hgt.le))
    simp only [h1, h2, ↓reduceIte]

/-- **Multi-Step Elliptical Slice Bracket-Coupling Equivariance:**
For any sequence of rejected angles `φs` all lying outside `[min 0 θStar, max 0 θStar]`,
shifting the initial bracket and every rejected angle by `-θStar` yields the exact
`-θStar`-shifted final bracket, while evaluating identical elliptical orbit states
`shiftedEllipseRot μ (φ - θStar) (shiftedEllipseRot μ θStar z) = shiftedEllipseRot μ φ z`. -/
theorem essShrinkSeq_shift_equivariance {d : ℕ} (μ : Fin d → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (a b θStar : ℝ) (φs : List ℝ)
    (hout : ∀ φ ∈ φs, φ < min 0 θStar ∨ max 0 θStar < φ) :
    essShrinkSeq (a - θStar) (b - θStar) (φs.map (fun φ => φ - θStar)) =
      ((essShrinkSeq a b φs).1 - θStar, (essShrinkSeq a b φs).2 - θStar) ∧
    ∀ φ ∈ φs,
      shiftedEllipseRot μ (φ - θStar) (shiftedEllipseRot μ θStar z) =
        shiftedEllipseRot μ φ z := by
  constructor
  · induction φs generalizing a b with
    | nil => simp [essShrinkSeq]
    | cons φ rest ih =>
      have hφ : φ < min 0 θStar ∨ max 0 θStar < φ := hout φ (by simp)
      have hrest : ∀ ψ ∈ rest, ψ < min 0 θStar ∨ max 0 θStar < ψ :=
        fun ψ hψ => hout ψ (by simp [hψ])
      simp only [List.map_cons, essShrinkSeq]
      rw [essShrink_shift_equivariance a b θStar φ hφ]
      exact ih (essShrink a b φ).1 (essShrink a b φ).2 hrest
  · intro φ _
    rw [shiftedEllipseRot_add]
    have hsum : θStar + (φ - θStar) = φ := by ring
    rw [hsum]

/-- Uniform discrete-orbit elliptical slice transition kernel on `N` equally spaced angles
`Fin N` with decidable slice predicate `inSlice : Fin N → Prop`: from any state `i`, if `inSlice`
is nonempty on the orbit, transitions uniformly to `{j | inSlice j}` (and stays at `i` if empty). -/
def discreteEllipseSliceKernel {N : ℕ} (inSlice : Fin N → Prop) [DecidablePred inSlice]
    (i j : Fin N) : ℝ :=
  let count : ℝ := ((Finset.univ.filter inSlice).card : ℝ)
  if count = 0 then (if i = j then 1 else 0)
  else if inSlice j then 1 / count else 0

theorem discreteEllipseSliceKernel_row_sum {N : ℕ} (inSlice : Fin N → Prop) [DecidablePred inSlice]
    (i : Fin N) :
    ∑ j : Fin N, discreteEllipseSliceKernel inSlice i j = 1 := by
  unfold discreteEllipseSliceKernel
  set c : ℝ := ((Finset.univ.filter inSlice).card : ℝ)
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change c * (1 / c) = 1
    field_simp [hc]

/-- **Exact Detailed Balance of the Discrete-Orbit Elliptical Slice Kernel:**
With slice indicator weights `w i = if inSlice i then 1 else 0`,
`w i * K i j = w j * K j i` for all `i, j : Fin N`. -/
theorem discreteEllipseSliceKernel_detailed_balance {N : ℕ}
    (inSlice : Fin N → Prop) [DecidablePred inSlice] (i j : Fin N) :
    (if inSlice i then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice i j =
      (if inSlice j then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice j i := by
  unfold discreteEllipseSliceKernel
  set c : ℝ := ((Finset.univ.filter inSlice).card : ℝ)
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, mul_zero]
  · simp only [hc, ↓reduceIte]
    by_cases hi : inSlice i <;> by_cases hj : inSlice j <;> simp [hi, hj]

/-- **Exact Slice-Measure Invariance of the Discrete-Orbit Elliptical Slice Kernel:**
`∑ i, w i * K i j = w j` for `w i = if inSlice i then 1 else 0`. -/
theorem discreteEllipseSliceKernel_invariant {N : ℕ}
    (inSlice : Fin N → Prop) [DecidablePred inSlice] (j : Fin N) :
    ∑ i : Fin N, (if inSlice i then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice i j =
      if inSlice j then (1 : ℝ) else 0 := by
  have hdb : ∀ i : Fin N,
      (if inSlice i then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice i j =
        (if inSlice j then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice j i :=
    fun i => discreteEllipseSliceKernel_detailed_balance inSlice i j
  simp_rw [hdb, ← Finset.mul_sum, discreteEllipseSliceKernel_row_sum, mul_one]

/-! ## Section 3: ASIS Centered↔Non-Centered Interweaving Kernel Invariance -/

/-- Pushforward of a non-centered Markov kernel `K : Kernel Y Y` along a measurable bijection
`T : Y ≃ᵐ X`: `T_* K = det(T) ∘ₖ K ∘ₖ det(T.symm)`. -/
def pushforwardKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) : Kernel X X :=
  (Kernel.deterministic T T.measurable) ∘ₖ (K ∘ₖ Kernel.deterministic T.symm T.symm.measurable)

/-- ASIS interweaving kernel on centered coordinates `X`: applies the pushed-forward
non-centered update `T_* K_NC` followed by the centered update `K_C`. -/
def asisInterweaveKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K_C : Kernel X X) (K_NC : Kernel Y Y) : Kernel X X :=
  K_C ∘ₖ pushforwardKernel T K_NC

/-- `n`-step iterated Markov kernel composition (`K^[n]`). -/
def iterKernel {X : Type*} [MeasurableSpace X] (K : Kernel X X) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n + 1 => K ∘ₖ iterKernel K n

theorem isMarkovKernel_pushforwardKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) [IsMarkovKernel K] :
    IsMarkovKernel (pushforwardKernel T K) := by
  unfold pushforwardKernel
  infer_instance

theorem isMarkovKernel_asisInterweaveKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K_C : Kernel X X) (K_NC : Kernel Y Y)
    [IsMarkovKernel K_C] [IsMarkovKernel K_NC] :
    IsMarkovKernel (asisInterweaveKernel T K_C K_NC) := by
  have := isMarkovKernel_pushforwardKernel T K_NC
  unfold asisInterweaveKernel
  infer_instance

private lemma measure_bind_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (K₂ : Kernel Y Z) (K₁ : Kernel X Y) :
    μ.bind (K₂ ∘ₖ K₁) = (μ.bind K₁).bind K₂ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.lintegral_bind (Kernel.aemeasurable _) (K₂.measurable_coe hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Kernel.comp_apply' _ _ _ hs]

private lemma measure_bind_deterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (hf : Measurable f) :
    μ.bind (Kernel.deterministic f hf) = μ.map f := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hf hs]
  simp only [Kernel.deterministic_apply hf, Measure.dirac_apply' _ hs]
  rw [← lintegral_indicator_one (hf hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : f x ∈ s <;> simp [hx]

/-- Pointwise evaluation of `pushforwardKernel`: `(pushforwardKernel T K) x = (K (T.symm x)).map T`. -/
theorem pushforwardKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) (x : X) :
    pushforwardKernel T K x = (K (T.symm x)).map T := by
  have h1 : (K ∘ₖ Kernel.deterministic T.symm T.symm.measurable) x = K (T.symm x) := by
    ext A hA
    rw [Kernel.comp_apply' _ _ _ hA, Kernel.deterministic_apply T.symm.measurable,
      lintegral_dirac' _ (K.measurable_coe hA)]
  ext s hs
  unfold pushforwardKernel
  rw [Kernel.comp_apply' _ _ _ hs, h1, Measure.map_apply T.measurable hs]
  have hinner : ∀ y : Y,
      Kernel.deterministic T T.measurable y s = (T ⁻¹' s).indicator 1 y := fun y => by
    rw [Kernel.deterministic_apply T.measurable, Measure.dirac_apply' _ hs]
    by_cases hy : T y ∈ s <;> simp [hy]
  simp_rw [hinner]
  rw [lintegral_indicator_one (T.measurable hs)]

/-- **Pushforward Kernel Invariance (`T_* K_NC`):**
If `T : Y ≃ᵐ X` transports `πNC` to `πC` (`πNC.map T = πC`) and `K_NC` is `πNC`-invariant
(`πNC.bind K_NC = πNC`), then `pushforwardKernel T K_NC` is strictly `πC`-invariant. -/
theorem pushforwardKernel_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC) (hinv : πNC.bind K_NC = πNC) :
    πC.bind (pushforwardKernel T K_NC) = πC := by
  unfold pushforwardKernel
  rw [measure_bind_comp, measure_bind_comp, measure_bind_deterministic, measure_bind_deterministic]
  have hpull : πC.map T.symm = πNC := by
    rw [← hmap, Measure.map_map T.symm.measurable T.measurable]
    have hcomp : (T.symm ∘ T) = id := by funext y; exact T.symm_apply_apply y
    rw [hcomp, Measure.map_id]
  rw [hpull, hinv, hmap]

/-- **ASIS Interweaving Kernel Invariance (`K_C ∘ₖ (T_* K_NC)`):**
Given any `πC`-invariant kernel `K_C` on centered coordinates `X`, any `πNC`-invariant kernel
`K_NC` on non-centered coordinates `Y`, and a measurable bijection `T : Y ≃ᵐ X` with
`πNC.map T = πC`, the composed ASIS interweaving kernel `K_C ∘ₖ (T_* K_NC)` is strictly
`πC`-invariant. -/
theorem asisInterweaveKernel_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (asisInterweaveKernel T K_C K_NC) = πC := by
  unfold asisInterweaveKernel
  rw [measure_bind_comp, pushforwardKernel_invariant T πC πNC K_NC hmap hinvNC, hinvC]

/-- **Reverse-Order ASIS Interweaving Kernel Invariance (`(T_* K_NC) ∘ₖ K_C`):** -/
theorem asisInterweaveKernel_rev_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (pushforwardKernel T K_NC ∘ₖ K_C) = πC := by
  rw [measure_bind_comp, hinvC, pushforwardKernel_invariant T πC πNC K_NC hmap hinvNC]

/-- **SoundRewrite Packaging of ASIS Interweaving:**
Any Markov `πC`-invariant `K_C` and Markov `πNC`-invariant `K_NC` linked by `T : Y ≃ᵐ X`
with `πNC.map T = πC` define a `SoundRewrite πC πC (asisInterweaveKernel T K_C K_NC)`. -/
theorem asisInterweaveKernel_soundRewrite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    [IsMarkovKernel K_C] [IsMarkovKernel K_NC]
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    SoundRewrite πC πC (asisInterweaveKernel T K_C K_NC) where
  markov := isMarkovKernel_asisInterweaveKernel T K_C K_NC
  sound := asisInterweaveKernel_invariant T πC πNC K_C K_NC hmap hinvC hinvNC

/-- **`n`-Step Iterated ASIS Chain Invariance:**
For every `n : ℕ`, iterating the ASIS interweaving kernel `n` times leaves `πC` invariant. -/
theorem asisInterweaveKernel_iter_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    ∀ n : ℕ, πC.bind (iterKernel (asisInterweaveKernel T K_C K_NC) n) = πC
  | 0 => (SoundRewrite.refl πC).sound
  | n + 1 => by
    change πC.bind (asisInterweaveKernel T K_C K_NC ∘ₖ
      iterKernel (asisInterweaveKernel T K_C K_NC) n) = πC
    rw [measure_bind_comp, asisInterweaveKernel_iter_invariant T πC πNC K_C K_NC hmap hinvC hinvNC n,
      asisInterweaveKernel_invariant T πC πNC K_C K_NC hmap hinvC hinvNC]

/-- Concrete measurable bijection `z ↦ μ + σ • z` (`σ ≠ 0`) linking non-centered coordinates `z`
to centered coordinates `θ` on `Fin d → ℝ`. -/
def affineNonCenterEquiv {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun z := fun i => μ i + σ * z i
  invFun θ := fun i => (θ i - μ i) / σ
  left_inv z := by
    ext i
    field_simp [hσ]
    ring
  right_inv θ := by
    ext i
    field_simp [hσ]
    ring
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  measurable_invFun := by
    show Measurable (fun (θ : Fin d → ℝ) (i : Fin d) => (θ i - μ i) / σ)
    exact measurable_pi_iff.mpr fun i => by fun_prop

/-- Concrete instantiation of ASIS interweaving invariance for the affine non-centering
bijection `z ↦ μ + σ • z` (`σ ≠ 0`) on `Fin d → ℝ`. -/
theorem affineNonCenter_asis_invariant {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (πC πNC : Measure (Fin d → ℝ))
    (K_C K_NC : Kernel (Fin d → ℝ) (Fin d → ℝ))
    (hmap : πNC.map (affineNonCenterEquiv μ σ hσ) = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (asisInterweaveKernel (affineNonCenterEquiv μ σ hσ) K_C K_NC) = πC :=
  asisInterweaveKernel_invariant (affineNonCenterEquiv μ σ hσ) πC πNC K_C K_NC hmap hinvC hinvNC

end NumenomicsPPL
