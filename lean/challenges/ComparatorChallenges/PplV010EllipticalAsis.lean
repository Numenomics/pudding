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
Statement-only comparator challenge for `NumenomicsPPL.V010EllipticalAsis`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Shifted Elliptical Rotation Invariance (`ellipse_st`) -/

def ellipseRot {d : ℕ} (θ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => zν.1 i * Real.cos θ + zν.2 i * Real.sin θ,
   fun i => -zν.1 i * Real.sin θ + zν.2 i * Real.cos θ)

def shiftedEllipseRot {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => μ i + (xν.1 i - μ i) * Real.cos θ + xν.2 i * Real.sin θ,
   fun i => -(xν.1 i - μ i) * Real.sin θ + xν.2 i * Real.cos θ)

theorem ellipseRot_zero {d : ℕ} (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot 0 zν = zν := by
  sorry

theorem ellipseRot_add {d : ℕ} (θ₁ θ₂ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot θ₂ (ellipseRot θ₁ zν) = ellipseRot (θ₁ + θ₂) zν := by
  sorry

theorem ellipseRot_neg_inv {d : ℕ} (θ : ℝ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) :
    ellipseRot (-θ) (ellipseRot θ zν) = zν := by
  sorry

theorem shiftedEllipseRot_zero {d : ℕ} (μ : Fin d → ℝ) (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ 0 xν = xν := by
  sorry

theorem shiftedEllipseRot_add {d : ℕ} (μ : Fin d → ℝ) (θ₁ θ₂ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ θ₂ (shiftedEllipseRot μ θ₁ xν) = shiftedEllipseRot μ (θ₁ + θ₂) xν := by
  sorry

theorem shiftedEllipseRot_neg_inv {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ)
    (xν : (Fin d → ℝ) × (Fin d → ℝ)) :
    shiftedEllipseRot μ (-θ) (shiftedEllipseRot μ θ xν) = xν := by
  sorry

theorem ellipseRot_norm_sq_eq {d : ℕ} (θ : ℝ) (z ν : Fin d → ℝ) :
    (∑ i : Fin d, (ellipseRot θ (z, ν)).1 i ^ 2) +
      (∑ i : Fin d, (ellipseRot θ (z, ν)).2 i ^ 2) =
    (∑ i : Fin d, z i ^ 2) + (∑ i : Fin d, ν i ^ 2) := by
  sorry

def ellipseRotMat (d : ℕ) (θ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Real.cos θ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.sin θ • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((-Real.sin θ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.cos θ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem ellipseRotMat_mul (d : ℕ) (θ₁ θ₂ : ℝ) :
    ellipseRotMat d θ₁ * ellipseRotMat d θ₂ = ellipseRotMat d (θ₁ + θ₂) := by
  sorry

theorem ellipseRotMat_orthogonal (d : ℕ) (θ : ℝ) :
    ellipseRotMat d θ * (ellipseRotMat d θ)ᵀ = 1 := by
  sorry

theorem ellipseRotMat_det (d : ℕ) (θ : ℝ) :
    (ellipseRotMat d θ).det = 1 := by
  sorry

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

theorem ellipseRotLin_det (d : ℕ) (θ : ℝ) :
    LinearMap.det (ellipseRotLin d θ) = 1 := by
  sorry

theorem ellipseRot_measurePreserving {d : ℕ} (θ : ℝ) :
    MeasurePreserving (ellipseRot (d := d) θ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

theorem shiftedEllipseRot_measurePreserving {d : ℕ} (μ : Fin d → ℝ) (θ : ℝ) :
    MeasurePreserving (shiftedEllipseRot μ θ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

def stdGaussProdPdf (d : ℕ) (zν : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((2 * Real.pi) ^ (-(d : ℤ)) *
      Real.exp (-(1 / 2 : ℝ) * ((∑ i : Fin d, zν.1 i ^ 2) + (∑ i : Fin d, zν.2 i ^ 2))))

def stdGaussProdMeasure (d : ℕ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))).withDensity
    (stdGaussProdPdf d)

def affineGaussFactorMap {d : ℕ} (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (zν : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (μ + L *ᵥ zν.1, L *ᵥ zν.2)

def shiftedGaussJointMeasure {d : ℕ} (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (stdGaussProdMeasure d).map (affineGaussFactorMap μ L)

theorem ellipseRot_preserves_stdGaussProd {d : ℕ} (θ : ℝ) :
    (stdGaussProdMeasure d).map (ellipseRot (d := d) θ) = stdGaussProdMeasure d := by
  sorry

theorem shiftedEllipseRot_preserves_gaussJoint {d : ℕ}
    (μ : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) :
    (shiftedGaussJointMeasure μ L).map (shiftedEllipseRot μ θ) =
      shiftedGaussJointMeasure μ L := by
  sorry

theorem shiftedEllipseRot_quadForm_eq {d : ℕ} (μ : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (θ : ℝ) (x ν : Fin d → ℝ) :
    let p' := shiftedEllipseRot μ θ (x, ν)
    (p'.1 - μ) ⬝ᵥ (P *ᵥ (p'.1 - μ)) + p'.2 ⬝ᵥ (P *ᵥ p'.2) =
      (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) + ν ⬝ᵥ (P *ᵥ ν) := by
  sorry

def precGaussJointMeasure {d : ℕ} (μ : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))).withDensity
    (fun p => ENNReal.ofReal
      (c * Real.exp (-(1 / 2 : ℝ) *
        ((p.1 - μ) ⬝ᵥ (P *ᵥ (p.1 - μ)) + p.2 ⬝ᵥ (P *ᵥ p.2)))))

theorem shiftedEllipseRot_preserves_precGaussJoint {d : ℕ} (μ : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (c θ : ℝ) :
    (precGaussJointMeasure μ P c).map (shiftedEllipseRot μ θ) =
      precGaussJointMeasure μ P c := by
  sorry

/-! ## Section 2: Elliptical Slice-Bracket Shrinkage Coupling & Discrete-Orbit Invariance -/

def essShrink (a b φ : ℝ) : ℝ × ℝ :=
  if φ < 0 then (φ, b) else (a, φ)

def essShrinkSeq (a b : ℝ) : List ℝ → ℝ × ℝ
  | [] => (a, b)
  | φ :: rest =>
    let ab' := essShrink a b φ
    essShrinkSeq ab'.1 ab'.2 rest

theorem essShrink_preserves_zero {a b φ : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (essShrink a b φ).1 ≤ 0 ∧ 0 ≤ (essShrink a b φ).2 := by
  sorry

theorem essShrink_subset {a b φ : ℝ} (ha : a ≤ φ) (hb : φ ≤ b) :
    a ≤ (essShrink a b φ).1 ∧ (essShrink a b φ).2 ≤ b := by
  sorry

theorem essShrink_width_lt {a b φ : ℝ} (ha : a < φ) (hb : φ < b) :
    (essShrink a b φ).2 - (essShrink a b φ).1 < b - a := by
  sorry

theorem essShrink_shift_equivariance (a b θStar φ : ℝ)
    (hout : φ < min 0 θStar ∨ max 0 θStar < φ) :
    essShrink (a - θStar) (b - θStar) (φ - θStar) =
      ((essShrink a b φ).1 - θStar, (essShrink a b φ).2 - θStar) := by
  sorry

theorem essShrinkSeq_shift_equivariance {d : ℕ} (μ : Fin d → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (a b θStar : ℝ) (φs : List ℝ)
    (hout : ∀ φ ∈ φs, φ < min 0 θStar ∨ max 0 θStar < φ) :
    essShrinkSeq (a - θStar) (b - θStar) (φs.map (fun φ => φ - θStar)) =
      ((essShrinkSeq a b φs).1 - θStar, (essShrinkSeq a b φs).2 - θStar) ∧
    ∀ φ ∈ φs,
      shiftedEllipseRot μ (φ - θStar) (shiftedEllipseRot μ θStar z) =
        shiftedEllipseRot μ φ z := by
  sorry

def discreteEllipseSliceKernel {N : ℕ} (inSlice : Fin N → Prop) [DecidablePred inSlice]
    (i j : Fin N) : ℝ :=
  let count : ℝ := ((Finset.univ.filter inSlice).card : ℝ)
  if count = 0 then (if i = j then 1 else 0)
  else if inSlice j then 1 / count else 0

theorem discreteEllipseSliceKernel_row_sum {N : ℕ} (inSlice : Fin N → Prop) [DecidablePred inSlice]
    (i : Fin N) :
    ∑ j : Fin N, discreteEllipseSliceKernel inSlice i j = 1 := by
  sorry

theorem discreteEllipseSliceKernel_detailed_balance {N : ℕ}
    (inSlice : Fin N → Prop) [DecidablePred inSlice] (i j : Fin N) :
    (if inSlice i then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice i j =
      (if inSlice j then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice j i := by
  sorry

theorem discreteEllipseSliceKernel_invariant {N : ℕ}
    (inSlice : Fin N → Prop) [DecidablePred inSlice] (j : Fin N) :
    ∑ i : Fin N, (if inSlice i then (1 : ℝ) else 0) * discreteEllipseSliceKernel inSlice i j =
      if inSlice j then (1 : ℝ) else 0 := by
  sorry

/-! ## Section 3: ASIS Centered↔Non-Centered Interweaving Kernel Invariance -/

def pushforwardKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) : Kernel X X :=
  (Kernel.deterministic T T.measurable) ∘ₖ (K ∘ₖ Kernel.deterministic T.symm T.symm.measurable)

def asisInterweaveKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K_C : Kernel X X) (K_NC : Kernel Y Y) : Kernel X X :=
  K_C ∘ₖ pushforwardKernel T K_NC

def iterKernel {X : Type*} [MeasurableSpace X] (K : Kernel X X) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n + 1 => K ∘ₖ iterKernel K n

theorem isMarkovKernel_pushforwardKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) [IsMarkovKernel K] :
    IsMarkovKernel (pushforwardKernel T K) := by
  sorry

theorem isMarkovKernel_asisInterweaveKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K_C : Kernel X X) (K_NC : Kernel Y Y)
    [IsMarkovKernel K_C] [IsMarkovKernel K_NC] :
    IsMarkovKernel (asisInterweaveKernel T K_C K_NC) := by
  sorry

theorem pushforwardKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (K : Kernel Y Y) (x : X) :
    pushforwardKernel T K x = (K (T.symm x)).map T := by
  sorry

theorem pushforwardKernel_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC) (hinv : πNC.bind K_NC = πNC) :
    πC.bind (pushforwardKernel T K_NC) = πC := by
  sorry

theorem asisInterweaveKernel_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (asisInterweaveKernel T K_C K_NC) = πC := by
  sorry

theorem asisInterweaveKernel_rev_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (pushforwardKernel T K_NC ∘ₖ K_C) = πC := by
  sorry

theorem asisInterweaveKernel_soundRewrite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    [IsMarkovKernel K_C] [IsMarkovKernel K_NC]
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    SoundRewrite πC πC (asisInterweaveKernel T K_C K_NC) := by
  sorry

theorem asisInterweaveKernel_iter_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    ∀ n : ℕ, πC.bind (iterKernel (asisInterweaveKernel T K_C K_NC) n) = πC := by
  sorry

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

theorem affineNonCenter_asis_invariant {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (πC πNC : Measure (Fin d → ℝ))
    (K_C K_NC : Kernel (Fin d → ℝ) (Fin d → ℝ))
    (hmap : πNC.map (affineNonCenterEquiv μ σ hσ) = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC) :
    πC.bind (asisInterweaveKernel (affineNonCenterEquiv μ σ hσ) K_C K_NC) = πC := by
  sorry

end NumenomicsPPL
