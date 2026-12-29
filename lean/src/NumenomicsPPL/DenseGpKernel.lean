import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Squared-exponential kernels on arbitrary finite feature arrays -/

noncomputable section

open Matrix

namespace NumenomicsPPL.DenseGp

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n d : ℕ}

def distSq (x y : Vec d) : ℝ := (x - y) ⬝ᵥ (x - y)

def rbf (X : Fin n → Vec d) (ℓ : ℝ) : Mat n :=
  of fun i j => Real.exp (-distSq (X i) (X j) / (2 * ℓ ^ 2))

/-- The diagonal correction uses row identity, including at coincident inputs. -/
def prior (X : Fin n → Vec d) (α ℓ jitter : ℝ) : Mat n :=
  α ^ 2 • rbf X ℓ + jitter • (1 : Mat n)

/-- Coincident rows share signal but have independent jitter. -/
theorem duplicate_rows (X : Fin n → Vec d) (α ℓ jitter : ℝ)
    {i j : Fin n} (hne : i ≠ j) (he : X i = X j) :
    prior X α ℓ jitter i i = α ^ 2 + jitter ∧ prior X α ℓ jitter i j = α ^ 2 := by
  simp [prior, rbf, distSq, he, hne]

private lemma outer_psd (v : Vec n) : (of fun i j => v i * v j).PosSemidef := by
  simpa [vecMulVec] using posSemidef_vecMulVec_self_star v

private lemma exp_psd {A : Mat n} (h : A.PosSemidef) :
    (of fun i j => Real.exp (A i j)).PosSemidef := by
  have hp (k : ℕ) : (of fun i j => A i j ^ k).PosSemidef := by
    induction k with
    | zero => simpa using outer_psd (fun _ : Fin n => 1)
    | succ k ih =>
      simp only [pow_succ]
      exact ih.hadamard h
  let term (k : ℕ) := (k.factorial : ℝ)⁻¹ • (of fun i j => A i j ^ k)
  have hs : HasSum term (of fun i j => Real.exp (A i j)) := by
    refine Matrix.hasSum_iff.mpr fun i j => ?_
    simpa [term, Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (A i j)
  exact PosSemidef.of_hasSum hs fun k => (hp k).smul (by positivity)

/-- Expand exp of the scaled Gram entries into a sum of Schur powers,
then multiply by the outer product of the radial weights. -/
theorem rbf_posSemidef (X : Fin n → Vec d) (ℓ : ℝ) : (rbf X ℓ).PosSemidef := by
  let G : Mat n := of fun i j => X i ⬝ᵥ X j
  have hg : G.PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (of X)
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  let v (i : Fin n) := Real.exp (-(X i ⬝ᵥ X i) / (2 * ℓ ^ 2))
  convert (outer_psd v).hadamard (exp_psd (hg.smul (inv_nonneg.mpr (sq_nonneg ℓ)))) using 1
  ext i j
  simp only [rbf, distSq, hadamard_apply, of_apply, v, G, Matrix.smul_apply, smul_eq_mul,
    ← Real.exp_add, sub_dotProduct, dotProduct_sub, dotProduct_comm (X j) (X i)]
  congr 1
  ring

theorem prior_posDef (X : Fin n → Vec d) (α ℓ : ℝ) {jitter : ℝ} (hj : 0 < jitter) :
    (prior X α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((rbf_posSemidef X ℓ).smul (sq_nonneg α)) (PosDef.one.smul hj)

end NumenomicsPPL.DenseGp
