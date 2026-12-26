import Cascade.Transforms.PrincipledFixesV063
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Cascade v0.7.0 — invariants for conditional-Gaussian transport, hardened funnel,
# multimodal discovery, partial centering, plate-shared metrics, Woodbury, and v0.6 schedules

Each section mirrors the exact algebra and predicates of the corresponding Rust implementation in
`numenomics/`:

1. **Black-box score-subspace intersection & conditional-Gaussian transport**
   (`cascade::v06::cond_gaussian`): rank-3 second-difference signature, projector-sum top
   eigenspace, precision slice proportionality, bijective triangular transport with exact
   log-Jacobian, and exact Gaussian factorization.
2. **Hardened `SubspaceFunnel`, Householder frame & block-norm log-scale**
   (`cascade::v06::subspace_funnel`): Householder involution/orthogonality/unit determinant,
   exact `0.25` block-norm log-scale recovery, weighted variance gain identity, and zero
   false-positive gate on constant-scale targets.
3. **Multimodal discovery, constant-Hessian uniqueness & bridge caching**
   (`cascade::v06::scout`, `cascade::multichart_tail`): elliptical-mixture whitened score span,
   uniqueness of strictly concave quadratic maximizers, segment log-density barrier lower bound
   from bounded Hessian, general-proposal chart-jump detailed balance, and cached-residual
   transition equivalence.
4. **High-D hierarchical, plate-shared metric, subspace geometric mean, Woodbury & kernels**
   (`cascade::v06::whitebox`, `numenomics_algo::nuts`, `cascade::v06::schur`,
   `numenomics_kernels::v06_schedule`): optimal partial non-centering weight & Jacobian,
   plate-shared Kronecker SPD metric, SPD matrix geometric mean Riccati equation, exact Woodbury
   conditional covariance & matrix determinant lemma, and biconditional characterizations of the
   v0.6 early-warmup-exit and WALNUTS smooth-disable gates.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.CascadeV070

/-! ## 1. Score-subspace intersection & conditional-Gaussian transport (`cond_gaussian.rs`) -/

/-- Along any line `s`, the second difference of the exponential-precision score signature
`g(s) = b₀ + s b₁ + exp(-2 k s) (c₀ + s c₁) + r(s) a` cancels the affine part `b₀ + s b₁`
identically and therefore lies in `span {c₀, c₁, a}`. -/
theorem scoreLine_secondDiff_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b₀ b₁ c₀ c₁ a : E) (r : ℝ → ℝ) (k s δ : ℝ) :
    let g : ℝ → E := fun t =>
      b₀ + t • b₁ + Real.exp (-2 * k * t) • (c₀ + t • c₁) + r t • a
    g (s + δ) - (2 : ℝ) • g s + g (s - δ) ∈ Submodule.span ℝ ({c₀, c₁, a} : Set E) := by
  intro g
  set e₁ : ℝ := Real.exp (-2 * k * (s + δ)) - 2 * Real.exp (-2 * k * s)
      + Real.exp (-2 * k * (s - δ))
  set e₂ : ℝ := (s + δ) * Real.exp (-2 * k * (s + δ)) - 2 * (s * Real.exp (-2 * k * s))
      + (s - δ) * Real.exp (-2 * k * (s - δ))
  set e₃ : ℝ := r (s + δ) - 2 * r s + r (s - δ)
  have hEq : g (s + δ) - (2 : ℝ) • g s + g (s - δ) = e₁ • c₀ + e₂ • c₁ + e₃ • a := by
    dsimp only [g, e₁, e₂, e₃]
    module
  rw [hEq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- For orthogonal projectors `P₁, …, Pₘ` (`Pᵢᵀ = Pᵢ` and `Pᵢ² = Pᵢ`), a vector lies in the
top eigenspace `(∑ i, Pᵢ) x = m x` if and only if it is fixed by every projector `Pᵢ x = x`. -/
theorem projectorSum_top_eigenspace {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hSymm : ∀ i, (P i)ᵀ = P i) (hIdem : ∀ i, P i * P i = P i) (x : Fin d → ℝ) :
    (∑ i : Fin m, P i) *ᵥ x = (m : ℝ) • x ↔ ∀ i, P i *ᵥ x = x := by
  constructor
  · intro hSum i
    have hnorm : ∀ j, dotProduct (x - P j *ᵥ x) (x - P j *ᵥ x) =
        dotProduct x x - dotProduct x (P j *ᵥ x) := by
      intro j
      have h1 : dotProduct (P j *ᵥ x) (P j *ᵥ x) = dotProduct x (P j *ᵥ x) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm j, Matrix.mulVec_mulVec, hIdem j,
          dotProduct_comm]
      have h2 : dotProduct (P j *ᵥ x) x = dotProduct x (P j *ᵥ x) := by
        exact dotProduct_comm _ _
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2]
      ring
    have hnonneg : ∀ j, 0 ≤ dotProduct x x - dotProduct x (P j *ᵥ x) := by
      intro j
      rw [← hnorm j]
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hsum_zero : ∑ j : Fin m, (dotProduct x x - dotProduct x (P j *ᵥ x)) = 0 := by
      have hdots : dotProduct x ((∑ j : Fin m, P j) *ᵥ x) = (m : ℝ) * dotProduct x x := by
        rw [hSum, dotProduct_smul, smul_eq_mul]
      rw [Matrix.sum_mulVec, dotProduct_sum] at hdots
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hdots, sub_self]
    have hzero : dotProduct x x - dotProduct x (P i *ᵥ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hsum_zero i (Finset.mem_univ i)
    have hdiff_zero : dotProduct (x - P i *ᵥ x) (x - P i *ᵥ x) = 0 := by
      rw [hnorm i, hzero]
    have hcoord : ∀ k, x k - (P i *ᵥ x) k = 0 := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_self_nonneg (x j - (P i *ᵥ x) j)).mp hdiff_zero k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hk
    ext k
    exact (sub_eq_zero.mp (hcoord k)).symm
  · intro hAll
    rw [Matrix.sum_mulVec]
    simp_rw [hAll]
    ext k
    simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact slice proportionality for an exponential precision family `P(t) = A + exp(-2 k t) B`:
`P(δ) - P(0) = exp(-2 k δ) (P(0) - P(-δ))` for all `k, δ ∈ ℝ`. -/
theorem precisionSlice_ratio {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (k δ : ℝ) :
    let P : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t => A + Real.exp (-2 * k * t) • B
    P δ - P 0 = Real.exp (-2 * k * δ) • (P 0 - P (-δ)) := by
  intro P
  ext i j
  have h1 : Real.exp (-2 * k * δ) * Real.exp (-(-2 * k * δ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change (A i j + Real.exp (-2 * k * δ) * B i j) - (A i j + Real.exp (-2 * k * 0) * B i j) =
    Real.exp (-2 * k * δ) * ((A i j + Real.exp (-2 * k * 0) * B i j) -
      (A i j + Real.exp (-2 * k * (-δ)) * B i j))
  rw [mul_zero, Real.exp_zero, mul_neg]
  linear_combination B i j * h1

/-- Forward conditional-Gaussian transport `(t, z) ↦ (t, V (m(t) + diag(p(t)^{-1/2}) z))`. -/
def condTransportFwd {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (p : ℝ → Fin m → ℝ)
    (mean : ℝ → Fin m → ℝ) (t : ℝ) (z : Fin m → ℝ) : ℝ × (Fin m → ℝ) :=
  (t, V *ᵥ fun j => mean t j + (Real.sqrt (p t j))⁻¹ * z j)

/-- Inverse conditional-Gaussian transport `(t, y) ↦ (t, diag(p(t)^{1/2}) (V⁻¹ y - m(t)))`. -/
def condTransportInv {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (p : ℝ → Fin m → ℝ)
    (mean : ℝ → Fin m → ℝ) (t : ℝ) (y : Fin m → ℝ) : ℝ × (Fin m → ℝ) :=
  (t, fun j => Real.sqrt (p t j) * ((V⁻¹ *ᵥ y) j - mean t j))

/-- Exact left inverse of the conditional-Gaussian transport. -/
theorem conditionalTransport_leftInverse {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (p : ℝ → Fin m → ℝ) (mean : ℝ → Fin m → ℝ)
    (hV : IsUnit V.det) (hp : ∀ t j, 0 < p t j) (t : ℝ) (z : Fin m → ℝ) :
    let res := condTransportFwd V p mean t z
    condTransportInv V p mean res.1 res.2 = (t, z) := by
  simp only [condTransportFwd, condTransportInv]
  ext1
  · rfl
  · funext j
    have hmul : V⁻¹ *ᵥ (V *ᵥ fun k => mean t k + (Real.sqrt (p t k))⁻¹ * z k) =
        fun k => mean t k + (Real.sqrt (p t k))⁻¹ * z k := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
    rw [hmul]
    dsimp only
    rw [add_sub_cancel_left]
    have hs : Real.sqrt (p t j) ≠ 0 := (Real.sqrt_pos.mpr (hp t j)).ne'
    field_simp [hs]

/-- Exact right inverse of the conditional-Gaussian transport. -/
theorem conditionalTransport_rightInverse {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (p : ℝ → Fin m → ℝ) (mean : ℝ → Fin m → ℝ)
    (hV : IsUnit V.det) (hp : ∀ t j, 0 < p t j) (t : ℝ) (y : Fin m → ℝ) :
    let res := condTransportInv V p mean t y
    condTransportFwd V p mean res.1 res.2 = (t, y) := by
  simp only [condTransportFwd, condTransportInv]
  ext1
  · rfl
  · have harg : (fun j => mean t j + (Real.sqrt (p t j))⁻¹ *
        (Real.sqrt (p t j) * ((V⁻¹ *ᵥ y) j - mean t j))) = V⁻¹ *ᵥ y := by
      funext j
      have hs : Real.sqrt (p t j) ≠ 0 := (Real.sqrt_pos.mpr (hp t j)).ne'
      field_simp [hs]
      ring
    rw [harg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec]

/-- Block-triangular Jacobian log-determinant of the conditional-Gaussian transport:
`log |det DT| = log |det V| - (1/2) ∑ j, log pⱼ(t)`. -/
theorem conditionalTransport_logAbsDet {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (C : Matrix (Fin m) (Fin 1) ℝ)
    (hV : V.det ≠ 0) (hp : ∀ j, 0 < p j) :
    Real.log |(Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 C
      (V * Matrix.diagonal fun j => (Real.sqrt (p j))⁻¹)).det| =
      Real.log |V.det| - (1 / 2 : ℝ) * ∑ j : Fin m, Real.log (p j) := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_mul,
    Matrix.det_diagonal, abs_mul, Real.log_mul (abs_ne_zero.mpr hV)]
  · have hprod_pos : 0 < ∏ j : Fin m, (Real.sqrt (p j))⁻¹ :=
      Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (hp j))
    rw [abs_of_pos hprod_pos, Real.log_prod fun j _ =>
      inv_ne_zero (Real.sqrt_pos.mpr (hp j)).ne']
    have hlog : ∑ j : Fin m, Real.log (Real.sqrt (p j))⁻¹ =
        -(1 / 2 : ℝ) * ∑ j : Fin m, Real.log (p j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_inv, Real.log_sqrt (hp j).le]
      ring
    linarith
  · exact (Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (hp j))).ne' |>
      (abs_ne_zero.mpr ·)

/-- Completing the square under `y = V (m(t) + diag(p(t)^{-1/2}) z)` where `Vᵀ P(t) V = diag p(t)`
and `mⱼ(t) = (Vᵀ h(t))ⱼ / pⱼ(t)` factorizes the conditional quadratic log-density identically into
a driver-only term minus `(1/2) ‖z‖²` (independent of `t`). -/
theorem conditionalTransport_factorizes {m : ℕ} (V P : Matrix (Fin m) (Fin m) ℝ)
    (h : Fin m → ℝ) (p : Fin m → ℝ) (z : Fin m → ℝ)
    (hDiag : Vᵀ * P * V = Matrix.diagonal p) (hp : ∀ j, 0 < p j) :
    let hTilde := Vᵀ *ᵥ h
    let mean := fun j => hTilde j / p j
    let y := V *ᵥ fun j => mean j + (Real.sqrt (p j))⁻¹ * z j
    dotProduct h y - (1 / 2 : ℝ) * dotProduct y (P *ᵥ y) =
      (1 / 2 : ℝ) * (∑ j : Fin m, hTilde j ^ 2 / p j) - (1 / 2 : ℝ) * ∑ j : Fin m, z j ^ 2 := by
  intro hTilde mean y
  set w : Fin m → ℝ := fun j => mean j + (Real.sqrt (p j))⁻¹ * z j
  have h1 : dotProduct h (V *ᵥ w) = dotProduct hTilde w := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : dotProduct (V *ᵥ w) (P *ᵥ (V *ᵥ w)) = dotProduct w ((Matrix.diagonal p) *ᵥ w) := by
    have ht : dotProduct (V *ᵥ w) (P *ᵥ (V *ᵥ w)) = dotProduct w (Vᵀ *ᵥ (P *ᵥ (V *ᵥ w))) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [ht, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDiag]
  have hdiag : dotProduct w ((Matrix.diagonal p) *ᵥ w) = ∑ j : Fin m, p j * w j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  show dotProduct h (V *ᵥ w) - (1 / 2 : ℝ) * dotProduct (V *ᵥ w) (P *ᵥ (V *ᵥ w)) =
    (1 / 2 : ℝ) * (∑ j : Fin m, hTilde j ^ 2 / p j) - (1 / 2 : ℝ) * ∑ j : Fin m, z j ^ 2
  rw [h1, h2, hdiag]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpj : p j ≠ 0 := (hp j).ne'
  have hsq : Real.sqrt (p j) ^ 2 = p j := Real.sq_sqrt (hp j).le
  have hs : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
  dsimp only [w, mean]
  field_simp [hpj, hs]
  calc (hTilde j * Real.sqrt (p j) + p j * z j) *
        (hTilde j * Real.sqrt (p j) * 2 - (hTilde j * Real.sqrt (p j) + p j * z j))
      = Real.sqrt (p j) ^ 2 * hTilde j ^ 2 - p j ^ 2 * z j ^ 2 := by ring
    _ = Real.sqrt (p j) ^ 2 * (hTilde j ^ 2 - p j * z j ^ 2) := by
        linear_combination -p j * z j ^ 2 * hsq.symm

/-! ## 2. Hardened `SubspaceFunnel`, Householder frame & block-norm log-scale -/

/-- Householder reflector `H_v = I - 2 v vᵀ`. -/
def householder {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec v v

/-- Every Householder reflector with unit normal `v` (`v ⬝ v = 1`) is an involution: `H_v² = I`. -/
theorem householder_involutive {d : ℕ} (v : Fin d → ℝ) (hv : dotProduct v v = 1) :
    householder v * householder v = 1 := by
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin d, v i * v k * (v k * v j)
        = v i * (∑ k : Fin d, v k * v k) * v j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * v j := by
          change v i * dotProduct v v * v j = v i * v j
          rw [hv, mul_one]
  unfold householder
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  ext i j
  change (1 : Matrix (Fin d) (Fin d) ℝ) i j - 2 * (v i * v j) -
    (2 * (v i * v j) - (2 * 2) * (v i * v j)) = (1 : Matrix (Fin d) (Fin d) ℝ) i j
  ring

/-- Every Householder reflector with unit normal `v` is orthogonal: `H_vᵀ H_v = I`. -/
theorem householder_orthogonal {d : ℕ} (v : Fin d → ℝ) (hv : dotProduct v v = 1) :
    (householder v)ᵀ * householder v = 1 := by
  have hsymm : (householder v)ᵀ = householder v := by
    unfold householder
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  rw [hsymm]
  exact householder_involutive v hv

/-- Every Householder reflector with unit normal `v` has `|det H_v| = 1`. -/
theorem householder_absDet_one {d : ℕ} (v : Fin d → ℝ) (hv : dotProduct v v = 1) :
    |(householder v).det| = 1 := by
  have hsq : (householder v).det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, householder_involutive v hv, Matrix.det_one]
  have habs_sq : |(householder v).det| ^ 2 = 1 := by rwa [sq_abs]
  nlinarith [abs_nonneg (householder v).det, habs_sq]

/-- Ideal funnel block-norm log-scale identity (`subspace_funnel.rs::block_log_scale`):
for `xⱼ = eⱼ exp(φ)` and `sⱼ = -eⱼ exp(-φ)` with `∑ eⱼ² > 0`,
`0.25 * (ln (∑ xⱼ²) - ln (∑ sⱼ²)) = φ`. -/
theorem blockLogScale_eq_phi {ι : Type*} [Fintype ι] (e : ι → ℝ) (φ : ℝ)
    (he : 0 < ∑ j : ι, e j ^ 2) :
    let x := fun j => e j * Real.exp φ
    let s := fun j => -e j * Real.exp (-φ)
    (1 / 4 : ℝ) * (Real.log (∑ j : ι, x j ^ 2) - Real.log (∑ j : ι, s j ^ 2)) = φ := by
  intro x s
  have hx : ∑ j : ι, x j ^ 2 = Real.exp (2 * φ) * ∑ j : ι, e j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [x]
    rw [show (2 : ℝ) * φ = φ + φ by ring, Real.exp_add]
    ring
  have hs : ∑ j : ι, s j ^ 2 = Real.exp (-2 * φ) * ∑ j : ι, e j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [s]
    rw [show (-2 : ℝ) * φ = -φ + -φ by ring, Real.exp_add]
    ring
  rw [hx, hs, Real.log_mul (Real.exp_pos _).ne' he.ne',
    Real.log_mul (Real.exp_pos _).ne' he.ne', Real.log_exp, Real.log_exp]
  ring

/-- Weighted empirical mean `∑ wᵢ fᵢ`. -/
def wMean {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * f i

/-- Weighted empirical covariance `∑ wᵢ (fᵢ - μ_f)(gᵢ - μ_g)`. -/
def wCov {ι : Type*} [Fintype ι] (w f g : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * (f i - wMean w f) * (g i - wMean w g)

/-- Weighted empirical variance `wCov w f f`. -/
def wVar {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ :=
  wCov w f f

/-- Finite-sample variance-reduction identity:
`Var_w(y) - Var_w(y - φ) = 2 Cov_w(y, φ) - Var_w(φ)`. -/
theorem weightedVariance_gain_eq {ι : Type*} [Fintype ι] (w y φ : ι → ℝ) :
    wVar w y - wVar w (fun i => y i - φ i) = 2 * wCov w y φ - wVar w φ := by
  have hmean : wMean w (fun i => y i - φ i) = wMean w y - wMean w φ := by
    simp only [wMean, mul_sub, Finset.sum_sub_distrib]
  simp only [wVar, wCov, hmean, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A constant log-scale `φ(t) = c` produces identically zero sd reduction `0 < ln 2 / 4`,
guaranteeing zero Gaussian/constant-scale false positives under the spread gate. -/
theorem constantScale_cannot_pass {ι : Type*} [Fintype ι] (w y : ι → ℝ) (c : ℝ)
    (hw : ∑ i : ι, w i = 1) :
    Real.sqrt (wVar w y) - Real.sqrt (wVar w (fun i => y i - c)) = 0 ∧
      (0 : ℝ) < Real.log 2 / 4 := by
  have hmean : wMean w (fun i => y i - c) = wMean w y - c := by
    simp only [wMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have hvar : wVar w (fun i => y i - c) = wVar w y := by
    simp only [wVar, wCov, hmean]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hvar, sub_self]
  exact ⟨rfl, div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)⟩

/-! ## 3. Multimodal discovery, constant-Hessian uniqueness & bridge caching -/

/-- For a common-precision elliptical mixture centered at `μ₀ = 0`, the whitened score
`Lᵀ g(L u)` equals a radial multiple of `u` plus a linear combination of the whitened center
displacements `L⁻¹ μₖ`. -/
theorem ellipticalMixture_score_mem_radial_add_centers {d K : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (u : Fin d → ℝ) (radial : ℝ)
    (a : Fin K → ℝ) :
    let g : Fin d → ℝ :=
      radial • (Lᵀ⁻¹ *ᵥ u) + ∑ k : Fin K, a k • (Lᵀ⁻¹ *ᵥ (L⁻¹ *ᵥ μ k))
    Lᵀ *ᵥ g = radial • u + ∑ k : Fin K, a k • (L⁻¹ *ᵥ μ k) := by
  have _ := w
  intro g
  have hLt : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  dsimp only [g]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hLt, Matrix.one_mulVec, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLt, Matrix.one_mulVec]

/-- A strictly concave quadratic `q(x) = c + bᵀ x - (1/2) xᵀ H x` with `H ≻ 0` has a unique global
maximizer `x* = H⁻¹ b`, justifying skipping redispersion on certified constant-Hessian targets. -/
theorem strictlyConcaveQuadratic_unique_max {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.PosDef) (b : Fin d → ℝ) (c : ℝ) :
    ∃! xStar : Fin d → ℝ, ∀ x : Fin d → ℝ,
      c + dotProduct b x - (1 / 2 : ℝ) * dotProduct x (H *ᵥ x) ≤
        c + dotProduct b xStar - (1 / 2 : ℝ) * dotProduct xStar (H *ᵥ xStar) := by
  have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2
  refine ⟨H⁻¹ *ᵥ b, ?_, ?_⟩
  · intro x
    set xStar := H⁻¹ *ᵥ b
    have hHx : H *ᵥ xStar = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
    have hSymm : Hᵀ = H := hH.isHermitian
    have hcross : dotProduct x (H *ᵥ xStar) = dotProduct xStar (H *ᵥ x) := by
      rw [dotProduct_comm x, dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm]
    have hcomm1 : dotProduct (H *ᵥ xStar) xStar = dotProduct xStar (H *ᵥ xStar) :=
      dotProduct_comm _ _
    have hcomm2 : dotProduct (H *ᵥ xStar) x = dotProduct xStar (H *ᵥ x) := by
      rw [dotProduct_comm, hcross]
    have hquad :
        (c + dotProduct b xStar - (1 / 2 : ℝ) * dotProduct xStar (H *ᵥ xStar)) -
          (c + dotProduct b x - (1 / 2 : ℝ) * dotProduct x (H *ᵥ x)) =
        (1 / 2 : ℝ) * dotProduct (x - xStar) (H *ᵥ (x - xStar)) := by
      rw [← hHx, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hcross, hcomm1, hcomm2]
      ring
    have hnn : 0 ≤ dotProduct (x - xStar) (H *ᵥ (x - xStar)) := by
      by_cases h0 : x - xStar = 0
      · simp [h0]
      · simpa using (hHdot h0).le
    linarith
  · intro y hy
    set xStar := H⁻¹ *ᵥ b
    have hHx : H *ᵥ xStar = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
    have hSymm : Hᵀ = H := hH.isHermitian
    have hcross : dotProduct y (H *ᵥ xStar) = dotProduct xStar (H *ᵥ y) := by
      rw [dotProduct_comm y, dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm]
    have hcomm1 : dotProduct (H *ᵥ xStar) xStar = dotProduct xStar (H *ᵥ xStar) :=
      dotProduct_comm _ _
    have hcomm2 : dotProduct (H *ᵥ xStar) y = dotProduct xStar (H *ᵥ y) := by
      rw [dotProduct_comm, hcross]
    have hquad :
        (c + dotProduct b xStar - (1 / 2 : ℝ) * dotProduct xStar (H *ᵥ xStar)) -
          (c + dotProduct b y - (1 / 2 : ℝ) * dotProduct y (H *ᵥ y)) =
        (1 / 2 : ℝ) * dotProduct (y - xStar) (H *ᵥ (y - xStar)) := by
      rw [← hHx, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hcross, hcomm1, hcomm2]
      ring
    have hle : dotProduct (y - xStar) (H *ᵥ (y - xStar)) ≤ 0 := by linarith [hy xStar]
    by_contra hne
    have hpos : 0 < dotProduct (y - xStar) (H *ᵥ (y - xStar)) := by
      simpa using hHdot (sub_ne_zero.mpr hne)
    linarith

/-- If `ℓ(x) - (L / 2) ‖x‖²` is concave (equivalently `∇² ℓ ⪯ L I`, the upper side of
`‖∇² ℓ‖ ≤ L`), then along any segment `[x₀, x₁]` the log-density satisfies
`ℓ((1 - t) x₀ + t x₁) ≥ min(ℓ(x₀), ℓ(x₁)) - (L / 8) ‖x₁ - x₀‖²`. -/
theorem segment_logDensity_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : E → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hConc : ConcaveOn ℝ Set.univ fun x => ℓ x - (L / 2) * ‖x‖ ^ 2)
    (x₀ x₁ : E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (ℓ x₀) (ℓ x₁) - (L / 8) * ‖x₁ - x₀‖ ^ 2 ≤ ℓ ((1 - t) • x₀ + t • x₁) := by
  have hc := hConc.2 (Set.mem_univ x₀) (Set.mem_univ x₁) (show 0 ≤ 1 - t by linarith) ht0
    (by ring)
  simp only [smul_eq_mul] at hc
  have hnorm_sq :
      (1 - t) * ‖x₀‖ ^ 2 + t * ‖x₁‖ ^ 2 - ‖(1 - t) • x₀ + t • x₁‖ ^ 2 =
        t * (1 - t) * ‖x₁ - x₀‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
      Real.norm_of_nonneg ht0, real_inner_smul_left, real_inner_smul_right,
      norm_sub_sq_real, real_inner_comm x₁ x₀]
    ring
  have ht_bound : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hL_bound : (L / 2) * (t * (1 - t) * ‖x₁ - x₀‖ ^ 2) ≤ (L / 8) * ‖x₁ - x₀‖ ^ 2 := by
    calc (L / 2) * (t * (1 - t) * ‖x₁ - x₀‖ ^ 2)
        = (L / 2) * ‖x₁ - x₀‖ ^ 2 * (t * (1 - t)) := by ring
      _ ≤ (L / 2) * ‖x₁ - x₀‖ ^ 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left ht_bound (by positivity)
      _ = (L / 8) * ‖x₁ - x₀‖ ^ 2 := by ring
  have hmin_bound : min (ℓ x₀) (ℓ x₁) ≤ (1 - t) * ℓ x₀ + t * ℓ x₁ := by
    nlinarith [min_le_left (ℓ x₀) (ℓ x₁), min_le_right (ℓ x₀) (ℓ x₁)]
  have hc' : (1 - t) * ℓ x₀ + t * ℓ x₁ -
      (L / 2) * (t * (1 - t) * ‖x₁ - x₀‖ ^ 2) ≤ ℓ ((1 - t) • x₀ + t • x₁) := by
    have hmul := congr_arg (fun u => (L / 2) * u) hnorm_sq
    linarith [hc, hmul]
  linarith [hc', hL_bound, hmin_bound]

/-- Exact detailed balance for a chart-jump Metropolis–Hastings move with any frozen positive
proposal matrix `Q_{ij} > 0`. -/
theorem chartJump_generalProposal_detailedBalance {B : ℕ}
    (π : Fin B → ℝ) (Q : Fin B → Fin B → ℝ)
    (hπ : ∀ i, 0 < π i) (hQ : ∀ i j, 0 < Q i j) (i j : Fin B) :
    π i * Q i j * min 1 ((π j * Q j i) / (π i * Q i j)) =
      π j * Q j i * min 1 ((π i * Q i j) / (π j * Q j i)) := by
  have hi : 0 < π i * Q i j := mul_pos (hπ i) (hQ i j)
  have hj : 0 < π j * Q j i := mul_pos (hπ j) (hQ j i)
  rw [mul_min_of_nonneg _ _ hi.le, mul_min_of_nonneg _ _ hj.le,
    mul_one, mul_one, mul_div_cancel₀ _ hi.ne', mul_div_cancel₀ _ hj.ne', min_comm]

/-- If a cached residual satisfies the invariant `r_cached = target_lp x - log_q x`, the cached
Metropolis acceptance ratio equals the uncached ratio identically. -/
theorem cachedResidual_transition_eq_uncached {X : Type*}
    (target_lp log_q : X → ℝ) (w : ℕ → ℝ) (β : ℝ)
    (i j : ℕ) (x_i x_j : X) (r_cached : ℝ)
    (hInv : r_cached = target_lp x_i - log_q x_i) :
    min 1 (Real.exp ((w j + β * (target_lp x_j - log_q x_j)) - (w i + β * r_cached))) =
      min 1 (Real.exp ((w j + β * (target_lp x_j - log_q x_j)) -
        (w i + β * (target_lp x_i - log_q x_i)))) := by
  rw [hInv]

/-! ## 4. Partial centering, plate-shared metric, geometric mean, Woodbury & v0.6 schedules -/

/-- Exact optimality (completing the square) of the partial non-centering weight
`α* = τ / (τ + h)` for `τ > 0, h ≥ 0`. -/
theorem partialCenter_optimal (τ h α : ℝ) (hτ : 0 < τ) (hh : 0 ≤ h) :
    let αStar := τ / (τ + h)
    τ * (1 - α) ^ 2 + h * α ^ 2 =
      τ * (1 - αStar) ^ 2 + h * αStar ^ 2 + (τ + h) * (α - αStar) ^ 2 := by
  intro αStar
  have hden : τ + h ≠ 0 := by linarith
  dsimp only [αStar]
  field_simp [hden]
  ring

/-- The optimal partial non-centering weight lies in `(0, 1]`. -/
theorem partialCenter_mem_unitInterval (τ h : ℝ) (hτ : 0 < τ) (hh : 0 ≤ h) :
    0 < τ / (τ + h) ∧ τ / (τ + h) ≤ 1 := by
  have hden : 0 < τ + h := by linarith
  exact ⟨div_pos hτ hden, (div_le_one hden).mpr (by linarith)⟩

/-- Per-edge frozen partial non-centering `uⱼ = μⱼ + exp(αⱼ φⱼ) vⱼ` has exact inverse
`vⱼ = exp(-αⱼ φⱼ) (uⱼ - μⱼ)` and diagonal log-Jacobian `∑ j, αⱼ φⱼ`. -/
theorem partialCenter_logAbsDet {r : ℕ} (μ α φ v : Fin r → ℝ) :
    (∀ j, Real.exp (-α j * φ j) * ((μ j + Real.exp (α j * φ j) * v j) - μ j) = v j) ∧
      Real.log |(Matrix.diagonal fun j => Real.exp (α j * φ j)).det| = ∑ j : Fin r, α j * φ j := by
  constructor
  · intro j
    rw [add_sub_cancel_left, ← mul_assoc, ← Real.exp_add,
      show -α j * φ j + α j * φ j = 0 by ring, Real.exp_zero, one_mul]
  · rw [Matrix.det_diagonal, ← Real.exp_sum, abs_of_pos (Real.exp_pos _), Real.log_exp]

/-- If `B ∈ ℝ^{m×m}` is symmetric positive definite, then the plate-shared block-diagonal
Kronecker metric `I_K ⊗ B` is symmetric positive definite on `Fin K × Fin m`. -/
theorem plateSharedMetric_spd {K m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.PosDef) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin K) (Fin K) ℝ) B).PosDef := by
  set M := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin K) (Fin K) ℝ) B
  have hSymm : M.IsHermitian := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      have hBsymm : B i₂ i₁ = B i₁ i₂ := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congr_fun (congr_fun hB.1 i₁) i₂
      simp [hBsymm]
    · simp [hk, Ne.symm hk]
  have hBdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun x hx => ?_⟩
  have hquad : dotProduct x (M *ᵥ x) =
      ∑ k : Fin K, dotProduct (fun i => x (k, i)) (B *ᵥ fun i => x (k, i)) := by
    simp only [M, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq]
  change 0 < dotProduct x (M *ᵥ x)
  rw [hquad]
  have hnn : ∀ k : Fin K, 0 ≤ dotProduct (fun i => x (k, i)) (B *ᵥ fun i => x (k, i)) := by
    intro k
    by_cases hk : (fun i => x (k, i)) = 0
    · simp [hk]
    · simpa using (hBdot hk).le
  have hex : ∃ k : Fin K, (fun i => x (k, i)) ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hx
    funext ⟨k, i⟩
    exact congr_fun (hAll k) i
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ => hnn k) ⟨k₀, Finset.mem_univ k₀, by simpa using hBdot hk₀⟩

/-- Subspace SPD matrix geometric mean (`nuts.rs::fit_spd_block_fisher_geom_mean`):
given SPD square roots `S_C² = C` and `S_M² = S_C G S_C`, the matrix `A = S_C S_M⁻¹ S_C` is
symmetric positive definite and satisfies the exact Riccati equation `A G A = C`. -/
theorem subspaceGeometricMean_riccati {b : ℕ} (C G SC SM : Matrix (Fin b) (Fin b) ℝ)
    (hSC : SC.PosDef) (hSM : SM.PosDef)
    (hSC_sq : SC * SC = C) (hSM_sq : SM * SM = SC * G * SC) :
    let A := SC * SM⁻¹ * SC
    A.PosDef ∧ A * G * A = C := by
  intro A
  have hSC_symm : SCᵀ = SC := hSC.isHermitian
  have hSM_symm : SMᵀ = SM := hSM.isHermitian
  have hSM_unit : IsUnit SM.det := isUnit_iff_ne_zero.mpr hSM.det_pos.ne'
  have hSC_unit : IsUnit SC.det := isUnit_iff_ne_zero.mpr hSC.det_pos.ne'
  have hSM_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hSM).2
  have hSM_inv_symm : (SM⁻¹)ᵀ = SM⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSM_symm]
  have hA_symm : A.IsHermitian := by
    change Aᵀ = A
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSC_symm, hSM_inv_symm, Matrix.mul_assoc]
  have hA_pos : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA_symm, fun x hx => ?_⟩
    set y := SC *ᵥ x
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      have := congr_arg (SC⁻¹ *ᵥ ·) h0
      simpa [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSC_unit] using this
    set z := SM⁻¹ *ᵥ y
    have hz : z ≠ 0 := by
      intro h0
      apply hy
      have := congr_arg (SM *ᵥ ·) h0
      simpa [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSM_unit] using this
    have hq : dotProduct x (A *ᵥ x) = dotProduct z (SM *ᵥ z) := by
      have h1 : dotProduct x (A *ᵥ x) = dotProduct y (SM⁻¹ *ᵥ y) := by
        dsimp only [A, y]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hSC_symm, ← Matrix.mulVec_mulVec]
      rw [h1]
      have hSMz : SM *ᵥ z = y := by
        dsimp only [z]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSM_unit, Matrix.one_mulVec]
      change dotProduct y z = dotProduct z (SM *ᵥ z)
      rw [hSMz, dotProduct_comm]
    change 0 < dotProduct x (A *ᵥ x)
    rw [hq]
    simpa using hSM_dot hz
  have hRic : A * G * A = C := by
    calc A * G * A
        = SC * SM⁻¹ * (SC * G * SC) * SM⁻¹ * SC := by
          dsimp only [A]; simp only [Matrix.mul_assoc]
      _ = SC * SM⁻¹ * (SM * SM) * SM⁻¹ * SC := by rw [← hSM_sq]
      _ = SC * ((SM⁻¹ * SM) * (SM * SM⁻¹)) * SC := by simp only [Matrix.mul_assoc]
      _ = SC * SC := by
          rw [Matrix.nonsing_inv_mul _ hSM_unit, Matrix.mul_nonsing_inv _ hSM_unit,
            Matrix.one_mul, Matrix.mul_one]
      _ = C := hSC_sq
  exact ⟨hA_pos, hRic⟩

/-- Exact Woodbury conditional covariance inverse (`schur.rs::WoodburyCollapsedTarget`):
for invertible `D, Σ, M = Σ + X D Xᵀ`, `(D⁻¹ + Xᵀ Σ⁻¹ X) (D - D Xᵀ M⁻¹ X D) = I`. -/
theorem woodbury_conditional_covariance {n p : ℕ}
    (D : Matrix (Fin p) (Fin p) ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hD : IsUnit D.det) (hS : IsUnit Sigma.det)
    (hM : IsUnit (Sigma + X * D * Xᵀ).det) :
    let M := Sigma + X * D * Xᵀ
    (D⁻¹ + Xᵀ * Sigma⁻¹ * X) * (D - D * Xᵀ * M⁻¹ * X * D) = 1 := by
  intro M
  have h1 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD
  have h2 : Sigma⁻¹ * Sigma = 1 := Matrix.nonsing_inv_mul Sigma hS
  have h3 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hcancel : Xᵀ * Sigma⁻¹ * X * D - Xᵀ * Sigma⁻¹ * X * D * Xᵀ * M⁻¹ * X * D =
      Xᵀ * M⁻¹ * X * D := by
    have hsplit : M - Sigma = X * D * Xᵀ := by dsimp only [M]; abel
    calc Xᵀ * Sigma⁻¹ * X * D - Xᵀ * Sigma⁻¹ * X * D * Xᵀ * M⁻¹ * X * D
        = Xᵀ * Sigma⁻¹ * (M - (X * D * Xᵀ)) * M⁻¹ * X * D := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
          have ha : Xᵀ * Sigma⁻¹ * M * M⁻¹ * X * D = Xᵀ * Sigma⁻¹ * X * D := by
            calc Xᵀ * Sigma⁻¹ * M * M⁻¹ * X * D
                = Xᵀ * Sigma⁻¹ * (M * M⁻¹) * X * D := by simp only [Matrix.mul_assoc]
              _ = Xᵀ * Sigma⁻¹ * X * D := by rw [h3, Matrix.mul_one]
          rw [ha]
          simp only [Matrix.mul_assoc]
      _ = Xᵀ * Sigma⁻¹ * Sigma * M⁻¹ * X * D := by
          rw [show M - X * D * Xᵀ = Sigma by dsimp only [M]; abel]
      _ = Xᵀ * M⁻¹ * X * D := by
          calc Xᵀ * Sigma⁻¹ * Sigma * M⁻¹ * X * D
              = Xᵀ * (Sigma⁻¹ * Sigma) * M⁻¹ * X * D := by simp only [Matrix.mul_assoc]
            _ = Xᵀ * M⁻¹ * X * D := by rw [h2, Matrix.mul_one]
  calc (D⁻¹ + Xᵀ * Sigma⁻¹ * X) * (D - D * Xᵀ * M⁻¹ * X * D)
      = D⁻¹ * D - D⁻¹ * D * Xᵀ * M⁻¹ * X * D +
          (Xᵀ * Sigma⁻¹ * X * D - Xᵀ * Sigma⁻¹ * X * D * Xᵀ * M⁻¹ * X * D) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.mul_assoc]
    _ = 1 - Xᵀ * M⁻¹ * X * D + Xᵀ * M⁻¹ * X * D := by
        rw [h1, Matrix.one_mul, hcancel]
    _ = 1 := by abel

/-- Exact matrix determinant lemma (`schur.rs::WoodburyCollapsedTarget`):
`det(D⁻¹ + Xᵀ Σ⁻¹ X) · det(D) · det(Σ) = det(Σ + X D Xᵀ)`. -/
theorem woodbury_matrix_determinant {n p : ℕ}
    (D : Matrix (Fin p) (Fin p) ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hD : IsUnit D.det) (hS : IsUnit Sigma.det) :
    (D⁻¹ + Xᵀ * Sigma⁻¹ * X).det * D.det * Sigma.det = (Sigma + X * D * Xᵀ).det := by
  let : Invertible Sigma := Matrix.invertibleOfIsUnitDet Sigma hS
  have hDinv_unit : IsUnit (D⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hD.ne_zero)
  let : Invertible D⁻¹ := Matrix.invertibleOfIsUnitDet D⁻¹ hDinv_unit
  set B : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := Matrix.fromBlocks Sigma X (-Xᵀ) D⁻¹
  have hL : B.det = Sigma.det * (D⁻¹ + Xᵀ * Sigma⁻¹ * X).det := by
    have h := Matrix.det_fromBlocks₁₁ Sigma X (-Xᵀ) D⁻¹
    have hinv : ⅟Sigma = Sigma⁻¹ := Matrix.invOf_eq_nonsing_inv Sigma
    rw [hinv] at h
    simpa [B, sub_eq_add_neg, neg_mul, Matrix.mul_assoc] using h
  have hR : B.det = (D⁻¹).det * (Sigma + X * D * Xᵀ).det := by
    have h := Matrix.det_fromBlocks₂₂ Sigma X (-Xᵀ) D⁻¹
    have hinv : ⅟(D⁻¹) = D := by
      rw [Matrix.invOf_eq_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hD]
    rw [hinv] at h
    simpa [B, sub_eq_add_neg, Matrix.mul_neg, Matrix.mul_assoc] using h
  have hEq : Sigma.det * (D⁻¹ + Xᵀ * Sigma⁻¹ * X).det = (D⁻¹).det * (Sigma + X * D * Xᵀ).det :=
    hL.symm.trans hR
  have hmul : D.det * (D⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv D hD, Matrix.det_one]
  calc (D⁻¹ + Xᵀ * Sigma⁻¹ * X).det * D.det * Sigma.det
      = D.det * (Sigma.det * (D⁻¹ + Xᵀ * Sigma⁻¹ * X).det) := by ring
    _ = D.det * ((D⁻¹).det * (Sigma + X * D * Xᵀ).det) := by rw [hEq]
    _ = (D.det * (D⁻¹).det) * (Sigma + X * D * Xᵀ).det := by ring
    _ = (Sigma + X * D * Xᵀ).det := by rw [hmul, one_mul]

/-- Exact predicate matching `numenomics_kernels::v06_schedule::v06_early_warmup_exit`. -/
def v06EarlyWarmupExit (metricStable epsAligned noEnergySpikes noFunnelAccepted
    rhatClean lateDivs : ℕ) : Bool :=
  decide (metricStable = 1) && decide (epsAligned = 1) && decide (noEnergySpikes = 1) &&
    decide (noFunnelAccepted = 1) && decide (rhatClean = 1) && decide (lateDivs = 0)

/-- Exact biconditional characterization of `v06_early_warmup_exit`. -/
theorem v06_early_warmup_exit_iff (metricStable epsAligned noEnergySpikes noFunnelAccepted
    rhatClean lateDivs : ℕ) :
    v06EarlyWarmupExit metricStable epsAligned noEnergySpikes noFunnelAccepted
      rhatClean lateDivs = true ↔
      metricStable = 1 ∧ epsAligned = 1 ∧ noEnergySpikes = 1 ∧
        noFunnelAccepted = 1 ∧ rhatClean = 1 ∧ lateDivs = 0 := by
  simp [v06EarlyWarmupExit, and_assoc]

/-- Exact predicate matching `numenomics_kernels::v06_schedule::v06_walnuts_smooth_disable`. -/
def v06WalnutsSmoothDisable (stage2Rough stage3Rough lateDivs unevenDepth
    maxEnergyTailOk : ℕ) : Bool :=
  decide (stage2Rough = 0) && decide (stage3Rough = 0) && decide (lateDivs = 0) &&
    decide (unevenDepth = 0) && decide (maxEnergyTailOk = 1)

/-- Exact biconditional characterization of `v06_walnuts_smooth_disable`. -/
theorem v06_walnuts_smooth_disable_iff (stage2Rough stage3Rough lateDivs unevenDepth
    maxEnergyTailOk : ℕ) :
    v06WalnutsSmoothDisable stage2Rough stage3Rough lateDivs unevenDepth
      maxEnergyTailOk = true ↔
      stage2Rough = 0 ∧ stage3Rough = 0 ∧ lateDivs = 0 ∧
        unevenDepth = 0 ∧ maxEnergyTailOk = 1 := by
  simp [v06WalnutsSmoothDisable, and_assoc]

/-- Exact high-dimensional adaptive production tree-depth policy matching
`numenomics_kernels::v06_schedule::v06_production_max_tree_depth`. -/
def v06ProductionMaxTreeDepth (dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven : ℕ) : ℕ :=
  if decide (200 < dim) && decide (s2Sat = 1) && decide (s2Clean = 1) &&
      decide (s3Rhat = 1) && decide (s3Rough = 0) then
    if decide (s3Ess = 1) && decide (uneven = 0) then 7 else 8
  else 10

/-- `v06_production_max_tree_depth` always returns a valid frozen NUTS depth in `{7, 8, 10}`. -/
theorem v06_production_max_tree_depth_mem
    (dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven : ℕ) :
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 7 ∨
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 8 ∨
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 10 := by
  unfold v06ProductionMaxTreeDepth
  split_ifs <;> simp

/-- Low- and medium-dimensional targets (`dim ≤ 200`) always retain full depth `10`. -/
theorem v06_production_max_tree_depth_low_dim
    (dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven : ℕ) (hdim : dim ≤ 200) :
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 10 := by
  unfold v06ProductionMaxTreeDepth
  have hnot : ¬ (200 < dim) := Nat.not_lt.mpr hdim
  simp [hnot]

/-- Any unsaturated, poorly-mixed, or rough high-dimensional target retains full depth `10`. -/
theorem v06_production_max_tree_depth_unclean_or_rough
    (dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven : ℕ)
    (hbad : s2Sat ≠ 1 ∨ s2Clean ≠ 1 ∨ s3Rhat ≠ 1 ∨ s3Rough ≠ 0) :
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 10 := by
  unfold v06ProductionMaxTreeDepth
  rcases hbad with h | h | h | h <;> simp [h]

/-- Exact biconditional characterization of the aggressive depth-7 cap. -/
theorem v06_production_max_tree_depth_eq_seven_iff
    (dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven : ℕ) :
    v06ProductionMaxTreeDepth dim s2Sat s2Clean s3Rhat s3Ess s3Rough uneven = 7 ↔
      200 < dim ∧ s2Sat = 1 ∧ s2Clean = 1 ∧ s3Rhat = 1 ∧
        s3Ess = 1 ∧ s3Rough = 0 ∧ uneven = 0 := by
  unfold v06ProductionMaxTreeDepth
  split_ifs with hOuter hInner
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOuter hInner
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hOuter
    obtain ⟨h6, h7⟩ := hInner
    simp [h1, h2, h3, h4, h5, h6, h7]
  · constructor
    · intro h; omega
    · rintro ⟨_, _, _, _, hs3Ess, _, huneven⟩
      exact absurd (by simp [hs3Ess, huneven]) hInner
  · constructor
    · intro h; omega
    · rintro ⟨h1, h2, h3, h4, _, h5, _⟩
      exact absurd (by simp [h1, h2, h3, h4, h5]) hOuter

end Cascade.Transforms.CascadeV070
