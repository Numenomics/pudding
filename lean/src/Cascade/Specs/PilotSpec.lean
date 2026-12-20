import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Numenomics Cascade v5.4 — frozen formal specification

This file holds **only** data structures, definitions and target statements.
Every target theorem is a `def … : Prop`. Each proof module must prove exactly
`theorem X : Cascade.Spec.X`, so a statement can never be weakened without
editing this file. Edits here are logged as Spec Findings in `REPORT.md`.

Sources, pinned to `Numenomics/numenomics@d493d01`
(branch `feat/cascade-v5.4-highd-pdmp`, PR #6):

* `docs/CASCADE_DESIGN.md` §0, §1.1–§1.5
* `crates/numenomics-core/src/rng.rs`
* `crates/numenomics-algo/src/transform.rs`
* `crates/numenomics-algo/src/cascade.rs`
* `crates/numenomics-algo/src/math.rs` (`log_add_exp`)

Every definition matches a Rust item line by line. `SPEC_MAPPING.md` gives
the item-by-item table. Floating point is modelled by exact real arithmetic
in Track 1. The bit-level Philox code (Track 2) is modelled exactly by
`BitVec 32`.

The dimension `d : ℕ` is arbitrary everywhere. Nothing is specialised to a
fixed `d`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace Cascade

/-- Points of `ℝ^d`, Rust `&[f64]` of length `d`. Lebesgue measure is `volume`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Squared Euclidean norm `Σ x_i²` (Rust `q` in `q_and_cauchy_from_eps`). -/
def sqn {d : ℕ} (x : Vec d) : ℝ := ∑ i, x i ^ 2

/-- Euclidean norm `‖x‖₂`. Mathlib's norm on `Fin d → ℝ` is the sup norm,
so we spell the Euclidean norm out. -/
def euclNorm {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (sqn x)

/-! ## Scalar kernels -/

/-- `math::log_add_exp` on finite inputs: `max(a, b) + ln_1p(exp(-|a - b|))`. -/
def logAddExp (a b : ℝ) : ℝ := max a b + Real.log (1 + Real.exp (-|a - b|))

/-- `transform::sigmoid`: the two-branch overflow-proof logistic function. -/
def sigmoid (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 / (1 + Real.exp (-x)) else Real.exp x / (1 + Real.exp x)

/-! ## `T_nc`: `FunnelTransform` (transform.rs) -/

/-- `transform::FunnelChild`. `A_i = exp log_a > 0` always.
`log_b = none` is the exact `B_i = 0` branch; `log_b = some lb` means `B_i = exp lb > 0`. -/
structure FunnelChild (d : ℕ) where
  childIdx : Fin d
  parentIdx : Fin d
  alpha : ℝ
  anchorC : ℝ
  logA : ℝ
  logB : Option ℝ
  locOffset : ℝ
  /-- `(a, w_ia, θ*_a)` -/
  locParents : List (Fin d × ℝ × ℝ)

namespace FunnelChild

variable {d : ℕ} (ch : FunnelChild d)

/-- `FunnelChild::log_sigma_and_deriv(θ_k).0`. -/
def logSigma (θk : ℝ) : ℝ :=
  match ch.logB with
  | none => ch.alpha * (θk - ch.anchorC)
  | some lb =>
      0.5 * (logAddExp (ch.logA - 2 * ch.alpha * ch.anchorC) lb -
        logAddExp (ch.logA - 2 * ch.alpha * θk) lb)

/-- `FunnelChild::log_sigma_and_deriv(θ_k).1`. -/
def dLogSigma (θk : ℝ) : ℝ :=
  match ch.logB with
  | none => ch.alpha
  | some lb => ch.alpha * sigmoid (ch.logA - lb - 2 * ch.alpha * θk)

/-- `σ_i(θ_k) = exp(log σ_i(θ_k))` (Rust `sig = log_sig.exp()`). -/
def sigma (θk : ℝ) : ℝ := Real.exp (ch.logSigma θk)

/-- Physical-unit precision model `P_ii(θ_k) = A_i e^{-2 α_i θ_k} + B_i` (CASCADE_DESIGN §1.3 1B.3). -/
def precisionModel (θk : ℝ) : ℝ :=
  Real.exp ch.logA * Real.exp (-2 * ch.alpha * θk) +
    (match ch.logB with
     | none => 0
     | some lb => Real.exp lb)

/-- `mu_hat = loc_offset; for (a, w, a_star) in loc_parents { mu_hat += w * (θ[a] - a_star) }`. -/
def muHat (θ : Vec d) : ℝ :=
  ch.locParents.foldl (fun acc e => acc + e.2.1 * (θ e.1 - e.2.2)) ch.locOffset

end FunnelChild

/-- `transform::FunnelTransform` (`dim = d` is the type index). -/
structure FunnelTransform (d : ℕ) where
  order : List (Fin d)
  children : List (FunnelChild d)

namespace FunnelTransform

variable {d : ℕ} (F : FunnelTransform d)

/-- The scale-children set `C` (child indices). -/
def childIdxs : List (Fin d) := F.children.map (·.childIdx)

/-- `child_slot[i]` as built by `from_parts`. Later slots overwrite earlier ones,
so the *last* child with `child_idx = i` wins. -/
def childSlot (i : Fin d) : Option (FunnelChild d) :=
  (F.children.filter (fun ch => ch.childIdx = i)).getLast?

/-- One iteration of the `for &i in &self.order` loop in `FunnelTransform::forward`. -/
def fwdStep (u : Vec d) (st : Vec d × ℝ) (i : Fin d) : Vec d × ℝ :=
  match F.childSlot i with
  | none => st
  | some ch =>
      let θk := st.1 ch.parentIdx
      let ls := ch.logSigma θk
      let sig := Real.exp ls
      let mu := ch.muHat st.1
      (Function.update st.1 i (mu + sig * u i), st.2 + ls)

/-- `FunnelTransform::forward`: `u ↦ (θ, log|det DT_nc(u)|)`. -/
def forward (u : Vec d) : Vec d × ℝ := F.order.foldl (F.fwdStep u) (u, 0)

/-- `T_nc(u)`. -/
def apply (u : Vec d) : Vec d := (F.forward u).1

/-- The `log_det` accumulated by `FunnelTransform::forward`. -/
def logDet (u : Vec d) : ℝ := (F.forward u).2

/-- `FunnelTransform::inverse`: one pass over `children`, reading the final `θ`. -/
def inverse (θ : Vec d) : Vec d :=
  F.children.foldl
    (fun u ch => Function.update u ch.childIdx
      ((θ ch.childIdx - ch.muHat θ) * Real.exp (-(ch.logSigma (θ ch.parentIdx))))) θ

/-- One iteration of the reverse-topological loop in `FunnelTransform::vjp_with_jacobian`.
State: `(adj, g_u)`. -/
def vjpStep (u θ : Vec d) (st : Vec d × Vec d) (i : Fin d) : Vec d × Vec d :=
  match F.childSlot i with
  | none => (st.1, Function.update st.2 i (st.1 i))
  | some ch =>
      let ls := ch.logSigma (θ ch.parentIdx)
      let dls := ch.dLogSigma (θ ch.parentIdx)
      let sig := Real.exp ls
      let adjI := st.1 i
      let gU := Function.update st.2 i (adjI * sig)
      let adj1 := Function.update st.1 ch.parentIdx
        (st.1 ch.parentIdx + (adjI * (dls * sig * u i) + dls))
      let adj2 := ch.locParents.foldl
        (fun a e => Function.update a e.1 (a e.1 + adjI * e.2.1)) adj1
      (adj2, gU)

/-- `FunnelTransform::vjp_with_jacobian(u, θ, g_θ)`. -/
def vjp (u θ g : Vec d) : Vec d := (F.order.reverse.foldl (F.vjpStep u θ) (g, 0)).2

/-- Structural invariants that CASCADE_DESIGN §1.3 (1B) places on a recovered
funnel plan. `from_parts` does not check them in Rust (Spec Finding F-1).
* `order` is a permutation of `{0..d-1}`;
* each child coordinate has exactly one `FunnelChild`;
* acyclic scale DAG: every scale parent precedes its child in `order`;
* location parents lie in `R \ {p(i)}`;
* all of `R` strictly precedes all of `C` in `order`. -/
structure Valid : Prop where
  order_nodup : F.order.Nodup
  order_complete : ∀ i, i ∈ F.order
  children_nodup : F.childIdxs.Nodup
  parent_before : ∀ ch ∈ F.children, F.order.idxOf ch.parentIdx < F.order.idxOf ch.childIdx
  loc_in_R : ∀ ch ∈ F.children, ∀ e ∈ ch.locParents, e.1 ∉ F.childIdxs ∧ e.1 ≠ ch.parentIdx
  R_before_C : ∀ i j, i ∉ F.childIdxs → j ∈ F.childIdxs → F.order.idxOf i < F.order.idxOf j

end FunnelTransform

/-! ## `T_aff`: `AffineWhitening` (transform.rs) -/

/-- `AffineWhitening::forward`: `u = shift + S w`. -/
def affApply {d : ℕ} (shift : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) : Vec d :=
  shift + S *ᵥ w

/-- Dense SPD square root `S = U diag(λ^{-1/2}) Uᵀ` (`build_dense_whitening`, `d ≤ 128`). -/
def denseS {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (lam : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  U * diagonal (fun k => (Real.sqrt (lam k))⁻¹) * Uᵀ

/-- Stored `s_inv = U diag(λ^{1/2}) Uᵀ`. -/
def denseSInv {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (lam : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  U * diagonal (fun k => Real.sqrt (lam k)) * Uᵀ

/-- Stored `log_det`: `log_det -= 0.5 * lam.ln()` over all eigenvalues. -/
def denseLogDet {d : ℕ} (lam : Vec d) : ℝ := ∑ k, -(0.5 * Real.log (lam k))

/-- DPLR data (`AffineOperator::Dplr`, `d > 128`). The Rust `ritz_vecs` buffer is
row-major `k × d` with vector `j` at `j*d..(j+1)*d`. Here `V i j = ritz_vecs[j*d + i]`,
so the columns of `V` are the Ritz vectors. -/
structure Dplr (d k : ℕ) where
  dInvSqrt : Vec d
  bulk : ℝ
  ritzVals : Fin k → ℝ
  V : Matrix (Fin d) (Fin k) ℝ

namespace Dplr

variable {d k : ℕ} (P : Dplr d k)

/-- `b^{-1/2}` (Rust `bulk.sqrt().recip()`). -/
def beta : ℝ := (Real.sqrt P.bulk)⁻¹

/-- `Δ_j = λ_j^{-1/2} - b^{-1/2}` (Rust `ritz_vals[j].sqrt().recip() - b_inv_sqrt`). -/
def delta (j : Fin k) : ℝ := (Real.sqrt (P.ritzVals j))⁻¹ - P.beta

/-- `S = D^{-1/2} [ b^{-1/2} I + V_k (Λ_k^{-1/2} - b^{-1/2} I_k) V_kᵀ ]`. -/
def S : Matrix (Fin d) (Fin d) ℝ :=
  diagonal P.dInvSqrt * (P.beta • (1 : Matrix (Fin d) (Fin d) ℝ) + P.V * diagonal P.delta * P.Vᵀ)

/-- Gram-corrected `k × k` matrix
`M_k = b^{-1/2} I_k + (Λ_k^{-1/2} - b^{-1/2} I_k)(V_kᵀ V_k)`
(`build_lanczos_dplr_whitening`, entry `delta_i * gram_ij + [i = j] b_inv_sqrt`). -/
def gram : Matrix (Fin k) (Fin k) ℝ :=
  P.beta • (1 : Matrix (Fin k) (Fin k) ℝ) + diagonal P.delta * (P.Vᵀ * P.V)

/-- Stored `log_det = log_det_d_inv_sqrt + (d - k) ln(b^{-1/2}) + log|det M_k|`. -/
def logDetStored : ℝ :=
  (∑ i, Real.log (P.dInvSqrt i)) + ((d : ℝ) - k) * Real.log P.beta + Real.log |P.gram.det|

/-- `AffineWhitening::forward_into`, `Dplr` arm, as an explicit `O(kd)` loop:
`c_j = Δ_j ⟨v_j, w⟩`, `u_i = shift_i + D^{-1/2}_i (β w_i + Σ_j c_j v_{j,i})`. -/
def forwardRust (shift w : Vec d) : Vec d := fun i =>
  shift i + P.dInvSqrt i *
    (P.beta * w i + ∑ j, (P.delta j * ∑ l, P.V l j * w l) * P.V i j)

/-- `AffineWhitening::inverse`, `Dplr` arm, as an explicit `O(kd)` loop:
`y = D^{1/2}(u - shift)`, `c_j = (√λ_j - √b) ⟨v_j, y⟩`, `w = √b y + Σ_j c_j v_j`. -/
def inverseRust (shift u : Vec d) : Vec d :=
  let y : Vec d := fun i => (u i - shift i) / P.dInvSqrt i
  fun i => Real.sqrt P.bulk * y i +
    ∑ j, ((Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) * ∑ l, P.V l j * y l) * P.V i j

/-- The matrix that `inverseRust` applies to `u - shift`. -/
def SInvRust : Matrix (Fin d) (Fin d) ℝ :=
  (Real.sqrt P.bulk • (1 : Matrix (Fin d) (Fin d) ℝ) +
      P.V * diagonal (fun j => Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) * P.Vᵀ) *
    diagonal (fun i => (P.dInvSqrt i)⁻¹)

/-- Exact inverse for a *general* (not necessarily orthonormal) `V`, by the
Woodbury push-through identity with the same Gram-corrected `M_k`:
`S⁻¹ = β⁻¹ (I - V M_k⁻¹ Δ Vᵀ) D^{1/2}`. -/
def SInvWoodbury : Matrix (Fin d) (Fin d) ℝ :=
  (P.beta⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - P.V * P.gram⁻¹ * diagonal P.delta * P.Vᵀ)) *
    diagonal (fun i => (P.dInvSqrt i)⁻¹)

/-- Positivity preconditions guaranteed by the Rust builder
(`d_inv_sqrt > 0`, `bulk ≥ λ_safe > 0`, `ritz_vals ≥ λ_safe > 0`). -/
structure Pos : Prop where
  dInvSqrt_pos : ∀ i, 0 < P.dInvSqrt i
  bulk_pos : 0 < P.bulk
  ritz_pos : ∀ j, 0 < P.ritzVals j

end Dplr

/-! ## `T_qtm`: `QuadraticShear` (transform.rs) -/

/-- `transform::QuadraticShear`. The `basis` columns on `free_indices` are
embedded as a `d × r` matrix `Q` (zero rows outside `U_free`). -/
structure QuadraticShear (d : ℕ) where
  r : ℕ
  Q : Matrix (Fin d) (Fin r) ℝ
  /-- strictly lower-triangular `(c, p, q_cp)` with `p < c` -/
  coeffs : List (Fin r × Fin r × ℝ)

namespace QuadraticShear

variable {d : ℕ} (sh : QuadraticShear d)

/-- `delta[c] += q_cp * v[p] * v[p]` over `coeffs`. -/
def delta (v : Fin sh.r → ℝ) : Fin sh.r → ℝ :=
  sh.coeffs.foldl (fun δ e => Function.update δ e.1 (δ e.1 + e.2.2 * v e.2.1 * v e.2.1)) 0

/-- `QuadraticShear::forward`: `w = z + Q δ(Qᵀ z)`. -/
def apply (z : Vec d) : Vec d := z + sh.Q *ᵥ sh.delta (sh.Qᵀ *ᵥ z)

/-- Forward substitution in `QuadraticShear::inverse`:
`v = y; for c in 0..r { v[c] = y[c] - Σ_{(c,p,q)} q v[p]² }`. -/
def solveV (y : Fin sh.r → ℝ) : Fin sh.r → ℝ :=
  (List.finRange sh.r).foldl
    (fun v c => Function.update v c
      (y c - sh.coeffs.foldl (fun s e => if e.1 = c then s + e.2.2 * v e.2.1 * v e.2.1 else s) 0))
    y

/-- `QuadraticShear::inverse`: `y = Qᵀ w`, solve `v`, `z = w + Q (v - y)`. -/
def inverse (w : Vec d) : Vec d :=
  w + sh.Q *ᵥ (sh.solveV (sh.Qᵀ *ᵥ w) - sh.Qᵀ *ᵥ w)

/-- Orthonormal ridge basis and strictly lower-triangular coefficients. -/
structure Valid : Prop where
  orthonormal : sh.Qᵀ * sh.Q = 1
  strictly_lower : ∀ e ∈ sh.coeffs, e.2.1 < e.1

end QuadraticShear

/-! ## Frozen composite `T = T_nc ∘ T_aff ∘ T_qtm` and the pulled-back density -/

/-- `transform::FrozenTransform`, with the affine operator as an explicit matrix `S`.
Its stored `log_det` is `log |det S|`; the `Dplr` theorems above connect it to the
Rust Gram-corrected formula. -/
structure FrozenTransform (d : ℕ) where
  funnel : FunnelTransform d
  shift : Vec d
  S : Matrix (Fin d) (Fin d) ℝ
  shear : QuadraticShear d

namespace FrozenTransform

variable {d : ℕ} (T : FrozenTransform d)

/-- `FrozenTransform::forward`: `θ = T_nc(T_aff(T_qtm(z)))`. -/
def apply (z : Vec d) : Vec d := T.funnel.apply (affApply T.shift T.S (T.shear.apply z))

/-- `FrozenTransform::forward_into` return value: `log_det_nc + affine.log_det()`
(`T_qtm` contributes `0`). -/
def logDetRust (z : Vec d) : ℝ :=
  T.funnel.logDet (affApply T.shift T.S (T.shear.apply z)) + Real.log |T.S.det|

structure Valid : Prop where
  funnel : T.funnel.Valid
  S_det_ne : T.S.det ≠ 0
  shear : T.shear.Valid

end FrozenTransform

/-- `FlattenedEvaluator` density: `exp(ℓ̃_z(z)) = exp(ℓ_u(T z) + log|det DT(z)|)`. -/
def pulledDensity {d : ℕ} (ℓ : Vec d → ℝ) (T : FrozenTransform d) (z : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ℓ (T.apply z) + T.logDetRust z))

/-- Unnormalised target `π_θ(dθ) = exp(ℓ_u(θ)) dθ`. -/
def targetMeasure {d : ℕ} (ℓ : Vec d → ℝ) : Measure (Vec d) :=
  volume.withDensity fun θ => ENNReal.ofReal (Real.exp (ℓ θ))

/-- Unnormalised pulled-back measure `π̃_z(dz) = exp(ℓ̃_z(z)) dz`. -/
def pulledMeasure {d : ℕ} (ℓ : Vec d → ℝ) (T : FrozenTransform d) : Measure (Vec d) :=
  volume.withDensity (pulledDensity ℓ T)

/-! ## Route A: 5-component defensive mixture `q_0` (cascade.rs `DefensiveMixture`) -/

/-- `transform::LocalChart`: center `μ_k`, scale `L_k`, weight `π_k`. -/
structure Chart (d : ℕ) where
  center : Vec d
  L : Matrix (Fin d) (Fin d) ℝ
  weight : ℝ

/-- Whitened chart coordinates `ε = L_k⁻¹ (z - μ_k)` (`compute_chart_whitened_coords`). -/
def Chart.eps {d : ℕ} (ch : Chart d) (z : Vec d) : Vec d := ch.L⁻¹ *ᵥ (z - ch.center)

/-- Standard Gaussian density on `ℝ^d`: `exp(-d·½ln 2π - ½q)`. -/
def gaussStd (d : ℕ) (ε : Vec d) : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-0.5 * sqn ε)

/-- Elliptical Student-`t_ν` with scale `s·I` (`make_t`):
`lgamma((ν+d)/2) - lgamma(ν/2) - ½ d ln(νπ) - d ln s - (ν+d)/2 · ln_1p(q / (ν s²))`. -/
def studentT (d : ℕ) (ν s : ℝ) (ε : Vec d) : ℝ :=
  Real.Gamma ((ν + d) / 2) / (Real.Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * s ^ d) *
    (1 + sqn ε / (ν * s ^ 2)) ^ (-(ν + d) / 2)

/-- Independent product Cauchy with scale `s` (`log_w4_minus_d_cauchy - Σ ln_1p(0.25 e²)` for `s = 2`). -/
def cauchyProd (d : ℕ) (s : ℝ) (ε : Vec d) : ℝ :=
  ∏ j, 1 / (π * s * (1 + (ε j / s) ^ 2))

/-- `MIX_WEIGHTS = [0.50, 0.25, 0.15, 0.05, 0.05]` over
`[N, t_7(1.15), t_3(1.5), t_1^ell(2.0), t_1^prod(2.0)]` in whitened coordinates. -/
def comp5 (d : ℕ) (ε : Vec d) : ℝ :=
  0.50 * gaussStd d ε + 0.25 * studentT d 7 1.15 ε + 0.15 * studentT d 3 1.5 ε +
    0.05 * studentT d 1 2 ε + 0.05 * cauchyProd d 2 ε

/-- `q_0(z) = Σ_k π_k |det L_k|⁻¹ comp5(L_k⁻¹ (z - μ_k))` (`log_density_with_scratch`
evaluates the log of this by log-sum-exp). -/
def q0 {d K : ℕ} (charts : Fin K → Chart d) (z : Vec d) : ℝ :=
  ∑ k, (charts k).weight * |(charts k).L.det|⁻¹ * comp5 d ((charts k).eps z)

/-- Mixture preconditions: `π_k > 0`, `Σ π_k = 1`, invertible chart scales.
The doc's floor `π_k ≥ 0.05/K` is stronger than `π_k > 0` and is not needed. -/
structure MixtureValid {d K : ℕ} (charts : Fin K → Chart d) : Prop where
  weight_pos : ∀ k, 0 < (charts k).weight
  weight_sum : ∑ k, (charts k).weight = 1
  det_ne : ∀ k, (charts k).L.det ≠ 0

/-- Law of one Route A draw. -/
def q0Measure {d K : ℕ} (charts : Fin K → Chart d) : Measure (Vec d) :=
  volume.withDensity fun z => ENNReal.ofReal (q0 charts z)

/-- Raw importance weight `w = exp(log w)`, `log w = ℓ̃_z(z) - log q_0(z)`.
`γ = exp ℓ̃_z`, with `γ = 0` encoding `EvalOutcome::OutsideSupport` (`log w = -∞`). -/
def isWeight {d K : ℕ} (γ : Vec d → ℝ≥0∞) (charts : Fin K → Chart d) (z : Vec d) : ℝ≥0∞ :=
  γ z / ENNReal.ofReal (q0 charts z)

/-- Raw evidence estimator `Ẑ = (1/M) Σ_{i<M} w(z_i)` (Route A, `assemble_weighted_outcome`
reports `log Ẑ = logsumexp(log w) - ln M`). -/
def zHat {d : ℕ} (M : ℕ) (w : Vec d → ℝ≥0∞) (zs : ℕ → Vec d) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range M, w (zs i)

/-- A frozen Phase 1/2 plan: geometry `T`, defensive charts, and `M_prod`. -/
structure Plan (d : ℕ) where
  T : FrozenTransform d
  K : ℕ
  charts : Fin K → Chart d
  M : ℕ

/-- `K = 1` standardized chart `(μ̃_1 = 0, L̃_1 = I, π_1 = 1)` (Single Coordinate Contract). -/
def stdChart (d : ℕ) : Chart d := ⟨0, 1, 1⟩

/-- Population `ESS / M = 1 / ∫ p² / q` for a normalised target density `p`. -/
def essFrac {d : ℕ} (p q : Vec d → ℝ) : ℝ := 1 / ∫ z, p z ^ 2 / q z

/-! ## Track 2 mirror: `numenomics-core::rng` and `stage_chain_id` (bit-exact) -/

namespace Rng

abbrev U32 := BitVec 32

def PHILOX_M4X32_0 : U32 := 0xD2511F53
def PHILOX_M4X32_1 : U32 := 0xCD9E8D57
def PHILOX_W32_0 : U32 := 0x9E3779B9
def PHILOX_W32_1 : U32 := 0xBB67AE85

/-- `[u32; 4]` -/
structure Ctr4 where
  w0 : U32
  w1 : U32
  w2 : U32
  w3 : U32
deriving DecidableEq

/-- `[u32; 2]` -/
structure Key2 where
  k0 : U32
  k1 : U32
deriving DecidableEq

/-- `Philox4x32::round`. -/
def round (ctr : Ctr4) (key : Key2) : Ctr4 :=
  let prod0 : BitVec 64 := PHILOX_M4X32_0.setWidth 64 * ctr.w0.setWidth 64
  let lo0 : U32 := prod0.setWidth 32
  let hi0 : U32 := (prod0 >>> 32).setWidth 32
  let prod1 : BitVec 64 := PHILOX_M4X32_1.setWidth 64 * ctr.w2.setWidth 64
  let lo1 : U32 := prod1.setWidth 32
  let hi1 : U32 := (prod1 >>> 32).setWidth 32
  ⟨hi1 ^^^ ctr.w1 ^^^ key.k0, lo1, hi0 ^^^ ctr.w3 ^^^ key.k1, lo0⟩

/-- `Philox4x32::bump_key`. -/
def bumpKey (key : Key2) : Key2 := ⟨key.k0 + PHILOX_W32_0, key.k1 + PHILOX_W32_1⟩

/-- The `while r < 10` loop of `Philox4x32::block`. -/
def blockLoop (r : ℕ) (ctr : Ctr4) (key : Key2) : Ctr4 :=
  if r < 10 then blockLoop (r + 1) (round ctr key) (if r < 9 then bumpKey key else key) else ctr
termination_by 10 - r

/-- `Philox4x32::block`. -/
def block (ctr : Ctr4) (key : Key2) : Ctr4 := blockLoop 0 ctr key

/-- `Philox4x32::derive_phase_key`. -/
def derivePhaseKey (rootSeed : BitVec 64) (phase : U32) : Key2 :=
  let base : Key2 := ⟨rootSeed.setWidth 32, (rootSeed >>> 32).setWidth 32⟩
  let mixed := block ⟨phase, 0x517CC1B7, 0x27220A95, 0⟩ base
  ⟨mixed.w0, mixed.w1⟩

/-- `transform::stage_chain_id`. -/
def stageChainId (stageTag localId : U32) : U32 := (stageTag <<< 20) ||| (localId &&& 0x000FFFFF)

def STAGE_SCOUT : U32 := 1
def STAGE_FUNNEL : U32 := 2
def STAGE_CHART : U32 := 3
def STAGE_WHITEN : U32 := 4
def STAGE_QTM : U32 := 5
def STAGE_GATE_PILOT : U32 := 6
def STAGE_TIER0_PROD : U32 := 7
def STAGE_TIER1_PILOT : U32 := 8
def STAGE_TIER1_PROD : U32 := 9
def STAGE_SMC_PILOT : U32 := 10
def STAGE_SMC_PROD : U32 := 11
def STAGE_NUTS : U32 := 12
def STAGE_BRIDGE : U32 := 13
def STAGE_BASIN : U32 := 14

def allStages : List U32 :=
  [STAGE_SCOUT, STAGE_FUNNEL, STAGE_CHART, STAGE_WHITEN, STAGE_QTM, STAGE_GATE_PILOT,
    STAGE_TIER0_PROD, STAGE_TIER1_PILOT, STAGE_TIER1_PROD, STAGE_SMC_PILOT, STAGE_SMC_PROD,
    STAGE_NUTS, STAGE_BRIDGE, STAGE_BASIN]

/-- Counter block layout in `Substream::refill`: `[subdraw_lane, step_lo, step_hi, chain_id]`. -/
def ctrOf (lane : U32) (step : BitVec 64) (chainId : U32) : Ctr4 :=
  ⟨lane, step.setWidth 32, (step >>> 32).setWidth 32, chainId⟩

def Ctr4.get (c : Ctr4) : ℕ → U32
  | 0 => c.w0
  | 1 => c.w1
  | 2 => c.w2
  | _ => c.w3

/-- `numenomics_core::rng::Substream` (the `spare_normal` cache is irrelevant to `next_u32`). -/
structure Substream where
  key : Key2
  chainId : U32
  stepIdx : BitVec 64
  subdrawLane : U32
  buffer : Ctr4
  bufIdx : ℕ

/-- `Substream::from_phase_key`. -/
def Substream.fromPhaseKey (key : Key2) (chainId : U32) (stepIdx : BitVec 64) : Substream :=
  ⟨key, chainId, stepIdx, 0, ⟨0, 0, 0, 0⟩, 4⟩

/-- `Substream::refill`. -/
def Substream.refill (s : Substream) : Substream :=
  { s with buffer := block (ctrOf s.subdrawLane s.stepIdx s.chainId) s.key,
           subdrawLane := s.subdrawLane + 1,
           bufIdx := 0 }

/-- `Substream::next_u32`. -/
def Substream.nextU32 (s : Substream) : U32 × Substream :=
  let s := if 4 ≤ s.bufIdx then s.refill else s
  (s.buffer.get s.bufIdx, { s with bufIdx := s.bufIdx + 1 })

/-- The `n`-th word (0-based) drawn by repeated `next_u32` calls. -/
def Substream.nthWord (s : Substream) : ℕ → U32
  | 0 => s.nextU32.1
  | n + 1 => s.nextU32.2.nthWord n

end Rng

/-! # Target statements -/

namespace Spec

open FunnelTransform

/-! ### Scalars (`math::log_add_exp`, `transform::sigmoid`) -/

/-- The overflow-proof `log_add_exp` equals `log(e^a + e^b)`. -/
def logAddExp_eq : Prop := ∀ a b : ℝ, logAddExp a b = Real.log (Real.exp a + Real.exp b)

/-- The two-branch `sigmoid` equals `1 / (1 + e^{-x})` and lies in `(0, 1)`. -/
def sigmoid_eq : Prop :=
  ∀ x : ℝ, sigmoid x = 1 / (1 + Real.exp (-x)) ∧ 0 < sigmoid x ∧ sigmoid x < 1

/-! ### `T_nc` -/

/-- Both branches: `log σ_i(θ_k) = ½ log((A e^{-2αc} + B) / (A e^{-2αθ_k} + B))`. -/
def logSigma_closed_form : Prop :=
  ∀ (d : ℕ) (ch : FunnelChild d) (θk : ℝ),
    ch.logSigma θk = 0.5 * Real.log (ch.precisionModel ch.anchorC / ch.precisionModel θk)

/-- `d/dθ_k log σ_i = α_i sigmoid(log A_i - log B_i - 2 α_i θ_k)` (`B_i > 0`), `= α_i` (`B_i = 0`),
and `|d log σ_i| ≤ |α_i|` (exact bounded derivative). -/
def logSigma_hasDerivAt : Prop :=
  ∀ (d : ℕ) (ch : FunnelChild d) (θk : ℝ),
    HasDerivAt ch.logSigma (ch.dLogSigma θk) θk ∧
    (∀ lb, ch.logB = some lb →
      ch.dLogSigma θk = ch.alpha * (1 / (1 + Real.exp (-(ch.logA - lb - 2 * ch.alpha * θk))))) ∧
    (ch.logB = none → ch.dLogSigma θk = ch.alpha) ∧
    |ch.dLogSigma θk| ≤ |ch.alpha|

/-- `T_nc⁻¹ ∘ T_nc = id`. -/
def tnc_left_inverse : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ u, F.inverse (F.apply u) = u

/-- `T_nc ∘ T_nc⁻¹ = id`. -/
def tnc_right_inverse : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ θ, F.apply (F.inverse θ) = θ

/-- `T_nc` and its explicit inverse are `C²`. -/
def tnc_contDiff : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ContDiff ℝ 2 F.apply ∧ ContDiff ℝ 2 F.inverse

/-- `D T_nc(u)` is lower-triangular in the topological `order`, with diagonal
`σ_i(θ_{p(i)})` on children and `1` on `R`. -/
def tnc_jacobian_triangular : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ (u : Vec d) (i j : Fin d),
    (F.order.idxOf i < F.order.idxOf j → fderiv ℝ F.apply u (Pi.single j 1) i = 0) ∧
    fderiv ℝ F.apply u (Pi.single i 1) i =
      (match F.childSlot i with
       | none => 1
       | some ch => ch.sigma (F.apply u ch.parentIdx))

/-- `det D T_nc(u) = ∏_i σ_i(θ_{p(i)}) > 0`. -/
def tnc_det : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ u : Vec d,
    (fderiv ℝ F.apply u).det = (F.children.map fun ch => ch.sigma (F.apply u ch.parentIdx)).prod ∧
    0 < (fderiv ℝ F.apply u).det

/-- The `log_det` accumulated by Rust `forward` is `log |det D T_nc(u)|`. -/
def tnc_logDet : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ u : Vec d,
    F.logDet u = Real.log |(fderiv ℝ F.apply u).det|

/-- Reverse-topological VJP correctness: for any `ℓ` with gradient `g` at `T_nc(u)`,
`vjp_with_jacobian(u, T_nc u, g)` is the gradient of `u ↦ ℓ(T_nc u) + log|det D T_nc(u)|`,
i.e. `D T_ncᵀ g + ∇ log|det D T_nc|`. -/
def tnc_vjp : Prop :=
  ∀ (d : ℕ) (F : FunnelTransform d), F.Valid → ∀ (ℓ : Vec d → ℝ) (u g : Vec d),
    HasFDerivAt ℓ (∑ j, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
      (F.apply u) →
    HasFDerivAt (fun u' => ℓ (F.apply u') + F.logDet u')
      (∑ j, F.vjp u (F.apply u) g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
      u

/-! ### `T_aff` -/

/-- Dense SPD: `S = U Λ^{-1/2} Uᵀ` is symmetric positive definite, the stored
`s_inv` is its exact inverse, and the stored `log_det` is `log |det S|`. -/
def dense_whitening : Prop :=
  ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) (lam : Vec d), Uᵀ * U = 1 → (∀ k, 0 < lam k) →
    (denseS U lam)ᵀ = denseS U lam ∧ (denseS U lam).PosDef ∧
    denseS U lam * denseSInv U lam = 1 ∧ denseSInv U lam * denseS U lam = 1 ∧
    Real.log |(denseS U lam).det| = denseLogDet lam

/-- The Rust `O(kd)` forward loop computes `shift + S w`. -/
def dplr_forward_eq : Prop :=
  ∀ (d k : ℕ) (P : Dplr d k) (shift w : Vec d), P.forwardRust shift w = affApply shift P.S w

/-- The Rust `O(kd)` inverse loop computes `SInvRust (u - shift)`. -/
def dplr_inverseRust_eq : Prop :=
  ∀ (d k : ℕ) (P : Dplr d k) (shift u : Vec d), P.inverseRust shift u = P.SInvRust *ᵥ (u - shift)

/-- Matrix determinant lemma (no orthonormality needed):
`det S · β^k = (∏ D^{-1/2}_i) β^d det M_k`, and when `det M_k ≠ 0` the stored
Gram-corrected `log_det` is exactly `log |det S|`. -/
def dplr_det_lemma : Prop :=
  ∀ (d k : ℕ) (P : Dplr d k), P.Pos →
    P.S.det * P.beta ^ k = (∏ i, P.dInvSqrt i) * P.beta ^ d * P.gram.det ∧
    (P.gram.det ≠ 0 → Real.log |P.S.det| = P.logDetStored)

/-- Woodbury: for a general `V`, `S` is invertible iff `det M_k ≠ 0`, and then
`SInvWoodbury` is its exact two-sided inverse (`O(kd)` plus one `k × k` solve). -/
def dplr_woodbury : Prop :=
  ∀ (d k : ℕ) (P : Dplr d k), P.Pos →
    (P.S.det ≠ 0 ↔ P.gram.det ≠ 0) ∧
    (P.gram.det ≠ 0 → P.S * P.SInvWoodbury = 1 ∧ P.SInvWoodbury * P.S = 1)

/-- Orthonormal Ritz vectors (`V_kᵀ V_k = I_k`): the Rust `inverse` is exact, `M_k` is
diagonal-positive, and `log|det S| = Σ log D^{-1/2}_i - ½(d-k) log b - ½ Σ log λ_j`. -/
def dplr_orthonormal : Prop :=
  ∀ (d k : ℕ) (P : Dplr d k), P.Pos → P.Vᵀ * P.V = 1 →
    P.S * P.SInvRust = 1 ∧ P.SInvRust * P.S = 1 ∧ 0 < P.gram.det ∧
    Real.log |P.S.det| =
      (∑ i, Real.log (P.dInvSqrt i)) - 0.5 * ((d : ℝ) - k) * Real.log P.bulk -
        0.5 * ∑ j, Real.log (P.ritzVals j)

/-- Spec Finding F-2 witness: without orthonormality, the Rust `inverse` is not `S⁻¹`. -/
def dplr_rust_inverse_needs_orthonormal : Prop :=
  ∃ (P : Dplr 1 1), P.Pos ∧ P.gram.det ≠ 0 ∧ P.SInvRust * P.S ≠ 1

/-! ### `T_qtm` -/

/-- `T_qtm(0) = 0` and `D T_qtm(0) = I`. -/
def tqtm_origin : Prop :=
  ∀ (d : ℕ) (sh : QuadraticShear d), sh.Valid →
    sh.apply 0 = 0 ∧ HasFDerivAt sh.apply (ContinuousLinearMap.id ℝ (Vec d)) 0

/-- Global bijectivity with the explicit Rust inverse. -/
def tqtm_inverse : Prop :=
  ∀ (d : ℕ) (sh : QuadraticShear d), sh.Valid →
    (∀ z, sh.inverse (sh.apply z) = z) ∧ (∀ w, sh.apply (sh.inverse w) = w)

/-- `T_qtm` and its inverse are `C²`, and `det D T_qtm(z) = 1` for every `z`
(so `log|det D T_qtm| ≡ 0`). -/
def tqtm_volume_preserving : Prop :=
  ∀ (d : ℕ) (sh : QuadraticShear d), sh.Valid →
    ContDiff ℝ 2 sh.apply ∧ ContDiff ℝ 2 sh.inverse ∧ ∀ z, (fderiv ℝ sh.apply z).det = 1

/-- For square orthogonal `Q`, the Rust form `z + Q δ(Qᵀ z)` is the design-doc form
`Q S(Qᵀ z)` with `S(v)_c = v_c + Σ_{p<c} q_{cp} v_p²`. -/
def tqtm_square_form : Prop :=
  ∀ (d : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) (coeffs : List (Fin d × Fin d × ℝ)) (z : Vec d),
    Q * Qᵀ = 1 →
    (⟨d, Q, coeffs⟩ : QuadraticShear d).apply z =
      Q *ᵥ (Qᵀ *ᵥ z + (⟨d, Q, coeffs⟩ : QuadraticShear d).delta (Qᵀ *ᵥ z))

/-! ### Composite and pullback measure -/

/-- `T` is a `C²` bijection and the Rust `log_det` equals `log |det D T(z)|`. -/
def frozen_diffeo : Prop :=
  ∀ (d : ℕ) (T : FrozenTransform d), T.Valid →
    Function.Bijective T.apply ∧ ContDiff ℝ 2 T.apply ∧
    ∀ z, T.logDetRust z = Real.log |(fderiv ℝ T.apply z).det|

/-- Generic change of variables on `ℝ^d`: any differentiable bijection `T` pushes
`f(T z) |det DT(z)| dz` forward to `f(θ) dθ`. -/
def pullback_generic : Prop :=
  ∀ (d : ℕ) (T : Vec d → Vec d) (T' : Vec d → (Vec d →L[ℝ] Vec d)),
    (∀ z, HasFDerivAt T (T' z) z) → Function.Bijective T →
    ∀ f : Vec d → ℝ≥0∞, Measurable f →
      Measure.map T (volume.withDensity fun z => f (T z) * ENNReal.ofReal |(T' z).det|) =
        volume.withDensity f

/-- Pullback measure theorem: `T = T_nc ∘ T_aff ∘ T_qtm` pushes `exp(ℓ̃_z) dz` forward
to `exp(ℓ_u) dθ`; after normalising by `Z`, the pulled-back probability measure is
pushed forward to the exact target `π_θ`. -/
def pullback_measure : Prop :=
  ∀ (d : ℕ) (T : FrozenTransform d), T.Valid → ∀ ℓ : Vec d → ℝ, Measurable ℓ →
    Measure.map T.apply (pulledMeasure ℓ T) = targetMeasure ℓ ∧
    ∀ Z : ℝ≥0∞, Z = targetMeasure ℓ Set.univ →
      Measure.map T.apply (Z⁻¹ • pulledMeasure ℓ T) = Z⁻¹ • targetMeasure ℓ

/-- Evidence invariance: `∫ exp(ℓ̃_z) dz = ∫ exp(ℓ_u) dθ = Z` for every valid frozen `T`. -/
def evidence_invariant : Prop :=
  ∀ (d : ℕ) (T : FrozenTransform d), T.Valid → ∀ ℓ : Vec d → ℝ, Measurable ℓ →
    ∫⁻ z, pulledDensity ℓ T z = ∫⁻ θ, ENNReal.ofReal (Real.exp (ℓ θ))

/-! ### Route A -/

/-- The three component families are probability densities on `ℝ^d`. -/
def components_normalized : Prop :=
  ∀ d : ℕ,
    ∫⁻ ε, ENNReal.ofReal (gaussStd d ε) = 1 ∧
    (∀ ν s : ℝ, 0 < ν → 0 < s → ∫⁻ ε, ENNReal.ofReal (studentT d ν s ε) = 1) ∧
    (∀ s : ℝ, 0 < s → ∫⁻ ε, ENNReal.ofReal (cauchyProd d s ε) = 1)

/-- `q_0` is a continuous, strictly positive probability density. -/
def q0_density : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    Continuous (q0 charts) ∧ (∀ z, 0 < q0 charts z) ∧
    ∫⁻ z, ENNReal.ofReal (q0 charts z) = 1

/-- Unbiasedness of the raw evidence conditional on a frozen plan `(T, q_0, M_prod)`:
for `M ≥ 1` fresh i.i.d. draws from `q_0`, `𝔼[Ẑ] = ∫ γ = Z`. -/
def zhat_unbiased_conditional : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ γ : Vec d → ℝ≥0∞, Measurable γ → ∀ M : ℕ, 1 ≤ M →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (zs : ℕ → Ω → Vec d),
      (∀ i, Measurable (zs i)) → (∀ i, P.map (zs i) = q0Measure charts) → iIndepFun zs P →
      ∫⁻ ω, zHat M (isWeight γ charts) (fun i => zs i ω) ∂P = ∫⁻ z, γ z

/-- Tower property across phases. Phases 1–2 consume `ω₁ ∈ Ω₁` and freeze
`plan ω₁ = (T, q_0, M_prod)`. Phase 3 consumes an independent `ω₂ ∈ Ω₂`
(the disjoint `STAGE_TIER0_PROD` substream). Given the plan, the Phase 3 draws are
i.i.d. `q_0`. Then `𝔼[Ẑ | plan] = Z` for every plan, and `𝔼[Ẑ] = Z` overall,
where `Z = ∫ exp(ℓ_u)` is the target evidence. -/
def zhat_unbiased_tower : Prop :=
  ∀ (d : ℕ) (ℓ : Vec d → ℝ), Measurable ℓ →
  ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (plan : Ω₁ → Plan d) (zs : Plan d → ℕ → Ω₂ → Vec d),
    (∀ ω, (plan ω).T.Valid ∧ MixtureValid (plan ω).charts ∧ 1 ≤ (plan ω).M) →
    (∀ p i, Measurable (zs p i)) →
    (∀ ω i, P₂.map (zs (plan ω) i) = q0Measure (plan ω).charts) →
    (∀ ω, iIndepFun (zs (plan ω)) P₂) →
    AEMeasurable (fun ω : Ω₁ × Ω₂ =>
      zHat (plan ω.1).M (isWeight (pulledDensity ℓ (plan ω.1).T) (plan ω.1).charts)
        (fun i => zs (plan ω.1) i ω.2)) (P₁.prod P₂) →
    (∀ ω₁, ∫⁻ ω₂, zHat (plan ω₁).M (isWeight (pulledDensity ℓ (plan ω₁).T) (plan ω₁).charts)
        (fun i => zs (plan ω₁) i ω₂) ∂P₂ = ∫⁻ θ, ENNReal.ofReal (Real.exp (ℓ θ))) ∧
    ∫⁻ ω, zHat (plan ω.1).M (isWeight (pulledDensity ℓ (plan ω.1).T) (plan ω.1).charts)
        (fun i => zs (plan ω.1) i ω.2) ∂(P₁.prod P₂) = ∫⁻ θ, ENNReal.ofReal (Real.exp (ℓ θ))

/-- Exact `0.50` Gaussian ESS floor for every `d`: with `K = 1`, `p_z = N(0, I_d)`
and the matched standardized chart, `∫ p_z² / q_0 ≤ 2`, so `ESS / M ≥ 1/2`. -/
def ess_floor_gaussian : Prop :=
  ∀ d : ℕ,
    (∫⁻ z, ENNReal.ofReal (gaussStd d z ^ 2 / q0 (fun _ : Fin 1 => stdChart d) z)) ≤ 2 ∧
    Integrable (fun z => gaussStd d z ^ 2 / q0 (fun _ : Fin 1 => stdChart d) z) ∧
    (1 / 2 : ℝ) ≤ essFrac (gaussStd d) (q0 (fun _ : Fin 1 => stdChart d))

/-- `χ²` finiteness (a): polynomial elliptical tails `p_z(z) ≤ C ‖z‖^{-(d+ν)}` outside a
ball of radius `R > 0`, `p_z` locally `L²` on that ball, and `ν > 1/2`. Any valid
mixture works; the bound comes from the `0.05 t_1^ell` component. -/
def chi2_finite_elliptical : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ p : Vec d → ℝ, Measurable p → (∀ z, 0 ≤ p z) →
    ∀ R C ν : ℝ, 0 < R → 1 / 2 < ν →
      IntegrableOn (fun z => p z ^ 2) {z | euclNorm z ≤ R} →
      (∀ z, R ≤ euclNorm z → p z ≤ C * euclNorm z ^ (-((d : ℝ) + ν))) →
      ∫⁻ z, ENNReal.ofReal (p z ^ 2 / q0 charts z) < ∞

/-- `χ²` finiteness (b): independent product tails in the whitened frame of some chart
`k` (the "pre-rotation frame"), `p_z(z) ≤ C ∏_j (1 + ε_j²)^{-(1+ν_j)/2}` with
`ε = L_k⁻¹(z - μ_k)` and every `ν_j > 1/2`, via the `0.05 t_1^prod` component. -/
def chi2_finite_product : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts → ∀ k : Fin K,
    ∀ p : Vec d → ℝ, Measurable p → (∀ z, 0 ≤ p z) →
    ∀ (C : ℝ) (ν : Fin d → ℝ), (∀ j, 1 / 2 < ν j) →
      (∀ z, p z ≤ C * ∏ j, (1 + (charts k).eps z j ^ 2) ^ (-(1 + ν j) / 2)) →
      ∫⁻ z, ENNReal.ofReal (p z ^ 2 / q0 charts z) < ∞

/-- (b) in the standardized `K = 1` frame: `p_z(z) ≤ C ∏_j (1 + z_j²)^{-(1+ν_j)/2}`. -/
def chi2_finite_product_std : Prop :=
  ∀ (d : ℕ) (p : Vec d → ℝ), Measurable p → (∀ z, 0 ≤ p z) →
    ∀ (C : ℝ) (ν : Fin d → ℝ), (∀ j, 1 / 2 < ν j) →
      (∀ z, p z ≤ C * ∏ j, (1 + z j ^ 2) ^ (-(1 + ν j) / 2)) →
      ∫⁻ z, ENNReal.ofReal (p z ^ 2 / q0 (fun _ : Fin 1 => stdChart d) z) < ∞

/-! ### Track 2: Philox and `stage_chain_id` (bit-exact) -/

open Rng

/-- One Philox round is a bijection of `(u32)^4` for every 64-bit key. -/
def philox_round_bijective : Prop := ∀ key : Key2, Function.Bijective (fun c => round c key)

/-- The full 10-round `Philox4x32::block` is a bijection for every key. -/
def philox_block_bijective : Prop := ∀ key : Key2, Function.Bijective (fun c => block c key)

/-- The 14 stage tags are distinct and lie in `1..14`. -/
def stage_tags_distinct : Prop :=
  allStages.Nodup ∧ ∀ s ∈ allStages, 1 ≤ s.toNat ∧ s.toNat ≤ 14

/-- `stage_chain_id` is injective on `stage_tag < 2^12`, `local_id < 2^20`
(this covers all 14 Cascade stages). -/
def stage_chain_id_injective : Prop :=
  ∀ s₁ s₂ l₁ l₂ : U32, s₁.toNat < 2 ^ 12 → s₂.toNat < 2 ^ 12 →
    l₁.toNat < 2 ^ 20 → l₂.toNat < 2 ^ 20 →
    stageChainId s₁ l₁ = stageChainId s₂ l₂ → s₁ = s₂ ∧ l₁ = l₂

/-- Stage separation survives any `local_id`: distinct stages never share a `chain_id`. -/
def stage_separation : Prop :=
  ∀ s₁ s₂ l₁ l₂ : U32, s₁.toNat < 2 ^ 12 → s₂.toNat < 2 ^ 12 →
    stageChainId s₁ l₁ = stageChainId s₂ l₂ → s₁ = s₂

/-- Boundary behaviour: `local_id ≥ 2^20` silently wraps through the mask (aliasing
`local_id mod 2^20` in the same stage), and tags `≥ 2^12` lose their high bits. -/
def stage_chain_id_boundary : Prop :=
  (∀ s l : U32, stageChainId s l = stageChainId s (l &&& 0x000FFFFF)) ∧
  stageChainId STAGE_TIER0_PROD (2 ^ 20) = stageChainId STAGE_TIER0_PROD 0 ∧
  stageChainId 4096 0 = stageChainId 0 0

/-- Zero counter collisions: under one key, distinct in-range addresses
`(stage, local_id, step_idx, subdraw_lane)` give distinct Philox output blocks. -/
def counter_collision_free : Prop :=
  ∀ (key : Key2) (s₁ s₂ l₁ l₂ lane₁ lane₂ : U32) (step₁ step₂ : BitVec 64),
    s₁.toNat < 2 ^ 12 → s₂.toNat < 2 ^ 12 → l₁.toNat < 2 ^ 20 → l₂.toNat < 2 ^ 20 →
    block (ctrOf lane₁ step₁ (stageChainId s₁ l₁)) key =
      block (ctrOf lane₂ step₂ (stageChainId s₂ l₂)) key →
    s₁ = s₂ ∧ l₁ = l₂ ∧ step₁ = step₂ ∧ lane₁ = lane₂

/-- Bit-identical streams regardless of scheduling or batching: the `n`-th word of a fresh
substream depends only on `(key, chain_id, step_idx, n)`; it is word `n % 4` of the
Philox block at lane `n / 4`. This holds for `n < 2^34`; past that the 32-bit
lane wraps. -/
def substream_word_stream : Prop :=
  ∀ (key : Key2) (chainId : U32) (step : BitVec 64) (n : ℕ), n < 4 * 2 ^ 32 →
    (Substream.fromPhaseKey key chainId step).nthWord n =
      (block (ctrOf (BitVec.ofNat 32 (n / 4)) step chainId) key).get (n % 4)

/-- Boundary: the `subdraw_lane` counter wraps, so a substream has period `2^34` words. -/
def substream_period : Prop :=
  ∀ (key : Key2) (chainId : U32) (step : BitVec 64) (n : ℕ),
    (Substream.fromPhaseKey key chainId step).nthWord (n + 4 * 2 ^ 32) =
      (Substream.fromPhaseKey key chainId step).nthWord n

end Spec

end Cascade
