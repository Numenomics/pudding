import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010MamsGuard

/-!
Statement-only comparator challenge for `NumenomicsPPL.V011ConformalMobius`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

def coordProj {d : ℕ} (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

/-! ## Part 1: Exact `O(D)` Cancellation-Free `Spin+(D, 1)` Conformal Möbius Bijection -/

def poincarePhi {D : ℕ} (u : Fin D → ℝ) : Fin D → ℝ :=
  fun i => u i / Real.sqrt (1 + vecNormSq u)

def poincarePhiInv {D : ℕ} (y : Fin D → ℝ) : Fin D → ℝ :=
  fun i => y i / Real.sqrt (1 - vecNormSq y)

def mobiusDenom {D : ℕ} (a x : Fin D → ℝ) : ℝ :=
  1 + 2 * vecDot a x + vecNormSq a * vecNormSq x

def mobiusAdd {D : ℕ} (a x : Fin D → ℝ) : Fin D → ℝ :=
  let Δ := mobiusDenom a x
  let ca := 1 + 2 * vecDot a x + vecNormSq x
  let cx := 1 - vecNormSq a
  fun i => (ca * a i + cx * x i) / Δ

def conformalMobius {D : ℕ} (a u : Fin D → ℝ) : Fin D → ℝ :=
  let x := poincarePhi u
  let scale := Real.sqrt (1 + vecNormSq u) / Real.sqrt ((1 - vecNormSq a) * mobiusDenom a x)
  let ca := 1 + 2 * vecDot a x + vecNormSq x
  let cx := 1 - vecNormSq a
  fun i => scale * (ca * a i + cx * x i)

def conformalMobiusBallVec {D : ℕ} (rMax : ℝ) (w : Fin D → ℝ) : Fin D → ℝ :=
  (rMax / Real.sqrt (1 + vecNormSq w)) • w

def poincarePhiJac {D : ℕ} (u : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let s := Real.sqrt (1 + vecNormSq u)
  s⁻¹ • ((1 : Matrix (Fin D) (Fin D) ℝ) + (-(1 + vecNormSq u)⁻¹) • Matrix.of fun i j => u i * u j)

def poincarePhiInvJac {D : ℕ} (y : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let t := Real.sqrt (1 - vecNormSq y)
  t⁻¹ • ((1 : Matrix (Fin D) (Fin D) ℝ) + (1 - vecNormSq y)⁻¹ • Matrix.of fun i j => y i * y j)

def mobiusAddOrthMat {D : ℕ} (a x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let Δ := mobiusDenom a x
  let α := vecNormSq a
  let ξ := vecNormSq x
  let γ := vecDot a x
  (1 : Matrix (Fin D) (Fin D) ℝ) +
    (2 / Δ) • Matrix.of fun i j =>
      ((1 + 2 * γ) * x j - ξ * a j) * a i - (a j + α * x j) * x i

def mobiusAddJac {D : ℕ} (a x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  ((1 - vecNormSq a) / mobiusDenom a x) • mobiusAddOrthMat a x

def conformalMobiusJac {D : ℕ} (a u : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  poincarePhiInvJac (mobiusAdd a (poincarePhi u)) *
    mobiusAddJac a (poincarePhi u) *
    poincarePhiJac u

def conformalMobiusLogAbsDet {D : ℕ} (a u : Fin D → ℝ) : ℝ :=
  (((D : ℝ) - 2) / 2) * (Real.log (1 - vecNormSq a) - Real.log (mobiusDenom a (poincarePhi u)))

theorem poincarePhi_normSq {D : ℕ} (u : Fin D → ℝ) :
    vecNormSq (poincarePhi u) = vecNormSq u / (1 + vecNormSq u) := by
  sorry

theorem poincarePhi_normSq_lt_one {D : ℕ} (u : Fin D → ℝ) :
    vecNormSq (poincarePhi u) < 1 := by
  sorry

theorem poincarePhi_one_sub_normSq {D : ℕ} (u : Fin D → ℝ) :
    1 - vecNormSq (poincarePhi u) = 1 / (1 + vecNormSq u) := by
  sorry

theorem poincarePhiInv_poincarePhi {D : ℕ} (u : Fin D → ℝ) :
    poincarePhiInv (poincarePhi u) = u := by
  sorry

theorem poincarePhi_poincarePhiInv {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    poincarePhi (poincarePhiInv y) = y := by
  sorry

theorem mobiusDenom_bounds {D : ℕ} (a x : Fin D → ℝ) :
    (1 - Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 ≤ mobiusDenom a x ∧
      mobiusDenom a x ≤ (1 + Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq x)) ^ 2 := by
  sorry

theorem mobiusDenom_pos {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    0 < mobiusDenom a x := by
  sorry

theorem mobiusAdd_one_sub_normSq {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    1 - vecNormSq (mobiusAdd a x) = (1 - vecNormSq a) * (1 - vecNormSq x) / mobiusDenom a x := by
  sorry

theorem mobiusAdd_normSq_lt_one {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x < 1) :
    vecNormSq (mobiusAdd a x) < 1 := by
  sorry

theorem mobiusAdd_zero_left {D : ℕ} (x : Fin D → ℝ) :
    mobiusAdd 0 x = x := by
  sorry

theorem mobiusDenom_neg_mobiusAdd_mul {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    mobiusDenom (-a) (mobiusAdd a x) * mobiusDenom a x = (1 - vecNormSq a) ^ 2 := by
  sorry

theorem mobiusAdd_neg_left_cancel {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    mobiusAdd (-a) (mobiusAdd a x) = x := by
  sorry

theorem mobiusAdd_neg_right_cancel {D : ℕ} {a y : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hy : vecNormSq y ≤ 1) :
    mobiusAdd a (mobiusAdd (-a) y) = y := by
  sorry

theorem conformalMobius_eq_conj {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobius a u = poincarePhiInv (mobiusAdd a (poincarePhi u)) := by
  sorry

theorem conformalMobius_zero {D : ℕ} (u : Fin D → ℝ) :
    conformalMobius 0 u = u := by
  sorry

theorem conformalMobius_left_inv {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobius (-a) (conformalMobius a u) = u := by
  sorry

theorem conformalMobius_right_inv {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (v : Fin D → ℝ) :
    conformalMobius a (conformalMobius (-a) v) = v := by
  sorry

theorem det_one_add_smul_outer {D : ℕ} (c : ℝ) (u : Fin D → ℝ) :
    ((1 : Matrix (Fin D) (Fin D) ℝ) + c • Matrix.of fun i j => u i * u j).det =
      1 + c * vecNormSq u := by
  sorry

theorem poincarePhi_hasFDerivAt {D : ℕ} (u : Fin D → ℝ) :
    HasFDerivAt (poincarePhi (D := D)) (Matrix.toLin' (poincarePhiJac u)).toContinuousLinearMap u := by
  sorry

theorem poincarePhiJac_det {D : ℕ} (u : Fin D → ℝ) :
    (poincarePhiJac u).det = (1 + vecNormSq u) ^ (-((D : ℝ) + 2) / 2) := by
  sorry

theorem poincarePhiInv_hasFDerivAt {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    HasFDerivAt (poincarePhiInv (D := D))
      (Matrix.toLin' (poincarePhiInvJac y)).toContinuousLinearMap y := by
  sorry

theorem poincarePhiInvJac_det {D : ℕ} {y : Fin D → ℝ} (hy : vecNormSq y < 1) :
    (poincarePhiInvJac y).det = (1 - vecNormSq y) ^ (-((D : ℝ) + 2) / 2) := by
  sorry

theorem mobiusAddOrthMat_orthogonal {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    (mobiusAddOrthMat a x)ᵀ * mobiusAddOrthMat a x = 1 := by
  sorry

theorem mobiusAdd_hasFDerivAt {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x < 1) :
    HasFDerivAt (mobiusAdd a) (Matrix.toLin' (mobiusAddJac a x)).toContinuousLinearMap x := by
  sorry

theorem mobiusAddJac_abs_det {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    |(mobiusAddJac a x).det| = ((1 - vecNormSq a) / mobiusDenom a x) ^ D := by
  sorry

theorem mobiusAddJac_det_pos {D : ℕ} {a x : Fin D → ℝ}
    (ha : vecNormSq a < 1) (hx : vecNormSq x ≤ 1) :
    (mobiusAddJac a x).det = ((1 - vecNormSq a) / mobiusDenom a x) ^ D := by
  sorry

theorem conformalMobius_hasFDerivAt {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    HasFDerivAt (conformalMobius a)
      (Matrix.toLin' (conformalMobiusJac a u)).toContinuousLinearMap u := by
  sorry

theorem conformalMobiusJac_det {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    (conformalMobiusJac a u).det =
      ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) ^ (((D : ℝ) - 2) / 2) := by
  sorry

theorem conformalMobiusJac_abs_det {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    |(conformalMobiusJac a u).det| =
      ((1 - vecNormSq a) / mobiusDenom a (poincarePhi u)) ^ (((D : ℝ) - 2) / 2) := by
  sorry

theorem conformalMobiusJac_log_abs_det {D : ℕ} {a : Fin D → ℝ}
    (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    Real.log |(conformalMobiusJac a u).det| = conformalMobiusLogAbsDet a u := by
  sorry

theorem conformalMobius_dim2_volume_preserving {a : Fin 2 → ℝ}
    (ha : vecNormSq a < 1) (u : Fin 2 → ℝ) :
    conformalMobiusLogAbsDet a u = 0 ∧ |(conformalMobiusJac a u).det| = 1 := by
  sorry

theorem conformalMobius_logAbsDet_inv_cancel {D : ℕ} {a : Fin D → ℝ}
    (ha : vecNormSq a < 1) (u : Fin D → ℝ) :
    conformalMobiusLogAbsDet (-a) (conformalMobius a u) + conformalMobiusLogAbsDet a u = 0 := by
  sorry

theorem conformalMobius_logAbsDet_uniform_bound {D : ℕ} {a : Fin D → ℝ} {rMax : ℝ}
    (hr0 : 0 ≤ rMax) (hr1 : rMax < 1) (ha : vecNormSq a ≤ rMax ^ 2) (u : Fin D → ℝ) :
    |conformalMobiusLogAbsDet a u| ≤
      (|(D : ℝ) - 2| / 2) * Real.log ((1 + rMax) / (1 - rMax)) := by
  sorry

theorem conformalMobiusBallVec_normSq_lt {D : ℕ} {rMax : ℝ}
    (hr0 : 0 < rMax) (hr1 : rMax < 1) (w : Fin D → ℝ) :
    vecNormSq (conformalMobiusBallVec rMax w) < rMax ^ 2 ∧
      vecNormSq (conformalMobiusBallVec rMax w) < 1 := by
  sorry

theorem conformalMobius_change_of_variables {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (g : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin D → ℝ, g v ∂volume =
      ∫⁻ u : Fin D → ℝ, ENNReal.ofReal |(conformalMobiusJac a u).det| *
        g (conformalMobius a u) ∂volume := by
  sorry

theorem conformalMobius_pushforward_density_norm {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (p : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin D → ℝ,
        p (conformalMobius (-a) v) * ENNReal.ofReal |(conformalMobiusJac (-a) v).det| ∂volume =
      ∫⁻ u : Fin D → ℝ, p u ∂volume := by
  sorry

theorem conformalMobius_soundRewrite {D : ℕ} {a : Fin D → ℝ} (ha : vecNormSq a < 1)
    (target : (Fin D → ℝ) → ℝ≥0∞) (_htarget : Measurable target) :
    SoundRewrite
      ((volume : Measure (Fin D → ℝ)).withDensity target)
      ((volume : Measure (Fin D → ℝ)).withDensity
        (fun u => target (conformalMobius a u) *
          ENNReal.ofReal |(conformalMobiusJac a u).det|))
      (ProbabilityTheory.Kernel.deterministic (conformalMobius a)
        (continuous_iff_continuousAt.mpr fun u =>
          (conformalMobius_hasFDerivAt ha u).continuousAt).measurable) := by
  sorry

/-! ## Part 2: Stereographic `Spin+(D, 1)` Conformal MAMS (`H2b`, Yang et al.) -/

def stereoInv {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (x : Fin D → ℝ) : (Fin D → ℝ) × ℝ :=
  let z : Fin D → ℝ := fun i => (x i - mu i) / R
  let d := 1 + vecNormSq z
  (fun i => 2 * z i / d, (vecNormSq z - 1) / d)

def stereoFwd {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (s : (Fin D → ℝ) × ℝ) : Fin D → ℝ :=
  fun i => mu i + R * (s.1 i / (1 - s.2))

def stereoInvFDeriv {D : ℕ} (mu : Fin D → ℝ) (R : ℝ) (x : Fin D → ℝ) :
    (Fin D → ℝ) →L[ℝ] ((Fin D → ℝ) × ℝ) :=
  let z : Fin D → ℝ := fun i => (x i - mu i) / R
  let d := 1 + vecNormSq z
  let headCLM : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (2 / (R * d)) • coordProj i -
        (4 * z i / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)
  let lastCLM : (Fin D → ℝ) →L[ℝ] ℝ :=
    (4 / (R * d ^ 2)) • (∑ j : Fin D, z j • coordProj j)
  headCLM.prod lastCLM

def stereoPushforwardLogDensity {D : ℕ} (logPi : (Fin D → ℝ) → ℝ)
    (mu : Fin D → ℝ) (R : ℝ) (s : (Fin D → ℝ) × ℝ) : ℝ :=
  logPi (stereoFwd mu R s) + (D : ℝ) * Real.log R - (D : ℝ) * Real.log (1 - s.2)

theorem stereoInv_unit_sphere {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (_hR : R ≠ 0) (x : Fin D → ℝ) :
    vecNormSq (stereoInv mu R x).1 + (stereoInv mu R x).2 ^ 2 = 1 := by
  sorry

theorem stereoInv_one_sub_last {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (_hR : R ≠ 0) (x : Fin D → ℝ) :
    1 - (stereoInv mu R x).2 = 2 / (1 + vecNormSq (fun i => (x i - mu i) / R)) := by
  sorry

theorem stereoInv_last_lt_one {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    (stereoInv mu R x).2 < 1 := by
  sorry

theorem stereoFwd_stereoInv {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    stereoFwd mu R (stereoInv mu R x) = x := by
  sorry

theorem stereoInv_stereoFwd {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0)
    {s : (Fin D → ℝ) × ℝ} (hs_norm : vecNormSq s.1 + s.2 ^ 2 = 1) (hs_lt : s.2 < 1) :
    stereoInv mu R (stereoFwd mu R s) = s := by
  sorry

theorem stereoInv_hasFDerivAt {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0) (x : Fin D → ℝ) :
    HasFDerivAt (stereoInv mu R) (stereoInvFDeriv mu R x) x := by
  sorry

theorem stereoInv_conformal_metric {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : R ≠ 0)
    (x v w : Fin D → ℝ) :
    vecDot (stereoInvFDeriv mu R x v).1 (stereoInvFDeriv mu R x w).1 +
        (stereoInvFDeriv mu R x v).2 * (stereoInvFDeriv mu R x w).2 =
      ((1 - (stereoInv mu R x).2) / R) ^ 2 * vecDot v w := by
  sorry

theorem stereoInv_jacobian_factor_eq {D : ℕ} (mu : Fin D → ℝ) {R : ℝ} (hR : 0 < R) (x : Fin D → ℝ) :
    (2 / (1 + vecNormSq (fun i => (x i - mu i) / R))) ^ D = (1 - (stereoInv mu R x).2) ^ D := by
  sorry

theorem stereoPushforwardLogDensity_eq {D : ℕ} (logPi : (Fin D → ℝ) → ℝ)
    (mu : Fin D → ℝ) {R : ℝ} (hR : 0 < R) (x : Fin D → ℝ) :
    stereoPushforwardLogDensity logPi mu R (stereoInv mu R x) =
      logPi x + (D : ℝ) * Real.log R +
        (D : ℝ) * Real.log (1 + vecNormSq (fun i => (x i - mu i) / R)) -
        (D : ℝ) * Real.log 2 := by
  sorry

def studentTRadial {D : ℕ} (nu : ℝ) (z : Fin D → ℝ) : ℝ :=
  (1 + vecNormSq z / nu) ^ (-(nu + (D : ℝ)) / 2)

def stereoStudentTProfile (D : ℕ) (nu t : ℝ) : ℝ :=
  (2 : ℝ) ^ D * nu ^ ((nu + (D : ℝ)) / 2) *
    (t ^ ((nu - (D : ℝ)) / 2) / (nu * t + 2 - t) ^ ((nu + (D : ℝ)) / 2))

theorem stereo_studentT_pushforward_eq {D : ℕ} (mu : Fin D → ℝ) {R nu : ℝ}
    (hnu : 0 < nu) (hR : 0 < R) (x : Fin D → ℝ) :
    let z : Fin D → ℝ := fun i => (x i - mu i) / R
    let t := 1 - (stereoInv mu R x).2
    studentTRadial nu z * (2 / t) ^ D = stereoStudentTProfile D nu t := by
  sorry

theorem stereoStudentTProfile_uniform_bound (D : ℕ) {nu t : ℝ}
    (hnu : 0 < nu) (hge : (D : ℝ) ≤ nu) (ht0 : 0 < t) (ht2 : t ≤ 2) :
    0 < stereoStudentTProfile D nu t ∧
      stereoStudentTProfile D nu t ≤ (max 1 nu) ^ ((nu + (D : ℝ)) / 2) := by
  sorry

theorem stereoStudentTProfile_tendsto_zero_of_gt (D : ℕ) {nu : ℝ} (hgt : (D : ℝ) < nu) :
    Tendsto (stereoStudentTProfile D nu) (𝓝[>] 0) (𝓝 0) := by
  sorry

theorem stereoStudentTProfile_tendsto_const_of_eq {D : ℕ} (hD : 0 < D) :
    Tendsto (stereoStudentTProfile D (D : ℝ)) (𝓝[>] 0) (𝓝 ((D : ℝ) ^ D)) := by
  sorry

theorem stereoStudentTProfile_tendsto_atTop_of_lt (D : ℕ) {nu : ℝ}
    (hnu : 0 < nu) (hlt : nu < (D : ℝ)) :
    Tendsto (stereoStudentTProfile D nu) (𝓝[>] 0) atTop := by
  sorry

def OnUnitTangentSphere {n : ℕ} (sv : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  vecNormSq sv.1 = 1 ∧ vecNormSq sv.2 = 1 ∧ vecDot sv.1 sv.2 = 0

def geodesicDrift {n : ℕ} (h : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => Real.cos h * sv.1 i + Real.sin h * sv.2 i,
   fun i => -Real.sin h * sv.1 i + Real.cos h * sv.2 i)

def sphereMobiusDenom {n : ℕ} (p u : Fin n → ℝ) : ℝ :=
  1 + 2 * vecDot p u + vecNormSq p

def sphereMobiusKick {n : ℕ} (p u : Fin n → ℝ) : Fin n → ℝ :=
  let Δ := sphereMobiusDenom p u
  fun i => ((1 - vecNormSq p) * u i + 2 * (1 + vecDot p u) * p i) / Δ

def rapidityBallParam {n : ℕ} (f : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  (Real.tanh (min (Real.sqrt (vecNormSq f)) c / 2) / Real.sqrt (vecNormSq f)) • f

def sphereMobiusLogJac (D : ℕ) (u p : Fin (D + 1) → ℝ) : ℝ :=
  ((D : ℝ) - 1) * Real.log ((1 - vecNormSq p) / sphereMobiusDenom p u)

def sphereKickParam {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (s : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  rapidityBallParam (δ • tangentialProj s (F s)) c

def sphereKick {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) :
    (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) :=
  (sv.1, sphereMobiusKick (sphereKickParam F c δ sv.1) sv.2)

def sphereKickLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c δ : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  sphereMobiusLogJac D sv.2 (sphereKickParam F c δ sv.1)

def sphereMn2Step {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) :
    (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) :=
  sphereKick F c (lam * h)
    (geodesicDrift (h / 2)
      (sphereKick F c ((1 - 2 * lam) * h)
        (geodesicDrift (h / 2)
          (sphereKick F c (lam * h) sv))))

def sphereMn2StepLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  let s1 := sphereKick F c (lam * h) sv
  let s2 := geodesicDrift (h / 2) s1
  let s3 := sphereKick F c ((1 - 2 * lam) * h) s2
  let s4 := geodesicDrift (h / 2) s3
  sphereKickLogJac D F c (lam * h) sv +
    sphereKickLogJac D F c ((1 - 2 * lam) * h) s2 +
    sphereKickLogJac D F c (lam * h) s4

def sphereMn2Rollout {D : ℕ} (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) :
    ℕ → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)
  | 0, sv => sv
  | L + 1, sv => sphereMn2Step F c h lam (sphereMn2Rollout F c h lam L sv)

def sphereMn2RolloutLogJac (D : ℕ) (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ))
    (c h lam : ℝ) :
    ℕ → (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, sv =>
      sphereMn2RolloutLogJac D F c h lam L sv +
        sphereMn2StepLogJac D F c h lam (sphereMn2Rollout F c h lam L sv)

def sphereMn2RolloutDeltaH (D : ℕ) (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)) : ℝ :=
  (U (sphereMn2Rollout F c h lam L sv).1 - U sv.1) - sphereMn2RolloutLogJac D F c h lam L sv

theorem geodesicDrift_onUnitTangentSphere {n : ℕ} (h : ℝ)
    {sv : (Fin n → ℝ) × (Fin n → ℝ)} (hsv : OnUnitTangentSphere sv) :
    OnUnitTangentSphere (geodesicDrift h sv) := by
  sorry

theorem geodesicDrift_zero {n : ℕ} (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    geodesicDrift 0 sv = sv := by
  sorry

theorem geodesicDrift_add {n : ℕ} (h₁ h₂ : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    geodesicDrift h₁ (geodesicDrift h₂ sv) = geodesicDrift (h₁ + h₂) sv := by
  sorry

theorem geodesicDrift_reversible {n : ℕ} (h : ℝ) (sv : (Fin n → ℝ) × (Fin n → ℝ)) :
    mamsFlip (geodesicDrift h (mamsFlip sv)) = geodesicDrift (-h) sv ∧
      mamsFlip (geodesicDrift h (mamsFlip (geodesicDrift h sv))) = sv := by
  sorry

theorem sphereMobiusDenom_pos {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    0 < sphereMobiusDenom p u := by
  sorry

theorem sphereMobiusKick_unit_norm {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    vecNormSq (sphereMobiusKick p u) = 1 := by
  sorry

theorem sphereMobiusKick_orthogonal {n : ℕ} {p u s : Fin n → ℝ}
    (_hp : vecNormSq p < 1) (_hu : vecNormSq u = 1)
    (hus : vecDot u s = 0) (hps : vecDot p s = 0) :
    vecDot (sphereMobiusKick p u) s = 0 := by
  sorry

theorem rapidityBallParam_normSq_lt_one {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    vecNormSq (rapidityBallParam f c) < 1 := by
  sorry

theorem rapidityBallParam_neg {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    rapidityBallParam (-f) c = -rapidityBallParam f c := by
  sorry

theorem sphereMobiusDenom_neg_mul {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusDenom (-p) (sphereMobiusKick p u) * sphereMobiusDenom p u =
      (1 - vecNormSq p) ^ 2 := by
  sorry

theorem sphereMobiusKick_inv {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusKick (-p) (sphereMobiusKick p u) = u := by
  sorry

theorem sphereMobiusKick_flip_conj {n : ℕ} (p u : Fin n → ℝ) :
    -sphereMobiusKick p (-u) = sphereMobiusKick (-p) u := by
  sorry

theorem sphereMobiusKick_reversible {n : ℕ} {p u : Fin n → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusKick p (-sphereMobiusKick p u) = -u := by
  sorry

theorem sphereMobiusLogJac_rev_neg_param {D : ℕ} {p u : Fin (D + 1) → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusLogJac D (sphereMobiusKick p u) (-p) = -sphereMobiusLogJac D u p := by
  sorry

theorem sphereMobiusLogJac_rev_flip {D : ℕ} {p u : Fin (D + 1) → ℝ}
    (hp : vecNormSq p < 1) (hu : vecNormSq u = 1) :
    sphereMobiusLogJac D (-sphereMobiusKick p u) p = -sphereMobiusLogJac D u p := by
  sorry

theorem sphereMn2Step_onUnitTangentSphere {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    OnUnitTangentSphere (sphereMn2Step F c h lam sv) := by
  sorry

theorem sphereMn2Rollout_onUnitTangentSphere {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv → OnUnitTangentSphere (sphereMn2Rollout F c h lam L sv) := by
  sorry

theorem sphereMn2Step_reversible {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    mamsFlip (sphereMn2Step F c h lam (mamsFlip (sphereMn2Step F c h lam sv))) = sv := by
  sorry

theorem sphereMn2StepLogJac_rev {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    sphereMn2StepLogJac D F c h lam (mamsFlip (sphereMn2Step F c h lam sv)) =
      -sphereMn2StepLogJac D F c h lam sv := by
  sorry

theorem sphereMn2Rollout_reversible {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv →
      mamsFlip (sphereMn2Rollout F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv))) = sv := by
  sorry

theorem sphereMn2RolloutLogJac_rev {D : ℕ}
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) :
    ∀ (L : ℕ) (sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)),
      OnUnitTangentSphere sv →
      sphereMn2RolloutLogJac D F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv)) =
        -sphereMn2RolloutLogJac D F c h lam L sv := by
  sorry

theorem sphereMn2RolloutDeltaH_rev {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip (sphereMn2Rollout F c h lam L sv)) =
      -sphereMn2RolloutDeltaH D U F c h lam L sv := by
  sorry

theorem sphereMn2Rollout_mh_detailed_balance {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    let sv' := sphereMn2Rollout F c h lam L sv
    let dH := sphereMn2RolloutDeltaH D U F c h lam L sv
    let dHrev := sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip sv')
    let logJ := sphereMn2RolloutLogJac D F c h lam L sv
    Real.exp (-U sv.1) * min 1 (Real.exp (-dH)) =
      Real.exp (-U sv'.1) * Real.exp logJ * min 1 (Real.exp (-dHrev)) := by
  sorry

theorem sphereMn2Rollout_symGuard_detailed_balance {D : ℕ} (U : (Fin (D + 1) → ℝ) → ℝ)
    (F : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ)) (c h lam B : ℝ) (L : ℕ)
    {sv : (Fin (D + 1) → ℝ) × (Fin (D + 1) → ℝ)} (hsv : OnUnitTangentSphere sv) :
    let sv' := sphereMn2Rollout F c h lam L sv
    let dH := sphereMn2RolloutDeltaH D U F c h lam L sv
    let dHrev := sphereMn2RolloutDeltaH D U F c h lam L (mamsFlip sv')
    let logJ := sphereMn2RolloutLogJac D F c h lam L sv
    Real.exp (-U sv.1) * symGuardAccept B dH =
      Real.exp (-U sv'.1) * Real.exp logJ * symGuardAccept B dHrev := by
  sorry

/-! ## Concrete Non-Vacuity Witnesses -/

theorem witness_conformalMobius_D2_volume_preserving :
    let a : Fin 2 → ℝ := ![1 / 2, 0]
    let u : Fin 2 → ℝ := ![1, 2]
    vecNormSq a < 1 ∧
      conformalMobiusLogAbsDet a u = 0 ∧
      |(conformalMobiusJac a u).det| = 1 ∧
      conformalMobius (-a) (conformalMobius a u) = u := by
  sorry

theorem witness_conformalMobius_D3_roundtrip :
    let a : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let u : Fin 3 → ℝ := ![0, 0, 0]
    vecNormSq a < 1 ∧
      conformalMobius (-a) (conformalMobius a u) = u ∧
      conformalMobiusLogAbsDet a u = (1 / 2 : ℝ) * Real.log (3 / 4) ∧
      conformalMobiusLogAbsDet a u ≠ 0 := by
  sorry

theorem witness_stereographic_studentT_threshold :
    Tendsto (stereoStudentTProfile 2 2) (𝓝[>] 0) (𝓝 (4 : ℝ)) ∧
      Tendsto (stereoStudentTProfile 2 1) (𝓝[>] 0) atTop := by
  sorry

end NumenomicsPPL
