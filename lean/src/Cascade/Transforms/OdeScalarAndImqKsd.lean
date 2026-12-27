import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Win #29: Flat Scalar ODE RHS Equivalence, Row-Wise LogSumExp Shift Invariance,
# and BLAS-3 Gram Polarization for Weighted IMQ-KSD

Formalizes the three exact mathematical identities behind Win #29:

1. **Weighted IMQ-KSD Gram Polarization & Bilinear Identities (`apin/apin_eval/audit.py`)**:
   - Pairwise squared Euclidean distance polarization `‖z_i - z_j‖² = ‖z_i‖² + ‖z_j‖² - 2⟨z_i, z_j⟩`,
     nonnegativity `‖z_i - z_j‖² ≥ 0`, symmetry, and exact zero diagonal.
   - Score-difference bilinear expansion
     `⟨s_i - s_j, z_i - z_j⟩ = ⟨s_i, z_i⟩ + ⟨s_j, z_j⟩ - ⟨s_i, z_j⟩ - ⟨s_j, z_i⟩`.
   - Exact equality between the 3D broadcast IMQ-KSD kernel and the BLAS-3 Gram kernel,
     symmetry `u_q(z_i, z_j) = u_q(z_j, z_i)`, and quadratic-form identity
     `∑_{i,j} w_i w_j u_q(z_i, z_j) = wᵀ U w`.

2. **Row-Wise LogSumExp Shift Invariance (`numenomics-ir/src/array_map.rs`)**:
   - For every row `x : Fin c → ℝ` (`c > 0`) and shift `m`,
     `m + log(∑_j exp(x_j - m)) = log(∑_j exp(x_j))`.
   - At `m = max_j x_j`, every shifted exponential lies in `(0, 1]`.
   - Normalized softmax weights are shift-invariant and sum to `1`.

3. **Flat Scalar ODE Straight-Line Program Equivalence (`numenomics-ir/src/ode.rs`)**:
   - Under the `Program::lay_out` causal invariant (`src < out` for every operand of a batch),
     flattening a batched straight-line program into sequential scalar writes produces the
     exact same environment, state derivatives, and Jacobian sensitivities as simultaneous
     batched execution.
-/

noncomputable section

namespace Cascade.Transforms.OdeScalarAndImqKsd

open scoped BigOperators

/-! ## 1. IMQ-KSD Gram Polarization & Bilinear Identities -/

/-- Euclidean inner product on `ℝ^d`. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, x k * y k

/-- Squared Euclidean distance `‖x - y‖²` on `ℝ^d`. -/
def sqDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k - y k) ^ 2

/-- Inner product is symmetric. -/
theorem dot_comm {d : ℕ} (x y : Fin d → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Squared Euclidean distance is nonnegative. -/
theorem sqDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ sqDist x y := by
  unfold sqDist
  exact Finset.sum_nonneg fun k _ => sq_nonneg (x k - y k)

/-- Squared Euclidean distance vanishes on the diagonal. -/
theorem sqDist_self {d : ℕ} (x : Fin d → ℝ) : sqDist x x = 0 := by
  unfold sqDist
  simp

/-- Squared Euclidean distance is symmetric. -/
theorem sqDist_symm {d : ℕ} (x y : Fin d → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Gram polarization identity: `‖z_i - z_j‖² = ‖z_i‖² + ‖z_j‖² - 2 ⟨z_i, z_j⟩`. -/
theorem sqDist_eq_gram {d : ℕ} (x y : Fin d → ℝ) :
    sqDist x y = dot x x + dot y y - 2 * dot x y := by
  unfold sqDist dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Score-difference bilinear Gram identity:
`⟨s_i - s_j, z_i - z_j⟩ = ⟨s_i, z_i⟩ + ⟨s_j, z_j⟩ - ⟨s_i, z_j⟩ - ⟨s_j, z_i⟩`. -/
theorem scoreDiff_dot_stateDiff_eq_gram {d : ℕ} (si sj zi zj : Fin d → ℝ) :
    (∑ k : Fin d, (si k - sj k) * (zi k - zj k)) =
      dot si zi + dot sj zj - dot si zj - dot sj zi := by
  unfold dot
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Direct 3D-broadcast IMQ-KSD Stein kernel `u_q(z_i, z_j)` with `c = 1, β = -1/2`. -/
def imqKsdKernel {m d : ℕ} (z s : Fin m → Fin d → ℝ) (i j : Fin m) : ℝ :=
  let r2 := sqDist (z i) (z j)
  let b := 1 + r2
  let invHalf := b ^ (-(1 / 2 : ℝ))
  let inv3Half := invHalf / b
  let inv5Half := inv3Half / b
  let sDiffDot := ∑ k : Fin d, (s i k - s j k) * (z i k - z j k)
  invHalf * dot (s i) (s j) + inv3Half * sDiffDot + (d : ℝ) * inv3Half - 3 * r2 * inv5Half

/-- BLAS-3 Gram formulation of the IMQ-KSD Stein kernel (matching `_weighted_imq_ksd`). -/
def imqKsdKernelGram {m d : ℕ} (z s : Fin m → Fin d → ℝ) (i j : Fin m) : ℝ :=
  let r2 := max 0 (dot (z i) (z i) + dot (z j) (z j) - 2 * dot (z i) (z j))
  let b := 1 + r2
  let invHalf := b ^ (-(1 / 2 : ℝ))
  let inv3Half := invHalf / b
  let inv5Half := inv3Half / b
  let sDiffDot := dot (s i) (z i) + dot (s j) (z j) - dot (s i) (z j) - dot (s j) (z i)
  invHalf * dot (s i) (s j) + inv3Half * sDiffDot + (d : ℝ) * inv3Half - 3 * r2 * inv5Half

/-- The BLAS-3 Gram IMQ-KSD kernel equals the 3D-broadcast IMQ-KSD kernel entrywise. -/
theorem imqKsdKernelGram_eq_imqKsdKernel {m d : ℕ} (z s : Fin m → Fin d → ℝ) (i j : Fin m) :
    imqKsdKernelGram z s i j = imqKsdKernel z s i j := by
  unfold imqKsdKernelGram imqKsdKernel
  have hr2 : max 0 (dot (z i) (z i) + dot (z j) (z j) - 2 * dot (z i) (z j)) =
      sqDist (z i) (z j) := by
    rw [← sqDist_eq_gram (z i) (z j)]
    exact max_eq_right (sqDist_nonneg (z i) (z j))
  have hsd :
      dot (s i) (z i) + dot (s j) (z j) - dot (s i) (z j) - dot (s j) (z i) =
        ∑ k : Fin d, (s i k - s j k) * (z i k - z j k) :=
    (scoreDiff_dot_stateDiff_eq_gram (s i) (s j) (z i) (z j)).symm
  simp only [hr2, hsd]

/-- The IMQ-KSD Stein kernel is symmetric: `u_q(z_i, z_j) = u_q(z_j, z_i)`. -/
theorem imqKsdKernel_symm {m d : ℕ} (z s : Fin m → Fin d → ℝ) (i j : Fin m) :
    imqKsdKernel z s i j = imqKsdKernel z s j i := by
  unfold imqKsdKernel
  have hr2 : sqDist (z i) (z j) = sqDist (z j) (z i) := sqDist_symm (z i) (z j)
  have hss : dot (s i) (s j) = dot (s j) (s i) := dot_comm (s i) (s j)
  have hsd :
      (∑ k : Fin d, (s i k - s j k) * (z i k - z j k)) =
        ∑ k : Fin d, (s j k - s i k) * (z j k - z i k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [hr2, hss, hsd]

/-- Exact quadratic form equality: `∑_{i,j} w_i w_j u_q(z_i, z_j) = wᵀ U_gram w`. -/
theorem imqKsd_quadForm_eq {m d : ℕ} (z s : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, w i * w j * imqKsdKernel z s i j) =
      ∑ i : Fin m, w i * (∑ j : Fin m, imqKsdKernelGram z s i j * w j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [imqKsdKernelGram_eq_imqKsdKernel]
  ring

/-! ## 2. Row-Wise LogSumExp Shift Invariance -/

/-- Unshifted row log-sum-exp `log(∑_j exp(x_j))`. -/
def rowLse {c : ℕ} (x : Fin c → ℝ) : ℝ :=
  Real.log (∑ j : Fin c, Real.exp (x j))

/-- Shifted row log-sum-exp `m + log(∑_j exp(x_j - m))`. -/
def shiftedRowLse {c : ℕ} (m : ℝ) (x : Fin c → ℝ) : ℝ :=
  m + Real.log (∑ j : Fin c, Real.exp (x j - m))

/-- Shifted row softmax weights `exp(x_j - m) / ∑_k exp(x_k - m)`. -/
def rowSoftmax {c : ℕ} (m : ℝ) (x : Fin c → ℝ) (j : Fin c) : ℝ :=
  Real.exp (x j - m) / ∑ k : Fin c, Real.exp (x k - m)

/-- Maximum entry of a nonempty row `x : Fin c → ℝ`. -/
def rowMax {c : ℕ} (hc : 0 < c) (x : Fin c → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hc⟩, Finset.mem_univ _⟩ x

private lemma sum_exp_row_pos {c : ℕ} (hc : 0 < c) (x : Fin c → ℝ) :
    0 < ∑ j : Fin c, Real.exp (x j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hc⟩, Finset.mem_univ _⟩

/-- Every entry of a nonempty row is at most `rowMax hc x`. -/
theorem rowMax_ge {c : ℕ} (hc : 0 < c) (x : Fin c → ℝ) (j : Fin c) :
    x j ≤ rowMax hc x :=
  Finset.le_sup' x (Finset.mem_univ j)

/-- Exact shift invariance of row-wise LogSumExp for any shift `m : ℝ`. -/
theorem shiftedRowLse_eq_rowLse {c : ℕ} (hc : 0 < c) (m : ℝ) (x : Fin c → ℝ) :
    shiftedRowLse m x = rowLse x := by
  unfold shiftedRowLse rowLse
  have hsum :
      (∑ j : Fin c, Real.exp (x j)) =
        Real.exp m * ∑ j : Fin c, Real.exp (x j - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < ∑ j : Fin c, Real.exp (x j - m) :=
    sum_exp_row_pos hc (fun j => x j - m)
  rw [hsum, Real.log_mul (Real.exp_pos m).ne' hpos.ne', Real.log_exp]

/-- At `m = rowMax hc x`, `shiftedRowLse` equals `rowLse`. -/
theorem shiftedRowLse_rowMax_eq {c : ℕ} (hc : 0 < c) (x : Fin c → ℝ) :
    shiftedRowLse (rowMax hc x) x = rowLse x :=
  shiftedRowLse_eq_rowLse hc (rowMax hc x) x

/-- Every shifted exponential `exp(x_j - m_r)` lies in `(0, 1]` whenever `x_j ≤ m_r`. -/
theorem exp_shifted_mem_Ioc {c : ℕ} (m : ℝ) (x : Fin c → ℝ) (j : Fin c) (hm : x j ≤ m) :
    0 < Real.exp (x j - m) ∧ Real.exp (x j - m) ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (sub_nonpos.mpr hm)

/-- At `m = rowMax hc x`, every shifted exponential lies in `(0, 1]`. -/
theorem exp_sub_rowMax_mem_Ioc {c : ℕ} (hc : 0 < c) (x : Fin c → ℝ) (j : Fin c) :
    0 < Real.exp (x j - rowMax hc x) ∧ Real.exp (x j - rowMax hc x) ≤ 1 :=
  exp_shifted_mem_Ioc (rowMax hc x) x j (rowMax_ge hc x j)

/-- Row softmax weights are shift-invariant. -/
theorem rowSoftmax_shift_invariant {c : ℕ} (m : ℝ) (x : Fin c → ℝ) (j : Fin c) :
    rowSoftmax m x j = Real.exp (x j) / ∑ k : Fin c, Real.exp (x k) := by
  unfold rowSoftmax
  have hsum :
      (∑ k : Fin c, Real.exp (x k)) =
        Real.exp m * ∑ k : Fin c, Real.exp (x k - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : Real.exp (x j) = Real.exp m * Real.exp (x j - m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsum, hnum, mul_div_mul_left _ _ (Real.exp_pos m).ne']

/-- Row softmax weights sum to `1`. -/
theorem rowSoftmax_sum_one {c : ℕ} (hc : 0 < c) (m : ℝ) (x : Fin c → ℝ) :
    ∑ j : Fin c, rowSoftmax m x j = 1 := by
  unfold rowSoftmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (sum_exp_row_pos hc (fun k => x k - m)).ne'

/-! ## 3. Flat Scalar ODE Straight-Line Program Equivalence -/

/-- A single flat scalar instruction writing slot `dst` in the value environment. -/
inductive FlatInst where
  | un (dst src : ℕ) (f : ℝ → ℝ)
  | bin (dst a b : ℕ) (f : ℝ → ℝ → ℝ)

/-- Update one slot of an environment. -/
def envSet (env : ℕ → ℝ) (idx : ℕ) (v : ℝ) : ℕ → ℝ :=
  fun k => if k = idx then v else env k

/-- Execute one flat scalar instruction on an environment. -/
def execFlatInst (env : ℕ → ℝ) : FlatInst → (ℕ → ℝ)
  | .un dst src f => envSet env dst (f (env src))
  | .bin dst a b f => envSet env dst (f (env a) (env b))

/-- Execute a list of flat scalar instructions sequentially. -/
def execFlat (env : ℕ → ℝ) (prog : List FlatInst) : ℕ → ℝ :=
  prog.foldl execFlatInst env

/-- A batched straight-line IR operation matching `Program::Batch` (without `ArrayMap`). -/
inductive BatchOp where
  | unBatch (out : ℕ) (srcs : List ℕ) (f : ℝ → ℝ)
  | binBatch (out : ℕ) (pairs : List (ℕ × ℕ)) (f : ℝ → ℝ → ℝ)
  | steps (ops : List FlatInst)

/-- Simultaneous execution of a unary batch reading all sources from `env` before writing
`out, out + 1, ...` (matching `vals.split_at_mut(batch.out)` in `program.rs`). -/
def execUnBatchAux (orig : ℕ → ℝ) (cur : ℕ → ℝ) (out : ℕ) (f : ℝ → ℝ) :
    List ℕ → (ℕ → ℝ)
  | [] => cur
  | s :: ss => execUnBatchAux orig (envSet cur out (f (orig s))) (out + 1) f ss

/-- Simultaneous execution of a binary batch reading all operands from `env` before writing
`out, out + 1, ...`. -/
def execBinBatchAux (orig : ℕ → ℝ) (cur : ℕ → ℝ) (out : ℕ) (f : ℝ → ℝ → ℝ) :
    List (ℕ × ℕ) → (ℕ → ℝ)
  | [] => cur
  | (a, b) :: rest =>
      execBinBatchAux orig (envSet cur out (f (orig a) (orig b))) (out + 1) f rest

/-- Execute one batched IR op on `env`. -/
def execBatch (env : ℕ → ℝ) : BatchOp → (ℕ → ℝ)
  | .unBatch out srcs f => execUnBatchAux env env out f srcs
  | .binBatch out pairs f => execBinBatchAux env env out f pairs
  | .steps ops => execFlat env ops

/-- Flatten a unary batch into sequential `FlatInst.un` instructions. -/
def flattenUnBatch (out : ℕ) (f : ℝ → ℝ) : List ℕ → List FlatInst
  | [] => []
  | s :: ss => FlatInst.un out s f :: flattenUnBatch (out + 1) f ss

/-- Flatten a binary batch into sequential `FlatInst.bin` instructions. -/
def flattenBinBatch (out : ℕ) (f : ℝ → ℝ → ℝ) : List (ℕ × ℕ) → List FlatInst
  | [] => []
  | (a, b) :: rest => FlatInst.bin out a b f :: flattenBinBatch (out + 1) f rest

/-- Flatten one `BatchOp` into a list of flat scalar instructions. -/
def flattenBatch : BatchOp → List FlatInst
  | .unBatch out srcs f => flattenUnBatch out f srcs
  | .binBatch out pairs f => flattenBinBatch out f pairs
  | .steps ops => ops

/-- Causal well-formedness of a batch: every operand read by a simultaneous batch lies
strictly below its output base `out` (enforced by `Program::lay_out` and `split_at_mut`). -/
def BatchWellFormed : BatchOp → Prop
  | .unBatch out srcs _ => ∀ s ∈ srcs, s < out
  | .binBatch out pairs _ => ∀ p ∈ pairs, p.1 < out ∧ p.2 < out
  | .steps _ => True

private lemma envSet_of_lt (env : ℕ → ℝ) {k out : ℕ} (hk : k < out) (v : ℝ) :
    envSet env out v k = env k := by
  unfold envSet
  simp [Nat.ne_of_lt hk]

private lemma execFlat_unBatchAux_eq (orig cur : ℕ → ℝ) (base out : ℕ) (f : ℝ → ℝ) (srcs : List ℕ)
    (hle : base ≤ out)
    (hagree : ∀ k, k < base → cur k = orig k)
    (hbound : ∀ s ∈ srcs, s < base) :
    execFlat cur (flattenUnBatch out f srcs) = execUnBatchAux orig cur out f srcs := by
  induction srcs generalizing cur out with
  | nil =>
      rfl
  | cons s ss ih =>
      simp only [flattenUnBatch, execFlat, List.foldl_cons, execFlatInst, execUnBatchAux]
      have hs : s < base := hbound s List.mem_cons_self
      have hcur_s : cur s = orig s := hagree s hs
      rw [hcur_s]
      apply ih (envSet cur out (f (orig s))) (out + 1) (Nat.le_succ_of_le hle)
      · intro k hk
        rw [envSet_of_lt cur (Nat.lt_of_lt_of_le hk hle)]
        exact hagree k hk
      · intro s' hs'
        exact hbound s' (List.mem_cons_of_mem s hs')

private lemma execFlat_binBatchAux_eq (orig cur : ℕ → ℝ) (base out : ℕ) (f : ℝ → ℝ → ℝ)
    (pairs : List (ℕ × ℕ))
    (hle : base ≤ out)
    (hagree : ∀ k, k < base → cur k = orig k)
    (hbound : ∀ p ∈ pairs, p.1 < base ∧ p.2 < base) :
    execFlat cur (flattenBinBatch out f pairs) = execBinBatchAux orig cur out f pairs := by
  induction pairs generalizing cur out with
  | nil =>
      rfl
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      simp only [flattenBinBatch, execFlat, List.foldl_cons, execFlatInst, execBinBatchAux]
      have hab : a < base ∧ b < base := hbound (a, b) List.mem_cons_self
      rw [hagree a hab.1, hagree b hab.2]
      apply ih (envSet cur out (f (orig a) (orig b))) (out + 1) (Nat.le_succ_of_le hle)
      · intro k hk
        rw [envSet_of_lt cur (Nat.lt_of_lt_of_le hk hle)]
        exact hagree k hk
      · intro p' hp'
        exact hbound p' (List.mem_cons_of_mem (a, b) hp')

/-- Flattening a single well-formed batch preserves exact environment semantics. -/
theorem execFlat_flattenBatch_eq (env : ℕ → ℝ) (b : BatchOp) (hwf : BatchWellFormed b) :
    execFlat env (flattenBatch b) = execBatch env b := by
  cases b with
  | unBatch out srcs f =>
      exact execFlat_unBatchAux_eq env env out out f srcs (Nat.le_refl out) (fun _ _ => rfl) hwf
  | binBatch out pairs f =>
      exact execFlat_binBatchAux_eq env env out out f pairs (Nat.le_refl out) (fun _ _ => rfl) hwf
  | steps ops =>
      rfl

/-- Flattening an entire straight-line ODE RHS program produces the exact same value
environment as batched execution (`Program::run`). -/
theorem execFlat_program_eq (env : ℕ → ℝ) (batches : List BatchOp)
    (hwf : ∀ b ∈ batches, BatchWellFormed b) :
    execFlat env (batches.flatMap flattenBatch) = batches.foldl execBatch env := by
  induction batches generalizing env with
  | nil =>
      rfl
  | cons b bs ih =>
      simp only [List.flatMap_cons, execFlat, List.foldl_append, List.foldl_cons]
      have hb : BatchWellFormed b := hwf b List.mem_cons_self
      have hfirst : execFlat env (flattenBatch b) = execBatch env b :=
        execFlat_flattenBatch_eq env b hb
      change execFlat (execFlat env (flattenBatch b)) (bs.flatMap flattenBatch) =
        bs.foldl execBatch (execBatch env b)
      rw [hfirst]
      exact ih (execBatch env b) (fun b' hb' => hwf b' (List.mem_cons_of_mem b hb'))

/-- Corollary for `ode::Coupled::eval`: reading any state derivative slot or Jacobian
entry from the flattened scalar execution produces identical outputs to batched execution. -/
theorem ode_coupled_rhs_outputs_eq {n k : ℕ} (env : ℕ → ℝ) (batches : List BatchOp)
    (hwf : ∀ b ∈ batches, BatchWellFormed b)
    (derivIdx : Fin n → ℕ) (jacIdx : Fin k → ℕ) :
    (fun i => execFlat env (batches.flatMap flattenBatch) (derivIdx i)) =
        (fun i => batches.foldl execBatch env (derivIdx i)) ∧
      (fun j => execFlat env (batches.flatMap flattenBatch) (jacIdx j)) =
        (fun j => batches.foldl execBatch env (jacIdx j)) := by
  rw [execFlat_program_eq env batches hwf]
  exact ⟨rfl, rfl⟩

end Cascade.Transforms.OdeScalarAndImqKsd
