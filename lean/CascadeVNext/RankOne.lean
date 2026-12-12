import Std

/-!
Frozen rank-one conditional proposal. As in Refresh, all log terms are exact
rational inputs. We assume the change of variables and the triangular
diagonal factors, and prove their aggregation and the MH score algebra.
-/
namespace CascadeVNext.RankOne

/-- Entries of diag are log Lᵢᵢ. Each tail diagonal of the forward map
contributes log(exp(-βt/2) / Lᵢᵢ). -/
def logVolume (logScale : Rat) (diag : List Rat) (β t : Rat) : Rat :=
  logScale + (diag.map fun l => -(β * t / 2) - l).sum

theorem volume_eq (logScale : Rat) (diag : List Rat) (β t : Rat) :
    logVolume logScale diag β t =
      logScale - diag.sum - (diag.length : Rat) * (β * t / 2) := by
  unfold logVolume
  induction diag with
  | nil => simp; grind
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    grind

variable {X : Type}

/-- halfNorm x = ‖z(x)‖²/2 and t x = uᵀx. -/
def score (n : Nat) (β : Rat) (halfNorm t : X → Rat) (x : X) : Rat :=
  -halfNorm x + (n : Rat) * (β * t x / 2)

/-- The Gaussian log density minus forward log volume differs from the
score by a constant shared by the incumbent and the candidate. -/
theorem density_eq (normalizer logScale : Rat) (diag : List Rat) (β : Rat)
    (halfNorm t : X → Rat) (x : X) :
    normalizer - halfNorm x - logVolume logScale diag β (t x) =
      normalizer - logScale + diag.sum + score diag.length β halfNorm t x := by
  rw [volume_eq]
  unfold score
  grind

/-- Independent MH uses q(x)/q(y) for a move from x to y. -/
def logRatio (n : Nat) (β : Rat) (lp halfNorm t : X → Rat) (x y : X) : Rat :=
  lp y - lp x + (halfNorm y - halfNorm x) + (n : Rat) * (β * (t x - t y) / 2)

theorem ratio_eq (n : Nat) (β c : Rat) (lp halfNorm t logQ : X → Rat)
    (hq : ∀ x, logQ x = c + score n β halfNorm t x) (x y : X) :
    logRatio n β lp halfNorm t x y = lp y - lp x + (logQ x - logQ y) := by
  rw [hq x, hq y]
  unfold logRatio score
  grind

/-- Equality of the two log flows after clipping the log acceptance at zero. -/
theorem log_balance (n : Nat) (β c : Rat) (lp halfNorm t logQ : X → Rat)
    (hq : ∀ x, logQ x = c + score n β halfNorm t x) (x y : X) :
    lp x + logQ y + min 0 (logRatio n β lp halfNorm t x y) =
      lp y + logQ x + min 0 (logRatio n β lp halfNorm t y x) := by
  rw [ratio_eq n β c lp halfNorm t logQ hq, ratio_eq n β c lp halfNorm t logQ hq]
  simp only [Rat.min_def]
  grind

end CascadeVNext.RankOne
