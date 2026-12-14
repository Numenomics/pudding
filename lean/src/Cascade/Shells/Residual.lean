import Std

/-!
Scalar algebra for a frozen, Gaussian-reversible proposal. Apply independently
to each coordinate in a fixed orthogonal frame. All values here are rational.
Change of variables, Gaussian measure, convergence, fitting and rounding are
outside these identities.
-/
namespace CascadeVNext.Residual

def move (a b x u : Rat) := a*x + b*u
def reverseNoise (a b x u : Rat) := b*x - a*u

theorem involution (a b x u : Rat) (unit : a*a + b*b = 1) :
    move a b (move a b x u) (reverseNoise a b x u) = x ∧
    reverseNoise a b (move a b x u) (reverseNoise a b x u) = u := by
  unfold move reverseNoise
  grind

theorem square_sum (a b x u : Rat) (unit : a*a + b*b = 1) :
    move a b x u ^ 2 + reverseNoise a b x u ^ 2 = x^2 + u^2 := by
  unfold move reverseNoise
  grind

/-- The two log reference fluxes include the forward and reverse noise.
The residuals include the log volume of the frozen transport. -/
theorem log_balance (baseFrom baseTo rx ry : Rat) (h : baseFrom = baseTo) :
    baseFrom + rx + min 0 (ry - rx) = baseTo + ry + min 0 (rx - ry) := by
  simp only [Rat.min_def]
  grind

/-- Even a quadratic interaction changes the precision after eliminating v.
The Gaussian integral in v is an additional analytic step. -/
theorem interaction (u v ε : Rat) :
    u^2 + v^2 - 2*ε*u*v = (v - ε*u)^2 + (1 - ε^2)*u^2 := by
  grind

/-- Marginalization of k weakly coupled coordinates can have an order-one
effect. Each coordinate has a shift of u/100 in this example. -/
theorem many_weak_terms (u : Rat) :
    u^2 - 5000 * (u / 100)^2 = u^2 / 2 := by
  grind

/-- Equality of accepted fluxes including the Gaussian reference energy,
the transformed target log density and the auxiliary Gaussian noise. -/
theorem accepted_flux (a b x u lpX lpY : Rat) (unit : a*a + b*b = 1) :
    let y := move a b x u
    let v := reverseNoise a b x u
    let rx := lpX + x^2 / 2
    let ry := lpY + y^2 / 2
    lpX - u^2 / 2 + min 0 (ry - rx) = lpY - v^2 / 2 + min 0 (rx - ry) := by
  have h := square_sum a b x u unit
  dsimp only
  simp only [Rat.min_def]
  grind

/-- Linear expectation on a finite experiment. A and C can be whole-run
averages, with arbitrary within-run dependence. C is already centered. -/
structure Average (Ω : Type) where
  avg : (Ω → Rat) → Rat
  add : ∀ f g, avg (fun i => f i + g i) = avg f + avg g
  scale : ∀ (b : Rat) f, avg (fun i => b * f i) = b * avg f

variable {Ω : Type}

theorem unchanged_mean (E : Average Ω) (A C : Ω → Rat)
    (centered : E.avg C = 0) (b : Rat) :
    E.avg (fun i => A i + (-b) * C i) = E.avg A := by
  rw [E.add, E.scale, centered]
  grind

/-- Use A = raw estimate minus the desired truth. No stationarity required
for the mean-squared error difference. The coefficient is fixed. -/
theorem error_change (E : Average Ω) (A C : Ω → Rat) (b : Rat) :
    E.avg (fun i => (A i - b * C i)^2) - E.avg (fun i => (A i)^2) =
      b^2 * E.avg (fun i => (C i)^2) - 2*b * E.avg (fun i => A i * C i) := by
  have h : (fun i => (A i - b * C i)^2) =
      (fun i => (A i)^2 + (b^2 * (C i)^2 + (-2*b) * (A i * C i))) := by
    funext i
    grind
  rw [h, E.add, E.add, E.scale, E.scale]
  grind

/-- The gap to the optimal scalar coefficient is a square times the
control variance. The covariance is for paired whole-run averages. -/
theorem excess (b best variance cov : Rat) (normal : best * variance = cov) :
    (b^2 * variance - 2*b*cov) - (best^2 * variance - 2*best*cov) =
      (b - best)^2 * variance := by
  grind

end CascadeVNext.Residual
