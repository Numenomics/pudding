import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cascade vNext Phase 3 — Pseudo-Marginal ASIS (Frozen Spec)

Five frozen `Prop` targets formalizing the mathematical invariants of the
exact pseudo-marginal ASIS kernel in `numenomics-vnext`
(`ilt_csir.rs` `pseudo_marginal_mh_step` / `pm_asis_sweep`, `laws.rs`
`pseudo_marginal_log_z_var_cap`):

1. `pm_extended_detailed_balance`: Andrieu–Roberts (2009) extended-space
   detailed balance for pseudo-marginal MH on `(phi, u)`, where `u` is the
   auxiliary randomness of a nonnegative unbiased estimator `Z_hat(phi, u)`
   with `E[Z_hat | phi] = Z(phi)`, the extended target is
   `E(phi, u) = pi(phi) * Z_hat(phi, u) / Z(phi) * psi(u | phi)`, the proposal
   is `P((phi,u) -> (phi',u')) = q(phi,phi') * psi(u' | phi')`, and the
   acceptance is the MH ratio for `E` under `P` (under which the `psi`
   factors cancel against the proposal, leaving the usual estimator ratio).
2. `pm_extended_kernel_invariance`: that kernel leaves `E` invariant
   (row sums are 1 by construction of the rejection part).
3. `pm_marginal_pi_invariance`: the `phi`-marginal of `E` is exactly `pi`
   for *any* nonnegative unbiased estimator (unbiasedness
   `sum_u psi(phi,u) * Z_hat(phi,u) = Z(phi)`), and the marginal law after
   one PM step from stationarity is still `pi`.
4. `asis_composition_invariance`: finite composition `K_cond ∘ K_marg` of
   two `pi`-invariant kernels (Yu–Meng 2011 ASIS interweaving of the
   conditional `phi | eps` kernel with the marginal PM kernel) is
   `pi`-invariant.
5. `pm_log_z_var_cap_pos_and_mono`: the Pitt–dos Santos–Giordani variance
   cap `2 * ln (1 + eps)` is positive for `eps > 0` and strictly increasing.
-/

noncomputable section

open Real MeasureTheory
open scoped BigOperators

namespace CascadeVNext.Phase3PseudoMarginalAsisSpec

/-- 1. Extended-space detailed balance of pseudo-marginal MH. -/
def pm_extended_detailed_balance : Prop :=
  ∀ {Φ U : Type*} [Fintype Φ] [Fintype U] [DecidableEq Φ] [DecidableEq U]
    (piMarg Z : Φ → ℝ) (Zhat : Φ → U → ℝ) (psi : Φ → U → ℝ) (q : Φ → Φ → ℝ),
    (∀ φ, 0 < piMarg φ) →
    (∀ φ, 0 < Z φ) →
    (∀ φ u, 0 ≤ Zhat φ u) →
    (∀ φ u, 0 < psi φ u) →
    (∀ φ φ', 0 < q φ φ') →
    (∀ φ, ∑ u : U, psi φ u * Zhat φ u = Z φ) →
    ∀ s s' : Φ × U,
      let E : Φ × U → ℝ := fun s => piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2
      let P : Φ × U → Φ × U → ℝ := fun s t => q s.1 t.1 * psi t.1 t.2
      let α : Φ × U → Φ × U → ℝ := fun s t => min 1 ((E t * P t s) / (E s * P s t))
      E s * (P s s' * α s s') = E s' * (P s' s * α s' s)

/-- 2. The pseudo-marginal MH kernel on the extended space leaves `E`
invariant: `sum_s E s * K(s, s') = E s'`, where `K` is the accept/reject
kernel built from the proposal `P` and acceptance `α` above. -/
def pm_extended_kernel_invariance : Prop :=
  ∀ {Φ U : Type*} [Fintype Φ] [Fintype U] [DecidableEq Φ] [DecidableEq U]
    (piMarg Z : Φ → ℝ) (Zhat : Φ → U → ℝ) (psi : Φ → U → ℝ) (q : Φ → Φ → ℝ),
    (∀ φ, 0 < piMarg φ) →
    (∀ φ, 0 < Z φ) →
    (∀ φ u, 0 ≤ Zhat φ u) →
    (∀ φ u, 0 < psi φ u) →
    (∀ φ φ', 0 < q φ φ') →
    (∀ φ, ∑ u : U, psi φ u * Zhat φ u = Z φ) →
    (∀ φ, ∑ φ' : Φ, q φ φ' = 1) →
    (∀ φ, ∑ u : U, psi φ u = 1) →
    ∀ s' : Φ × U,
      let E : Φ × U → ℝ := fun s => piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2
      let P : Φ × U → Φ × U → ℝ := fun s t => q s.1 t.1 * psi t.1 t.2
      let α : Φ × U → Φ × U → ℝ := fun s t => min 1 ((E t * P t s) / (E s * P s t))
      let K : Φ × U → Φ × U → ℝ := fun s t =>
        if t = s then P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w)
        else P s t * α s t
      (∑ s : Φ × U, E s * K s s') = E s'

/-- 3. Marginal `pi`-invariance for any nonnegative unbiased estimator:
the phi-marginal of the extended target is `pi`, and one PM step from a
stationary extended state still has phi-marginal `pi`. -/
def pm_marginal_pi_invariance : Prop :=
  ∀ {Φ U : Type*} [Fintype Φ] [Fintype U] [DecidableEq Φ] [DecidableEq U]
    (piMarg Z : Φ → ℝ) (Zhat : Φ → U → ℝ) (psi : Φ → U → ℝ) (q : Φ → Φ → ℝ),
    (∀ φ, 0 < piMarg φ) →
    (∀ φ, 0 < Z φ) →
    (∀ φ u, 0 ≤ Zhat φ u) →
    (∀ φ u, 0 < psi φ u) →
    (∀ φ φ', 0 < q φ φ') →
    (∀ φ, ∑ u : U, psi φ u * Zhat φ u = Z φ) →
    (∀ φ, ∑ φ' : Φ, q φ φ' = 1) →
    (∀ φ, ∑ u : U, psi φ u = 1) →
    (∀ φ, ∑ u : U, piMarg φ * (Zhat φ u / Z φ) * psi φ u = piMarg φ) ∧
    ∀ φ' : Φ,
      let E : Φ × U → ℝ := fun s => piMarg s.1 * (Zhat s.1 s.2 / Z s.1) * psi s.1 s.2
      let P : Φ × U → Φ × U → ℝ := fun s t => q s.1 t.1 * psi t.1 t.2
      let α : Φ × U → Φ × U → ℝ := fun s t => min 1 ((E t * P t s) / (E s * P s t))
      let K : Φ × U → Φ × U → ℝ := fun s t =>
        if t = s then P s s * α s s + (1 - ∑ w : Φ × U, P s w * α s w)
        else P s t * α s t
      (∑ s : Φ × U, ∑ u' : U, E s * K s (φ', u')) = piMarg φ'

/-- 4. ASIS composition: composing two `pi`-invariant finite kernels
(the conditional kernel and the marginal PM kernel, in either order)
gives a `pi`-invariant kernel. -/
def asis_composition_invariance : Prop :=
  ∀ {S : Type*} [Fintype S]
    (pi_dens : S → ℝ) (Kcond Kmarg : S → S → ℝ),
    (∀ s', ∑ s : S, pi_dens s * Kcond s s' = pi_dens s') →
    (∀ s', ∑ s : S, pi_dens s * Kmarg s s' = pi_dens s') →
    ∀ s', ∑ s : S, pi_dens s * (∑ t : S, Kmarg s t * Kcond t s') = pi_dens s'

/-- 5. Pitt–dos Santos–Giordani cap `2 ln (1 + eps)`: positive for
`eps > 0` and strictly monotone increasing in `eps`. -/
def pm_log_z_var_cap_pos_and_mono : Prop :=
  (∀ eps : ℝ, 0 < eps → 0 < 2 * Real.log (1 + eps)) ∧
  (∀ eps₁ eps₂ : ℝ, -1 < eps₁ → eps₁ < eps₂ → 2 * Real.log (1 + eps₁) < 2 * Real.log (1 + eps₂))

end CascadeVNext.Phase3PseudoMarginalAsisSpec
