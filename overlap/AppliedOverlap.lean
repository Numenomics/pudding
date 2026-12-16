import Overlap
import EventResidual
import EventWitness
import TailRisk
import Rounding

/- The final interface uses Lebedev's checked theorem as a term.
   No hypothesis about the hypergraph problem remains in these signatures. -/
noncomputable section
namespace ProductEvents
open Finset
variable {k : ℕ} {α : Type*} [Fintype α] {q : α → ℝ} {f : (Fin k → α) → ℝ}

theorem projectionInequality (hk : 1 ≤ k)
    (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    let b := max (avg q f) (1 - avg q f)
    projectionVariance q f i ≤ b^2 * (b^((-1:ℝ)/k)-1) :=
  conditionalVarianceSharp Overlap.exact_all hk hq hu hb hf i

theorem globalInequality (hk : 1 ≤ k)
    (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1) (hb : isBit f) (hf : symmetric f) (i : Fin k) :
    (k:ℝ) * projectionVariance q f i ≤ (1-1/(2*(k:ℝ)))^(2*k-1)/2 :=
  conditionalVarianceUniform Overlap.exact_all hk hq hu hb hf i

theorem logResidualInequality (hk : 1 ≤ k)
    {l : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hn : ∑ a, q a * Real.exp (l a) = 1) {v : ℝ} (hv : 0 ≤ v) :
    ∃ η ∈ Set.Icc (0:ℝ) 1, residual q (hinge v l) k ≤
      (Real.sqrt (2*k*information q l*η)-v*η)/(1+η/k)^k :=
  residualCertificate Overlap.exact_all hk hq hu hn hv

theorem binaryTailComparison (hk : 1 ≤ k)
    {h : α → ℝ} (had : feasible q h k) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (r : ℝ) (g : Bool → ℝ), feasible (binaryLaw r) g k ∧
       call q h k t ≤ call (binaryLaw r) g k t :=
  callDominated Overlap.exact_all hk had ht

theorem sharpAbsoluteMoment (hk : 1 ≤ k) :
    (∀ (q h : α → ℝ), feasible q h k → absMean q h k ≤ absEnvelope k) ∧
    ∃ g : Bool → ℝ, let b := binaryLaw (1-1/(2*(k:ℝ))); feasible b g k ∧
                      absMean b g k = absEnvelope k :=
  ⟨fun _ _ had => absUpper Overlap.exact_all hk had, absWitness Overlap.exact_all hk⟩

theorem sharpRounding {s : Finset ℕ} {p Y : ℕ → ℝ} {a : ℝ} (hk : 6 ≤ k)
    (hp : 0 < a) (hl : a ≤ 1/3) (he : (1-a)^k=1/2) (hd : Overlap.Scalar.Input s p Y a) :
    (Overlap.Scalar.cost s p Y k (1/2) + k * labelError s p Y / 4000 ≤ k*a) ∨
    (∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ Overlap.Scalar.cost s p Y k b ≤ k*a-1/100000) := by
  have data := Overlap.NatRow.data_of_records Overlap.arithmetic
  have ht := Overlap.Quadrilateral.grid_test (by omega : 2 ≤ k)
    (Overlap.Reciprocal.grid data hk)
  exact alternative (by omega) ht hp hl he hd

end ProductEvents
