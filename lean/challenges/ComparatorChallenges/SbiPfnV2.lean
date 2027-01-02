import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Statement-only comparator challenge for `Sbi.Pfn.V2`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Cascade.PriorFittedNetworkV2Spec

def predictive_mixture_moments_and_affine : Prop :=
  ∀ {H : ℕ} (α μ v : Fin H → ℝ),
    (∀ h, 0 ≤ α h) → (∑ h, α h = 1) → (∀ h, 0 ≤ v h) →
    let mean (m : Fin H → ℝ) := ∑ h, α h * m h
    let total (m w : Fin H → ℝ) := ∑ h, α h * (w h + (m h - mean m) ^ 2)
    0 ≤ total μ v ∧
    (∑ h, α h * μ h ^ 2) - mean μ ^ 2 = ∑ h, α h * (μ h - mean μ) ^ 2 ∧
    total μ v = (∑ h, α h * (v h + μ h ^ 2)) - mean μ ^ 2 ∧
    ∀ c s : ℝ, 0 < s →
      mean (fun h => c + s * μ h) = c + s * mean μ ∧
      total (fun h => c + s * μ h) (fun h => s ^ 2 * v h) = s ^ 2 * total μ v

def antithetic_orthonormal_cubature_moments : Prop :=
  ∀ {k d : ℕ} (Q : Fin k → Fin d → ℝ), 0 < k →
    (∀ i j, (∑ r, Q r i * Q r j) = if i = j then 1 else 0) →
    let X : Fin k ⊕ Fin k → Fin d → ℝ :=
      Sum.elim (fun r i => Real.sqrt k * Q r i) (fun r i => -(Real.sqrt k * Q r i))
    let w : ℝ := 1 / (2 * k)
    (∀ i, w * ∑ r, X r i = 0) ∧
    (∀ i j, w * (∑ r, X r i * X r j) = if i = j then 1 else 0)

def variance_split_discarded_covariance_bound : Prop :=
  ∀ {I : Type} {n : ℕ} (u v o : I → Fin n → ℝ) (d : I → ℝ) (κ ρ : ℝ),
    (∀ i, u i = v i + o i) → (∀ i j, v i ⬝ᵥ o j = 0) →
    0 ≤ κ → 0 ≤ ρ → ρ ≤ 1 →
    let discarded (i : I) := (1 - ρ) * (v i ⬝ᵥ v i) + o i ⬝ᵥ o i
    (∀ i, 0 ≤ discarded i ∧
      κ * ρ * (v i ⬝ᵥ v i) + κ * (d i + discarded i) = κ * (u i ⬝ᵥ u i + d i)) ∧
    (∀ i j, |κ * (u i ⬝ᵥ u j) - κ * ρ * (v i ⬝ᵥ v j)| ≤
      κ * Real.sqrt (discarded i * discarded j))

def duplicate_latent_independent_emission_gap : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {R : ℕ} (α : Fin R → ℝ)
    (P : Fin R → Measure Ω) [∀ r, IsProbabilityMeasure (P r)] (X Y : Ω → ℝ),
    (∀ r, 0 ≤ α r) → (∑ r, α r = 1) →
    (∀ r, MemLp X 2 (P r)) → (∀ r, MemLp Y 2 (P r)) →
    (∀ r, IndepFun X Y (P r)) → (∀ r, (P r)[X] = (P r)[Y]) →
    (∀ r, 0 < Var[X; P r]) → (∀ r, 0 < Var[Y; P r]) →
    let mix := ∑ r, ENNReal.ofReal (α r) • P r
    Var[X - Y; mix] = (∑ r, α r * (Var[X; P r] + Var[Y; P r])) ∧
    0 < Var[X - Y; mix]

def scale_mixture_second_and_fourth_moments : Prop :=
  ∀ {Ω I : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ) (Y : I → Ω → ℝ) (C : I → I → ℝ),
    Measurable T → (∀ᵐ ω ∂P, 0 < T ω) → MemLp T 2 P →
    (∀ i, MemLp (Y i) 2 P) → (∀ i, MemLp (Y i ^ 2) 2 P) →
    let m := MeasurableSpace.comap T inferInstance
    (∀ i, P[Y i | m] =ᵐ[P] 0) →
    (∀ i j, P[Y i * Y j | m] =ᵐ[P] fun ω => T ω * C i j) →
    (∀ i j, P[Y i ^ 2 * Y j ^ 2 | m] =ᵐ[P] fun ω =>
      T ω ^ 2 * (C i i * C j j + 2 * C i j ^ 2)) →
    0 < P[T] ∧ ∀ i j,
      cov[Y i, Y j; P] = P[T] * C i j ∧
      cov[Y i ^ 2, Y j ^ 2; P] =
        Var[T; P] * C i i * C j j + 2 * P[T ^ 2] * C i j ^ 2 ∧
      (0 < Var[T; P] → 0 < C i i → 0 < C j j → C i j = 0 →
        0 < cov[Y i ^ 2, Y j ^ 2; P])

def gaussian_schur_projectivity : Prop :=
  ∀ {Q S : Type} {n : ℕ} (emb : S ↪ Q) (KccInv : Matrix (Fin n) (Fin n) ℝ)
    (Kqq : Matrix Q Q ℝ) (Kqc : Matrix Q (Fin n) ℝ) (μ : Q → ℝ) (y : Fin n → ℝ),
    let Ksc := Kqc.submatrix emb id
    let Kss := Kqq.submatrix emb emb
    let postMean := μ + (Kqc * KccInv) *ᵥ y
    let postCov := Kqq - Kqc * KccInv * Kqcᵀ
    (μ ∘ emb) + Ksc *ᵥ (KccInv *ᵥ y) = postMean ∘ emb ∧
    Kss - Ksc * (KccInv * Kscᵀ) = postCov.submatrix emb emb

def ar1_whitening_and_conditional_covariance : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e η : ℕ → Ω → ℝ) (ρ σ2 : ℝ),
    |ρ| < 1 → 0 < σ2 →
    let m := MeasurableSpace.comap (e 0) inferInstance
    let v₀ := σ2 / (1 - ρ ^ 2)
    let g (d : ℕ) := (1 - ρ ^ (2 * d)) / (1 - ρ ^ 2)
    let c (h k : ℕ) := σ2 * ρ ^ Nat.dist h k * g (min h k)
    let w : ℕ → Ω → ℝ
      | 0 => fun ω => Real.sqrt (1 - ρ ^ 2) * e 0 ω
      | t + 1 => fun ω => e (t + 1) ω - ρ * e t ω
    let u (h : ℕ) : Ω → ℝ := fun ω => e h ω - ρ ^ h * e 0 ω
    MemLp (e 0) 2 P →
    (∀ t, MemLp (η t) 2 P) →
    (∀ t ω, e (t + 1) ω = ρ * e t ω + η t ω) →
    Var[e 0; P] = v₀ →
    (∀ t, Var[η t; P] = σ2) →
    (∀ s t, s ≠ t → cov[η s, η t; P] = 0) →
    (∀ t, cov[e 0, η t; P] = 0) →
    (∀ t, P[η t | m] =ᵐ[P] 0) →
    (∀ s t, P[η s * η t | m] =ᵐ[P] fun _ => if s = t then σ2 else 0) →
    0 < v₀ ∧ ρ ^ 2 * v₀ + σ2 = v₀ ∧ g 0 = 0 ∧
    (∀ d, g (d + 1) = 1 + ρ ^ 2 * g d ∧ 0 < g (d + 1)) ∧
    (∀ t, Var[e t; P] = v₀) ∧
    (∀ s t, cov[w s, w t; P] = if s = t then σ2 else 0) ∧
    (∀ h, P[u h | m] =ᵐ[P] 0) ∧
    (∀ h k, P[u h * u k | m] =ᵐ[P] fun _ => c h k) ∧
    (∀ h k, P[(u h - P[u h | m]) * (u k - P[u k | m]) | m] =ᵐ[P] fun _ => c h k) ∧
    (∀ h k, cov[u h, u k; P] = c h k)

def continuous_rank_coupling_preserves_marginals : Prop :=
  ∀ (R : ℕ) (lam : ℝ), 0 < R → 0 ≤ lam → lam ≤ 1 →
    let cell (r : Fin R) := Set.Ico ((r.val : ℝ) / R) (((r.val : ℝ) + 1) / R)
    let g (r : Fin R) (u : ℝ) := 1 - lam + (cell r).indicator (fun _ => lam * R) u
    (∀ r, ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g r u) ∧
    (∀ r, ∫ u in Set.Ico (0 : ℝ) 1, g r u = 1) ∧
    (∀ u ∈ Set.Ico (0 : ℝ) 1, (1 / (R : ℝ)) * ∑ r, g r u = 1)

def protected_mixture_log_regret_bound : Prop :=
  ∀ p₀ p₁ η ηmax : ℝ, 0 < p₀ → 0 ≤ p₁ → 0 ≤ η → η ≤ ηmax → ηmax < 1 →
    let q := (1 - η) * p₀ + η * p₁
    0 < q ∧ -Real.log q + Real.log p₀ ≤ -Real.log (1 - ηmax)

def ar1Lag {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

def ar1Difference {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - ρ * ar1Lag v i

def ar1Accumulation (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h j => if j.val ≤ h.val then ρ ^ (h.val - j.val) else 0

def ar1_covariance_spectral_floor : Prop :=
  ∀ (n : ℕ) (ρ σ2 : ℝ), 0 ≤ σ2 →
    let B := ar1Difference (n := n) ρ
    let L := ar1Accumulation n ρ
    let C := σ2 • (L * Lᵀ)
    (∀ ξ, B (L *ᵥ ξ) = ξ) ∧ (∀ v, L *ᵥ B v = v) ∧
    (∀ v, (∑ i, (B v i) ^ 2) ≤ (1 + |ρ|) ^ 2 * ∑ i, (v i) ^ 2) ∧
    (∀ h k, C h k = σ2 * ∑ j : Fin n with j.val ≤ min h.val k.val,
        ρ ^ (h.val - j.val) * ρ ^ (k.val - j.val)) ∧
    (|ρ| ≠ 1 → ∀ h k, C h k = σ2 * ρ ^ Nat.dist h.val k.val *
      ((1 - ρ ^ (2 * (min h.val k.val + 1))) / (1 - ρ ^ 2))) ∧
    ∀ u : Fin n → ℝ,
      σ2 * (∑ j, ((Lᵀ *ᵥ u) j) ^ 2) = ∑ h, ∑ k, u h * C h k * u k ∧
      σ2 / (1 + |ρ|) ^ 2 * (∑ i, (u i) ^ 2) ≤ ∑ h, ∑ k, u h * C h k * u k

def polynomial_kernel_psd : Prop :=
  ∀ {m d : ℕ} (lam : ℝ) (z : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    0 < d → 0 ≤ lam →
    0 ≤ ∑ i, ∑ j, c i * c j * (lam * (1 + (∑ k, z i k * z j k) / (d : ℝ)) ^ 2)

end Cascade.PriorFittedNetworkV2Spec

namespace Cascade.PriorFittedNetworkV2

theorem predictive_mixture_moments_and_affine :
    PriorFittedNetworkV2Spec.predictive_mixture_moments_and_affine := by
  sorry

theorem antithetic_orthonormal_cubature_moments :
    PriorFittedNetworkV2Spec.antithetic_orthonormal_cubature_moments := by
  sorry

theorem variance_split_discarded_covariance_bound :
    PriorFittedNetworkV2Spec.variance_split_discarded_covariance_bound := by
  sorry

theorem duplicate_latent_independent_emission_gap :
    PriorFittedNetworkV2Spec.duplicate_latent_independent_emission_gap := by
  sorry

theorem scale_mixture_second_and_fourth_moments :
    PriorFittedNetworkV2Spec.scale_mixture_second_and_fourth_moments := by
  sorry

theorem gaussian_schur_projectivity :
    PriorFittedNetworkV2Spec.gaussian_schur_projectivity := by
  sorry

theorem ar1_whitening_and_conditional_covariance :
    PriorFittedNetworkV2Spec.ar1_whitening_and_conditional_covariance := by
  sorry

theorem continuous_rank_coupling_preserves_marginals :
    PriorFittedNetworkV2Spec.continuous_rank_coupling_preserves_marginals := by
  sorry

theorem protected_mixture_log_regret_bound :
    PriorFittedNetworkV2Spec.protected_mixture_log_regret_bound := by
  sorry

theorem ar1_covariance_spectral_floor :
    PriorFittedNetworkV2Spec.ar1_covariance_spectral_floor := by
  sorry

theorem polynomial_kernel_psd :
    PriorFittedNetworkV2Spec.polynomial_kernel_psd := by
  sorry

end Cascade.PriorFittedNetworkV2
