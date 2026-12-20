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
# Prior-fitted networks — second-generation predictive identities

The finite design uses two copies of the row index, one for each sign. The
emission and scale-mixture results use probability measures, so their conclusions
are about the variance and covariance of the actual random variables.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace CascadeVNext.PriorFittedNetworkV2Spec

/-- The same affine law covers response levels and, at zero offset, contrasts. -/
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

/-- Uniform cubature on the positive and negative scaled rows of a frame. -/
def antithetic_orthonormal_cubature_moments : Prop :=
  ∀ {k d : ℕ} (Q : Fin k → Fin d → ℝ), 0 < k →
    (∀ i j, (∑ r, Q r i * Q r j) = if i = j then 1 else 0) →
    let X : Fin k ⊕ Fin k → Fin d → ℝ :=
      Sum.elim (fun r i => Real.sqrt k * Q r i) (fun r i => -(Real.sqrt k * Q r i))
    let w : ℝ := 1 / (2 * k)
    (∀ i, w * ∑ r, X r i = 0) ∧
    (∀ i j, w * (∑ r, X r i * X r j) = if i = j then 1 else 0)

/-- The discarded diagonal is returned as independent variance. The same
quantity bounds the discarded covariance for every pair of queries. -/
def variance_split_discarded_covariance_bound : Prop :=
  ∀ {I : Type} {n : ℕ} (u v o : I → Fin n → ℝ) (d : I → ℝ) (κ ρ : ℝ),
    (∀ i, u i = v i + o i) → (∀ i j, v i ⬝ᵥ o j = 0) →
    0 ≤ κ → 0 ≤ ρ → ρ ≤ 1 →
    let discarded (i : I) := (1 - ρ) * (v i ⬝ᵥ v i) + o i ⬝ᵥ o i
    (∀ i, 0 ≤ discarded i ∧
      κ * ρ * (v i ⬝ᵥ v i) + κ * (d i + discarded i) = κ * (u i ⬝ᵥ u i + d i)) ∧
    (∀ i j, |κ * (u i ⬝ᵥ u j) - κ * ρ * (v i ⬝ᵥ v j)| ≤
      κ * Real.sqrt (discarded i * discarded j))

/-- Each state law makes the two emissions independent with the same mean.
The mixture cannot produce a noiseless duplicate, even with zero-weight states. -/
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

/-- Conditioning on the scale, the two moment hypotheses are the Gaussian
covariance and Isserlis identities. No density or discrete support is required. -/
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

/-- Conditioning a restricted query block agrees with restricting the full
posterior. The query mean is arbitrary and the context observations are centered. -/
def gaussian_schur_projectivity : Prop :=
  ∀ {Q S : Type} {n : ℕ} (emb : S ↪ Q) (KccInv : Matrix (Fin n) (Fin n) ℝ)
    (Kqq : Matrix Q Q ℝ) (Kqc : Matrix Q (Fin n) ℝ) (μ : Q → ℝ) (y : Fin n → ℝ),
    let Ksc := Kqc.submatrix emb id
    let Kss := Kqq.submatrix emb emb
    let postMean := μ + (Kqc * KccInv) *ᵥ y
    let postCov := Kqq - Kqc * KccInv * Kqcᵀ
    (μ ∘ emb) + Ksc *ᵥ (KccInv *ᵥ y) = postMean ∘ emb ∧
    Kss - Ksc * (KccInv * Kscᵀ) = postCov.submatrix emb emb

/-- For a causal stationary AR(1) process `e (t + 1) = ρ * e t + η t` whose
innovations have conditional mean zero and conditional covariance `σ² δ_{st}`
given `e 0`, scaling `e 0` by `√(1 - ρ²)` and differencing subsequent steps
whitens all time coordinates to `σ² I`, while the conditional forecast
covariance of `u h = e h - ρ ^ h * e 0` given `e 0` equals
`σ² * ρ ^ |h - k| * g (min h k)` almost everywhere for every pair `(h, k)`. -/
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

/-- Half-open rank cells give a pointwise uniform marginal, including at ties
on cell boundaries. Each state density has unit Lebesgue integral. -/
def continuous_rank_coupling_preserves_marginals : Prop :=
  ∀ (R : ℕ) (lam : ℝ), 0 < R → 0 ≤ lam → lam ≤ 1 →
    let cell (r : Fin R) := Set.Ico ((r.val : ℝ) / R) (((r.val : ℝ) + 1) / R)
    let g (r : Fin R) (u : ℝ) := 1 - lam + (cell r).indicator (fun _ => lam * R) u
    (∀ r, ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g r u) ∧
    (∀ r, ∫ u in Set.Ico (0 : ℝ) 1, g r u = 1) ∧
    (∀ u ∈ Set.Ico (0 : ℝ) 1, (1 / (R : ℝ)) * ∑ r, g r u = 1)

/-- The protected component places a uniform cap on the increase in log loss. -/
def protected_mixture_log_regret_bound : Prop :=
  ∀ p₀ p₁ η ηmax : ℝ, 0 < p₀ → 0 ≤ p₁ → 0 ≤ η → η ≤ ηmax → ηmax < 1 →
    let q := (1 - η) * p₀ + η * p₁
    0 < q ∧ -Real.log q + Real.log p₀ ≤ -Real.log (1 - ηmax)

/-- Zero before the first innovation, then the previous chronological entry. -/
def ar1Lag {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

def ar1Difference {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - ρ * ar1Lag v i

/-- Row zero is the first forecast step, one innovation after the known state. -/
def ar1Accumulation (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h j => if j.val ≤ h.val then ρ ^ (h.val - j.val) else 0

/-- Finite-horizon innovation covariance. Only the closed form needs to exclude
unit roots. The spectral floor holds even at zero variance and for an empty block. -/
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

/-- The degree-two interaction kernel on a positive number of features. -/
def polynomial_kernel_psd : Prop :=
  ∀ {m d : ℕ} (lam : ℝ) (z : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    0 < d → 0 ≤ lam →
    0 ≤ ∑ i, ∑ j, c i * c j * (lam * (1 + (∑ k, z i k * z j k) / (d : ℝ)) ^ 2)

end CascadeVNext.PriorFittedNetworkV2Spec

namespace CascadeVNext.PriorFittedNetworkV2

theorem predictive_mixture_moments_and_affine :
    PriorFittedNetworkV2Spec.predictive_mixture_moments_and_affine := by
  intro H α μ v hα hsum hv mean total
  have center : (∑ h, α h * μ h ^ 2) - mean μ ^ 2 = ∑ h, α h * (μ h - mean μ) ^ 2 := by
    have expand (h : Fin H) : α h * (μ h - mean μ) ^ 2 =
        α h * μ h ^ 2 - α h * μ h * (2 * mean μ) + α h * mean μ ^ 2 := by ring
    simp_rw [expand]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hsum]
    unfold mean
    ring
  refine ⟨sum_nonneg fun h _ => mul_nonneg (hα h) (add_nonneg (hv h) (sq_nonneg _)),
    center, ?_, ?_⟩
  · unfold total
    simp only [mul_add, sum_add_distrib]
    rw [← center, add_sub_assoc]
  · intro c s _
    have shift : mean (fun h => c + s * μ h) = c + s * mean μ := by
      unfold mean
      simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
      rw [mul_sum]
      exact congrArg (c + ·) (sum_congr rfl fun h _ => mul_left_comm _ _ _)
    refine ⟨shift, ?_⟩
    unfold total
    rw [shift]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun h _ => by ring

theorem antithetic_orthonormal_cubature_moments :
    PriorFittedNetworkV2Spec.antithetic_orthonormal_cubature_moments := by
  intro k d Q hk hQ X w
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro i
    simp [Fintype.sum_sum_type, X, sum_neg_distrib]
  · intro i j
    have prod (r : Fin k) : Real.sqrt k * Q r i * (Real.sqrt k * Q r j) =
        k * (Q r i * Q r j) := by
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hk'.le]
    simp only [Fintype.sum_sum_type, X, Sum.elim_inl, Sum.elim_inr, neg_mul_neg, prod,
      ← mul_sum, hQ, w]
    field_simp
    ring

/-- Concatenating the scaled retained part and the orthogonal residual realizes
the discarded kernel as a Gram matrix, even at the endpoints of the split. -/
private lemma discarded_gram {I : Type} {n : ℕ} (v o : I → Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ z : I → Fin n ⊕ Fin n → ℝ, ∀ i j,
      z i ⬝ᵥ z j = t * (v i ⬝ᵥ v j) + o i ⬝ᵥ o j := by
  refine ⟨fun i => Sum.elim (fun a => Real.sqrt t * v i a) (o i), fun i j => ?_⟩
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt ht]

theorem variance_split_discarded_covariance_bound :
    PriorFittedNetworkV2Spec.variance_split_discarded_covariance_bound := by
  intro I n u v o d κ ρ hu horth hκ _ hρ discarded
  have split (i j : I) : u i ⬝ᵥ u j = v i ⬝ᵥ v j + o i ⬝ᵥ o j := by
    rw [hu i, hu j, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (o i) (v j), horth, horth, add_zero, zero_add]
  obtain ⟨z, hz⟩ := discarded_gram v o (sub_nonneg.mpr hρ)
  have diag (i : I) : z i ⬝ᵥ z i = discarded i := hz i i
  constructor
  · intro i
    constructor
    · rw [← diag]
      exact sum_nonneg fun a _ => mul_self_nonneg _
    · rw [split]
      unfold discarded
      ring
  · intro i j
    have error : κ * (u i ⬝ᵥ u j) - κ * ρ * (v i ⬝ᵥ v j) = κ * (z i ⬝ᵥ z j) := by
      rw [split, hz]
      ring
    rw [error, abs_mul, abs_of_nonneg hκ, ← diag, ← diag]
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (z i) (z j)

theorem duplicate_latent_independent_emission_gap :
    PriorFittedNetworkV2Spec.duplicate_latent_independent_emission_gap := by
  intro Ω _ R α P _ X Y hα hsum hX hY hind heq vx vy mix
  have average (f : Ω → ℝ) (hf : ∀ r, Integrable f (P r)) :
      Integrable f mix ∧ mix[f] = ∑ r, α r * (P r)[f] := by
    have h (r : Fin R) (_ : r ∈ univ) :
        Integrable f (ENNReal.ofReal (α r) • P r) :=
      (hf r).smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_finsetSum_measure.mpr h, ?_⟩
    rw [integral_finsetSum_measure h]
    exact sum_congr rfl fun r _ => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hα r), smul_eq_mul]
  have hD (r : Fin R) := (hX r).sub (hY r)
  have zero (r : Fin R) : (P r)[X - Y] = 0 := by
    simp only [Pi.sub_apply, integral_sub ((hX r).integrable one_le_two)
      ((hY r).integrable one_le_two), heq r, sub_self]
  obtain ⟨hInt, hmean⟩ := average (X - Y) (fun r => (hD r).integrable one_le_two)
  simp only [zero, mul_zero, sum_const_zero] at hmean
  have gap : Var[X - Y; mix] = ∑ r, α r * (Var[X; P r] + Var[Y; P r]) := by
    rw [variance_of_integral_eq_zero hInt.aemeasurable hmean,
      (average (fun ω => (X - Y) ω ^ 2) (fun r => (hD r).integrable_sq)).2]
    refine sum_congr rfl fun r _ => ?_
    rw [← variance_of_integral_eq_zero (hD r).aemeasurable (zero r),
      variance_sub (hX r) (hY r), (hind r).covariance_eq_zero (hX r) (hY r),
      mul_zero, sub_zero]
  refine ⟨gap, gap.symm ▸ ?_⟩
  obtain ⟨r, hr, hne⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  exact sum_pos' (fun s _ => mul_nonneg (hα s) (add_pos (vx s) (vy s)).le)
    ⟨r, hr, mul_pos (lt_of_le_of_ne (hα r) (Ne.symm hne)) (add_pos (vx r) (vy r))⟩

theorem scale_mixture_second_and_fourth_moments :
    PriorFittedNetworkV2Spec.scale_mixture_second_and_fourth_moments := by
  intro Ω I mΩ P _ T Y C hT hpos hT2 hY hY2 m hzero hsecond hfourth
  have hm : m ≤ mΩ := hT.comap_le
  have tower (f g : Ω → ℝ) (h : P[f | m] =ᵐ[P] g) : P[f] = P[g] :=
    (integral_condExp (μ := P) (f := f) hm).symm.trans (integral_congr_ae h)
  have mean (i : I) : P[Y i] = 0 := by
    rw [tower _ _ (hzero i)]
    simp
  have second (i j : I) : P[Y i * Y j] = P[T] * C i j := by
    rw [tower _ _ (hsecond i j), integral_mul_const]
  have diag (i : I) : P[Y i ^ 2] = P[T] * C i i := by
    rw [sq, second]
  constructor
  · have hnn : 0 ≤ᵐ[P] T := hpos.mono fun _ h => h.le
    refine (integral_nonneg_of_ae hnn).lt_of_ne fun he => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hT2.integrable one_le_two)).mp he.symm
    obtain ⟨ω, hp, hzω⟩ := (hpos.and hz).exists
    exact hp.ne' hzω
  · intro i j
    have fourth : cov[Y i ^ 2, Y j ^ 2; P] =
        Var[T; P] * C i i * C j j + 2 * P[T ^ 2] * C i j ^ 2 := by
      rw [covariance_eq_sub (hY2 i) (hY2 j), diag, diag, tower _ _ (hfourth i j),
        integral_mul_const, variance_eq_sub hT2]
      simp only [Pi.pow_apply]
      ring
    refine ⟨?_, fourth, ?_⟩
    · rw [covariance_eq_sub (hY i) (hY j), mean, zero_mul, sub_zero, second]
    · intro hv hi hj hij
      rw [fourth, hij, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact mul_pos (mul_pos hv hi) hj

theorem gaussian_schur_projectivity :
    PriorFittedNetworkV2Spec.gaussian_schur_projectivity := by
  intro Q S n emb KccInv Kqq Kqc μ y Ksc Kss postMean postCov
  -- After reassociation both contractions sum only over context indices.
  constructor
  · rw [Matrix.mulVec_mulVec]
    rfl
  · rw [← Matrix.mul_assoc]
    rfl

theorem ar1_whitening_and_conditional_covariance :
    PriorFittedNetworkV2Spec.ar1_whitening_and_conditional_covariance := by
  intro Ω _ P _ e η ρ σ2 hρ hσ m v₀ g c w u he0 hη hrec hv0 hvη hηcov he0η hηm hη2m
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  have hfp : ρ ^ 2 * v₀ + σ2 = v₀ := by
    unfold v₀
    field_simp
    ring
  have base : g 0 = 0 := by simp [g]
  have step (d : ℕ) : g (d + 1) = 1 + ρ ^ 2 * g d := by
    unfold g
    rw [Nat.mul_succ, pow_add]
    field_simp
    ring
  have pos (d : ℕ) : 0 < g (d + 1) := by
    induction d with
    | zero => rw [step, base, mul_zero, add_zero]; exact one_pos
    | succ d ih =>
      rw [step]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) ih.le)
  have he_eq (t : ℕ) : e (t + 1) = (fun ω => ρ * e t ω) + η t := by
    ext ω; exact hrec t ω
  have he_lp (t : ℕ) : MemLp (e t) 2 P := by
    induction t with
    | zero => exact he0
    | succ t ih => rw [he_eq t]; exact (ih.const_mul ρ).add (hη t)
  have hu_lp (h : ℕ) : MemLp (u h) 2 P := (he_lp h).sub (he0.const_mul (ρ ^ h))
  have hcausal (s : ℕ) : ∀ t, s ≤ t → cov[e s, η t; P] = 0 := by
    induction s with
    | zero => intro t _; exact he0η t
    | succ s ih =>
      intro t hst
      rw [he_eq s, covariance_add_left ((he_lp s).const_mul ρ) (hη s) (hη t),
        covariance_const_mul_left, ih t (Nat.le_of_succ_le hst),
        hηcov s t (Nat.ne_of_lt hst), mul_zero, add_zero]
  have hstat (t : ℕ) : Var[e t; P] = v₀ := by
    induction t with
    | zero => exact hv0
    | succ t ih =>
      rw [← covariance_self (he_lp (t + 1)).aemeasurable, he_eq t,
        covariance_add_left ((he_lp t).const_mul ρ) (hη t) (((he_lp t).const_mul ρ).add (hη t)),
        covariance_add_right ((he_lp t).const_mul ρ) ((he_lp t).const_mul ρ) (hη t),
        covariance_add_right (hη t) ((he_lp t).const_mul ρ) (hη t),
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
        covariance_const_mul_right, covariance_comm (η t) (e t),
        hcausal t t le_rfl, covariance_self (he_lp t).aemeasurable,
        covariance_self (hη t).aemeasurable, ih, hvη t]
      linarith [hfp]
  have hw_diff (t : ℕ) : w (t + 1) = η t := by
    ext ω
    simp only [w, hrec t ω]
    ring
  have hw_white (s t : ℕ) : cov[w s, w t; P] = if s = t then σ2 else 0 := by
    cases s with
    | zero =>
      cases t with
      | zero =>
        simp only [ ↓reduceIte, w]
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self he0.aemeasurable, hv0]
        have hsq : Real.sqrt (1 - ρ ^ 2) * (Real.sqrt (1 - ρ ^ 2) * v₀) =
            (1 - ρ ^ 2) * v₀ := by
          rw [← mul_assoc, Real.mul_self_sqrt hd.le]
        rw [hsq]
        unfold v₀
        field_simp
      | succ k =>
        simp only [Nat.zero_ne_add_one, ↓reduceIte, hw_diff k, w]
        rw [covariance_const_mul_left, he0η k, mul_zero]
    | succ j =>
      cases t with
      | zero =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, hw_diff j, w]
        rw [covariance_comm, covariance_const_mul_left, he0η j, mul_zero]
      | succ k =>
        rw [hw_diff j, hw_diff k]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, covariance_self (hη j).aemeasurable, hvη j]
        · have hne : j + 1 ≠ k + 1 := fun h => hjk (Nat.succ.inj h)
          simp only [hne, ↓reduceIte, hηcov j k hjk]
  have hu_rec (h : ℕ) : u (h + 1) = (fun ω => ρ * u h ω) + η h := by
    ext ω
    simp only [u, Pi.add_apply, hrec h ω, pow_succ']
    ring
  have hu_orth (h t : ℕ) (hht : h ≤ t) : cov[u h, η t; P] = 0 := by
    have hu_def : u h = e h - fun ω => ρ ^ h * e 0 ω := rfl
    rw [hu_def, covariance_sub_left (he_lp h) (he0.const_mul (ρ ^ h)) (hη t),
      covariance_const_mul_left, hcausal h t hht, he0η t, mul_zero, sub_zero]
  have hu_diag (h : ℕ) : cov[u h, u h; P] = σ2 * g h := by
    induction h with
    | zero =>
      have hu0 : u 0 = 0 := by ext ω; simp [u]
      rw [hu0, covariance_zero_left, base, mul_zero]
    | succ h ih =>
      rw [hu_rec h,
        covariance_add_left ((hu_lp h).const_mul ρ) (hη h) (((hu_lp h).const_mul ρ).add (hη h)),
        covariance_add_right ((hu_lp h).const_mul ρ) ((hu_lp h).const_mul ρ) (hη h),
        covariance_add_right (hη h) ((hu_lp h).const_mul ρ) (hη h),
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
        covariance_const_mul_right, covariance_comm (η h) (u h),
        hu_orth h h le_rfl, covariance_self (hη h).aemeasurable, ih, hvη h, step h]
      ring
  have hu_lag (h d : ℕ) : cov[u h, u (h + d); P] = σ2 * ρ ^ d * g h := by
    induction d with
    | zero => simp [hu_diag h]
    | succ d ih =>
      rw [← Nat.add_assoc, hu_rec (h + d),
        covariance_add_right (hu_lp h) ((hu_lp (h + d)).const_mul ρ) (hη (h + d)),
        covariance_const_mul_right, hu_orth h (h + d) (Nat.le_add_right h d),
        add_zero, ih, pow_succ']
      ring
  have hu_cov (h k : ℕ) : cov[u h, u k; P] = c h k := by
    rcases le_total h k with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [hu_lag h d]
      unfold c
      rw [Nat.dist_eq_sub_of_le hle, Nat.add_sub_cancel_left, min_eq_left hle]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [covariance_comm, hu_lag k d]
      unfold c
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, Nat.add_sub_cancel_left, min_eq_right hle]
  have hu0_eq : u 0 = 0 := by ext ω; simp [u]
  have hu_rec_smul (h : ℕ) : u (h + 1) = ρ • u h + η h := by
    ext ω; exact hu_rec h ▸ rfl
  have hu_mean_cond (h : ℕ) : P[u h | m] =ᵐ[P] 0 := by
    induction h with
    | zero => rw [hu0_eq, condExp_zero]
    | succ h ih =>
      rw [hu_rec_smul h]
      refine (condExp_add ((hu_lp h).const_smul ρ |>.integrable one_le_two)
        ((hη h).integrable one_le_two) m).trans ?_
      refine ((condExp_smul ρ (u h) m).add (hηm h)).trans ?_
      filter_upwards [ih] with ω hω
      simp [hω]
  have hu_orth_cond (h : ℕ) : ∀ t, h ≤ t → P[u h * η t | m] =ᵐ[P] 0 := by
    induction h with
    | zero =>
      intro t _
      have hz : u 0 * η t = 0 := by ext ω; simp [hu0_eq]
      rw [hz, condExp_zero]
    | succ h ih =>
      intro t hht
      have hprod : u (h + 1) * η t = ρ • (u h * η t) + η h * η t := by
        ext ω
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          congrFun (hu_rec h) ω]
        ring
      rw [hprod]
      refine (condExp_add (((hu_lp h).integrable_mul (hη t)).smul ρ)
        ((hη h).integrable_mul (hη t)) m).trans ?_
      refine ((condExp_smul ρ (u h * η t) m).add (hη2m h t)).trans ?_
      have hne : h ≠ t := Nat.ne_of_lt hht
      filter_upwards [ih t (Nat.le_of_succ_le hht)] with ω hω
      simp [hω, hne]
  have hu_diag_cond (h : ℕ) : P[u h * u h | m] =ᵐ[P] fun _ => σ2 * g h := by
    induction h with
    | zero =>
      have hz : u 0 * u 0 = 0 := by ext ω; simp [hu0_eq]
      rw [hz, condExp_zero, base, mul_zero]
      rfl
    | succ h ih =>
      have hprod : u (h + 1) * u (h + 1) =
          (ρ ^ 2) • (u h * u h) + ((2 * ρ) • (u h * η h) + η h * η h) := by
        ext ω
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          congrFun (hu_rec h) ω]
        ring
      have hi1 : Integrable (u h * u h) P := (hu_lp h).integrable_mul (hu_lp h)
      have hi2 : Integrable (u h * η h) P := (hu_lp h).integrable_mul (hη h)
      have hi3 : Integrable (η h * η h) P := (hη h).integrable_mul (hη h)
      rw [hprod]
      refine (condExp_add (hi1.smul (ρ ^ 2)) ((hi2.smul (2 * ρ)).add hi3) m).trans ?_
      refine ((condExp_smul (ρ ^ 2) (u h * u h) m).add
        ((condExp_add (hi2.smul (2 * ρ)) hi3 m).trans
          ((condExp_smul (2 * ρ) (u h * η h) m).add (hη2m h h)))).trans ?_
      filter_upwards [ih, hu_orth_cond h h le_rfl] with ω h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte] at h1 h2 ⊢
      rw [h1, h2, step h]
      ring
  have hu_lag_cond (h d : ℕ) : P[u h * u (h + d) | m] =ᵐ[P] fun _ => σ2 * ρ ^ d * g h := by
    induction d with
    | zero =>
      simpa using hu_diag_cond h
    | succ d ih =>
      have hprod : u h * u (h + (d + 1)) = ρ • (u h * u (h + d)) + u h * η (h + d) := by
        ext ω
        rw [← Nat.add_assoc]
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          congrFun (hu_rec (h + d)) ω]
        ring
      rw [hprod]
      refine (condExp_add (((hu_lp h).integrable_mul (hu_lp (h + d))).smul ρ)
        ((hu_lp h).integrable_mul (hη (h + d))) m).trans ?_
      refine ((condExp_smul ρ (u h * u (h + d)) m).add
        (hu_orth_cond h (h + d) (Nat.le_add_right h d))).trans ?_
      filter_upwards [ih] with ω hω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω ⊢
      rw [hω, pow_succ']
      ring
  have hu_prod_cond (h k : ℕ) : P[u h * u k | m] =ᵐ[P] fun _ => c h k := by
    rcases le_total h k with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine (hu_lag_cond h d).mono fun ω hω => ?_
      rw [hω]
      unfold c
      rw [Nat.dist_eq_sub_of_le hle, Nat.add_sub_cancel_left, min_eq_left hle]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [mul_comm (u (k + d)) (u k)]
      refine (hu_lag_cond k d).mono fun ω hω => ?_
      rw [hω]
      unfold c
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, Nat.add_sub_cancel_left, min_eq_right hle]
  have hu_centered_cond (h k : ℕ) :
      P[(u h - P[u h | m]) * (u k - P[u k | m]) | m] =ᵐ[P] fun _ => c h k := by
    have hae : (u h - P[u h | m]) * (u k - P[u k | m]) =ᵐ[P] u h * u k := by
      filter_upwards [hu_mean_cond h, hu_mean_cond k] with ω hh hk
      simp [hh, hk]
    exact (condExp_congr_ae hae).trans (hu_prod_cond h k)
  exact ⟨div_pos hσ hd, hfp, base, fun d => ⟨step d, pos d⟩, hstat, hw_white,
    hu_mean_cond, hu_prod_cond, hu_centered_cond, hu_cov⟩

theorem continuous_rank_coupling_preserves_marginals :
    PriorFittedNetworkV2Spec.continuous_rank_coupling_preserves_marginals := by
  intro R lam hR hl hu cell g
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcell (r : Fin R) : cell r ⊆ Set.Ico (0 : ℝ) 1 := by
    refine Set.Ico_subset_Ico (by positivity) ?_
    rw [div_le_iff₀ hR', one_mul]
    exact_mod_cast r.isLt
  have measurable (r : Fin R) : MeasurableSet (cell r) := measurableSet_Ico
  refine ⟨?_, ?_, ?_⟩
  · intro r u _
    apply add_nonneg (sub_nonneg.mpr hu)
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hl hR'.le) _
  · intro r
    have hc (a : ℝ) : IntegrableOn (fun _ => a) (Set.Ico (0 : ℝ) 1) :=
      integrableOn_const measure_Ico_lt_top.ne
    have width : volume.real (cell r) = 1 / R := by
      unfold cell
      rw [Real.volume_real_Ico, ← sub_div, add_sub_cancel_left,
        max_eq_left (by positivity)]
    unfold g
    rw [integral_add (hc _) ((hc _).indicator (measurable r)),
      setIntegral_indicator (measurable r), Set.inter_eq_self_of_subset_right (hcell r),
      setIntegral_const, setIntegral_const, width, Real.volume_real_Ico, smul_eq_mul, smul_eq_mul]
    norm_num
    field_simp
    ring
  · intro u h
    -- The natural floor selects exactly one cell, including at a left endpoint.
    have hnonneg := mul_nonneg h.1 hR'.le
    let owner : Fin R := ⟨⌊u * R⌋₊, (Nat.floor_lt hnonneg).mpr
      (by simpa using mul_lt_mul_of_pos_right h.2 hR')⟩
    have mem (r : Fin R) : u ∈ cell r ↔ owner = r := by
      rw [Fin.ext_iff]
      exact (and_congr (div_le_iff₀ hR') (lt_div_iff₀ hR')).trans
        (Nat.floor_eq_iff hnonneg).symm
    simp only [g, Set.indicator, mem, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
    field_simp
    ring

theorem protected_mixture_log_regret_bound :
    PriorFittedNetworkV2Spec.protected_mixture_log_regret_bound := by
  intro p₀ p₁ η ηmax hp₀ hp₁ hη hcap hmax q
  have hbase := sub_pos.mpr hmax
  have hfloor : (1 - ηmax) * p₀ ≤ q :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hcap 1) hp₀.le).trans
      (le_add_of_nonneg_right (mul_nonneg hη hp₁))
  have hpos := mul_pos hbase hp₀
  have hlog := Real.log_le_log hpos hfloor
  rw [Real.log_mul hbase.ne' hp₀.ne'] at hlog
  exact ⟨hpos.trans_le hfloor, by linarith⟩

open PriorFittedNetworkV2Spec

private lemma ar1_lag_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin n) :
    ar1Lag v i.succ = v i.castSucc := by
  simp [ar1Lag]
  rfl

private lemma ar1_left_inverse (n : ℕ) (ρ : ℝ) (ξ : Fin n → ℝ) :
    ar1Difference ρ (ar1Accumulation n ρ *ᵥ ξ) = ξ := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      simp [ar1Difference, ar1Lag, ar1Accumulation, Matrix.mulVec, dotProduct]
    | succ i =>
      rw [ar1Difference, ar1_lag_succ]
      simp only [ar1Accumulation, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.val_succ, Fin.val_castSucc, mul_sum, ← sum_sub_distrib]
      rw [sum_eq_single i.succ]
      · simp
      · intro j _ hne
        have hj : j.val ≠ i.val + 1 := fun he => hne (Fin.ext he)
        by_cases h : j.val ≤ i.val
        · rw [ite_eq_left (by omega), ite_eq_left h,
            show i.val + 1 - j.val = i.val - j.val + 1 by omega, pow_succ', mul_assoc, sub_self]
        · simp [h, show ¬ j.val ≤ i.val + 1 by omega]
      · simp

private lemma ar1_difference_bound {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ) :
    (∑ i, (ar1Difference ρ v i) ^ 2) ≤ (1 + |ρ|) ^ 2 * ∑ i, (v i) ^ 2 := by
  have shift : (∑ i, (ar1Lag v i) ^ 2) ≤ ∑ i, (v i) ^ 2 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => (v i) ^ 2)]
      simp only [ar1_lag_succ, show ar1Lag v 0 = 0 by simp [ar1Lag], zero_pow (by decide : 2 ≠ 0),
        zero_add]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have point (x y : ℝ) : (x - ρ * y) ^ 2 ≤ (1 + |ρ|) * (x ^ 2 + |ρ| * y ^ 2) := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg h (sq_nonneg (x + y))]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x - y))]
  calc
    _ ≤ ∑ i, (1 + |ρ|) * ((v i) ^ 2 + |ρ| * (ar1Lag v i) ^ 2) :=
      sum_le_sum fun i _ => point _ _
    _ = (1 + |ρ|) * ((∑ i, (v i) ^ 2) + |ρ| * ∑ i, (ar1Lag v i) ^ 2) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ (1 + |ρ|) * ((∑ i, (v i) ^ 2) + |ρ| * ∑ i, (v i) ^ 2) := by gcongr
    _ = _ := by ring

private lemma ar1_geometric_sum {n : ℕ} (ρ : ℝ) (hρ : |ρ| ≠ 1) (h k : Fin n) :
    (∑ j : Fin n with j.val ≤ min h.val k.val, ρ ^ (h.val - j.val) * ρ ^ (k.val - j.val)) =
    ρ ^ Nat.dist h.val k.val * ((1 - ρ ^ (2 * (min h.val k.val + 1))) / (1 - ρ ^ 2)) := by
  have hr : ρ ^ 2 ≠ 1 := fun he => hρ (by rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_one])
  let t := min h.val k.val
  have geom : (1 - ρ ^ (2 * (t + 1))) / (1 - ρ ^ 2) =
      ∑ i ∈ range (t + 1), (ρ ^ 2) ^ i := by
    rw [geom_sum_eq hr, pow_mul, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [geom, mul_sum]
  refine sum_bij (fun j _ => t - j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_range.mpr (by omega)
  · intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply Fin.ext
    omega
  · intro j hj
    have := mem_range.mp hj
    exact ⟨⟨t - j, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.sub_le t j⟩,
      Nat.sub_sub_self (by omega : j ≤ t)⟩
  · intro j hj
    have := (mem_filter.mp hj).2
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    unfold Nat.dist
    omega

/-- Pair the accumulated transpose with the differenced input and apply
Cauchy–Schwarz. This avoids any assumption of stationarity. -/
private lemma ar1_transpose_bound {n : ℕ} (ρ : ℝ) (u : Fin n → ℝ)
    (inv : ar1Accumulation n ρ *ᵥ ar1Difference ρ u = u) :
    (∑ i, (u i) ^ 2) ≤ (1 + |ρ|) ^ 2 * ∑ j, ((ar1Accumulation n ρ)ᵀ *ᵥ u) j ^ 2 := by
  let w := (ar1Accumulation n ρ)ᵀ *ᵥ u
  have pair : (∑ i, w i * ar1Difference ρ u i) = ∑ i, (u i) ^ 2 := by
    change w ⬝ᵥ ar1Difference ρ u = _
    rw [show w = u ᵥ* ar1Accumulation n ρ from Matrix.mulVec_transpose _ _,
      ← Matrix.dotProduct_mulVec, inv]
    simp only [dotProduct, sq]
  have cs := sum_mul_sq_le_sq_mul_sq univ w (ar1Difference ρ u)
  rw [pair] at cs
  have hw : 0 ≤ ∑ j, (w j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases (sum_nonneg (s := univ) (fun i _ => sq_nonneg (u i))).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (sq_nonneg _) hw
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (∑ i, (u i) ^ 2) ^ 2 := (sq _).symm
    _ ≤ _ := cs.trans (mul_le_mul_of_nonneg_left (ar1_difference_bound ρ u) hw)
    _ = _ := by unfold w; ring

theorem ar1_covariance_spectral_floor : PriorFittedNetworkV2Spec.ar1_covariance_spectral_floor := by
  intro n ρ σ2 hσ B L C
  have left : Function.LeftInverse B L.mulVec := ar1_left_inverse n ρ
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp left.injective)
  have right : ∀ v, L *ᵥ B v = v := by
    intro v
    obtain ⟨ξ, rfl⟩ := surj v
    rw [left ξ]
  have entries (h k : Fin n) : C h k = σ2 * ∑ j : Fin n with j.val ≤ min h.val k.val,
      ρ ^ (h.val - j.val) * ρ ^ (k.val - j.val) := by
    simp only [C, L, ar1Accumulation, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul, sum_filter, le_min_iff]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.val ≤ h.val <;> by_cases kj : j.val ≤ k.val <;> simp [hj, kj]
  refine ⟨left, right, ar1_difference_bound ρ, entries, ?_, ?_⟩
  · intro hρ h k
    rw [entries, ar1_geometric_sum ρ hρ, mul_assoc]
  intro u
  have quad : σ2 * (∑ j, ((Lᵀ *ᵥ u) j) ^ 2) = ∑ h, ∑ k, u h * C h k * u k := by
    rw [sum_comm (f := fun h k => u h * C h k * u k), ← Matrix.dot_mulVec_eq_sum_sum]
    unfold C
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [sq, dotProduct]
  refine ⟨quad, ?_⟩
  rw [← quad, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_comm _ ((1 + |ρ|) ^ 2)]
  exact mul_le_mul_of_nonneg_left (ar1_transpose_bound ρ u (right u)) hσ

theorem polynomial_kernel_psd : PriorFittedNetworkV2Spec.polynomial_kernel_psd := by
  intro m d lam z c hd hlam
  let Z : Matrix (Fin m) (Fin d) ℝ := Matrix.of z
  let E : Matrix (Fin m) Unit ℝ := Matrix.of fun _ _ => 1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  -- The all-ones matrix and normalized feature Gram matrix are PSD.
  -- Their sum stays PSD under the entrywise square (Schur product).
  have gram := (Matrix.posSemidef_self_mul_conjTranspose E).add
    ((Matrix.posSemidef_self_mul_conjTranspose Z).smul (inv_nonneg.mpr hd'.le))
  have h := ((gram.hadamard gram).smul hlam).dotProduct_mulVec_nonneg c
  rw [Matrix.dot_mulVec_eq_sum_sum, sum_comm] at h
  simp only [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, E, Z, Matrix.of_apply, star_trivial, Fintype.sum_unique,
    smul_eq_mul, one_mul] at h
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [div_eq_mul_inv]
  ring

end CascadeVNext.PriorFittedNetworkV2
