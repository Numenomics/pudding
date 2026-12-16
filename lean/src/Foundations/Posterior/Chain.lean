import Foundations.Posterior.WindowControl
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Finset Posterior.WindowControl
noncomputable section

namespace Posterior.FinitePath

/- α indexes positions, β marked windows, ι active indices in a window.
   prob x b i j is the full conditional probability of (b,i,j) from x.
   The stationary factorization is the only bridge to the marked windows.
   Repeated positions are allowed. The state space is the support of π. -/
structure Law (α β ι : Type*) [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] where
  π : α → ℝ
  μ : β → ℝ
  win : β → Window ι
  label : β → ι → α
  prob : α → β → ι → ι → ℝ
  support : ∀ x, 0 < π x
  unit : ∑ x, π x = 1
  nonnegative : ∀ b, 0 ≤ μ b
  valid : ∀ x b i j, 0 ≤ prob x b i j
  stochastic : ∀ x, ∑ b, ∑ i, ∑ j, prob x b i j = 1
  balance : ∀ x b i j, π x * prob x b i j =
    if x = label b i then μ b * (win b).e i j else 0

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]

def avg (L : Law α β ι) (g : α → ℝ) : ℝ := ∑ x, L.π x * g x

def expand (L : Law α β ι) (g : β → ι → ι → ℝ) (x : α) : ℝ :=
  ∑ b, ∑ i, ∑ j, L.prob x b i j * g b i j

def step (L : Law α β ι) (g : α → ℝ) : α → ℝ :=
  expand L fun b _ j => g (L.label b j)

def F (L : Law α β ι) (g : α → α → ℝ) : ℝ :=
  avg L fun x => expand L (fun b _ j => g x (L.label b j)) x

def energy (L : Law α β ι) (g : α → ℝ) : ℝ :=
  F L fun x y => (g x - g y)^2 / 2

def cross (L : Law α β ι) (u v : α → ℝ) : ℝ :=
  F L fun x y => (u y-u x)*v y

theorem collect (L : Law α β ι) (g : α → β → ι → ι → ℝ) :
    avg L (fun x => expand L (g x) x) =
    ∑ b, L.μ b * E (L.win b) (fun i j => g (L.label b i) b i j) := by
  unfold avg expand E
  simp_rw [mul_sum, ← mul_assoc, L.balance]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [ite_mul]

theorem disintegrate (L : Law α β ι) (g : α → α → ℝ) :
    F L g = ∑ b, L.μ b * E (L.win b) (fun i j => g (L.label b i) (L.label b j)) :=
  collect L (fun x b _ j => g x (L.label b j))

theorem reverse (L : Law α β ι) (g : α → α → ℝ) :
    F L g = F L (fun i j => g j i) := by
  rw [disintegrate,disintegrate]
  refine sum_congr rfl fun b _ => ?_
  rw [WindowControl.flip]

theorem leftLaw (L : Law α β ι) (g : α → ℝ) :
    F L (fun x _ => g x) = avg L g := by
  unfold F avg expand
  simp_rw [← sum_mul,L.stochastic,one_mul]

theorem rightLaw (L : Law α β ι) (g : α → ℝ) :
    F L (fun _ y => g y) = avg L g :=
  (reverse L (fun _ y => g y)).trans (leftLaw L g)

theorem stationary (L : Law α β ι) (g : α → ℝ) :
    avg L (step L g) = avg L g := rightLaw L g

theorem future (L : Law α β ι) (f g : α → ℝ) :
    F L (fun x y => f x * g y) = avg L (fun x => f x * step L g x) := by
  unfold F avg step expand
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem nonnegF (L : Law α β ι) (g : α → α → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    0 ≤ F L g := by
  refine sum_nonneg fun x _ => mul_nonneg (L.support x).le ?_
  refine sum_nonneg fun b _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  exact mul_nonneg (L.valid x b i j) (hg _ _)

theorem energyNonneg (L : Law α β ι) (g : α → ℝ) : 0 ≤ energy L g :=
  nonnegF L _ (fun _ _ => by positivity)

theorem fsub (L : Law α β ι) (g f : α → α → ℝ) :
    F L (fun x y => g x y - f x y) = F L g - F L f := by
  unfold F avg expand
  simp only [mul_sub,sum_sub_distrib]

theorem fadd (L : Law α β ι) (g f : α → α → ℝ) :
    F L (fun x y => g x y + f x y) = F L g + F L f := by
  unfold F avg expand
  simp only [mul_add,sum_add_distrib]

theorem fscale (L : Law α β ι) (c : ℝ) (g : α → α → ℝ) :
    F L (fun x y => c * g x y) = c * F L g := by
  unfold F avg expand
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem contract (L : Law α β ι) (g : α → ℝ) :
    energy L (step L g) ≤ energy L g := by
  let z := step L g
  let u := fun x => g x - z x
  let a := fun x y => u x*(g y - z x)
  have ha : F L a = 0 := by
    have e : a = fun x y => u x * g y - u x*z x := by
      funext x y
      unfold a
      ring
    rw [e, fsub, future, leftLaw]
    exact sub_self _
  have hb : F L (fun x y => a y x) = 0 := (reverse L a).symm.trans ha
  have hc : (fun x y => (g x-g y)^2/2 - (z x-z y)^2/2) =
      fun x y => (u x+u y)^2/2 - a x y - a y x := by
    funext x y
    unfold a u
    ring
  have he : energy L g - energy L z = F L (fun x y => (u x+u y)^2/2) := by
    unfold energy
    rw [← fsub, hc, fsub, fsub, ha, hb, sub_zero,sub_zero]
  apply sub_nonneg.mp
  rw [he]
  exact nonnegF L _ fun _ _ => by positivity

theorem polar (L : Law α β ι) (f g : α → ℝ) :
    2 * cross L f (f+g) = energy L f + energy L (f+g) - energy L g := by
  let P := fun x y => (f y-f x) * ((f+g) y)
  have h : 2 * F L P = F L (fun x y => P x y + P y x) := by
    rw [fadd,← reverse L P,two_mul]
  change 2 * F L P = _
  unfold energy
  rw [h, ← fadd, ← fsub]
  congr 1
  funext x y
  simp only [P,Pi.add_apply]
  ring

structure Report (L : Law α β ι) where
  f : α → ℝ
  g : β → ι → ℝ
  z : β → ι → ℝ
  solve : ∀ b i, f (L.label b i) = g b i + z b i
  row : ∀ b, Row (L.win b) (g b) (z b)

variable {L : Law α β ι}

def control (s : Report L) (b : β) (i j : ι) : ℝ := R (s.g b) (s.z b) i j

theorem stepZero (s : Report L) (x : α) : expand L (control s) x = 0 := by
  apply (mul_eq_zero.mp (show L.π x * expand L (control s) x = 0 from ?_)).resolve_left
    (L.support x).ne'
  unfold expand
  simp_rw [mul_sum, ← mul_assoc, L.balance]
  refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  by_cases h : x = L.label b i
  · simp only [h,ite_true,mul_assoc,control,← mul_sum,centered (s.row b),mul_zero]
  · simp [h]

theorem stepCost (s : Report L) :
    avg L (expand L (fun b i j => control s b i j ^ 2)) ≤ 2*energy L s.f := by
  rw [show avg L (expand L (fun b i j => control s b i j ^ 2)) = _ from
        collect L (fun _ b i j => control s b i j ^ 2)]
  unfold energy
  rw [disintegrate,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (secondMoment (v:=fun i => s.f (L.label b i))
    (s.row b) (s.solve b)) (L.nonnegative b)

theorem stepCov (s : Report L) (g : α → ℝ) :
    avg L (expand L (fun b i j => control s b i j * g (L.label b j))) =
      cross L s.f g := by
  rw [show avg L (expand L (fun b i j => control s b i j * g (L.label b j))) = _ from
        collect L (fun _ b i j => control s b i j * g (L.label b j))]
  unfold cross
  rw [disintegrate]
  refine sum_congr rfl fun b _ => ?_
  exact congrArg (fun z => L.μ b * z)
    (incoming (v:=fun i => s.f (L.label b i)) (s.row b) (s.solve b)
      (fun i => g (L.label b i)))

/- These operations are finite sums over every possible sequence of marked
   windows. The offset lets us compare MSE about an arbitrary fixed target. -/
def payment (s : Report L) (c : ℝ) (b : β) (i j : ι) : ℝ :=
  s.f (L.label b j) - c * control s b i j

def path : List (Report L) → ℝ → ℝ → (ℝ → ℝ) → α → ℝ
  | [], _, t, test => fun _ => test t
  | s::ss, c, t, test => expand L fun b i j =>
      path ss c (t + payment s c b i j) test (L.label b j)

def first : List (Report L) → α → ℝ
  | [] => 0
  | s::ss => step L (s.f + first ss)

def second : List (Report L) → ℝ → α → ℝ
  | [], _ => 0
  | s::ss, c => expand L fun b i j =>
      second ss c (L.label b j) + payment s c b i j ^ 2 +
        2 * payment s c b i j * first ss (L.label b j)

def charge : List (Report L) → ℝ
  | [] => 0
  | s::ss => energy L s.f + charge ss

theorem expLinear (L : Law α β ι) (x : α) (a c : ℝ) (v w : β → ι → ι → ℝ) :
    expand L (fun b i j => a + c * v b i j + w b i j) x =
      a + c*expand L v x + expand L w x := by
  calc
    _ = a * (∑ b, ∑ i, ∑ j, L.prob x b i j) + c*expand L v x + expand L w x := by
      unfold expand
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [L.stochastic,mul_one]

theorem expSub (L : Law α β ι) (x : α) (v w : β → ι → ι → ℝ) :
    expand L (fun b i j => v b i j - w b i j) x =
      expand L v x - expand L w x := by
  unfold expand
  simp only [mul_sub,sum_sub_distrib]

theorem correctionMean (s : Report L) (ss : List (Report L)) (c : ℝ) (x : α) :
    expand L (fun b i j => payment s c b i j + first ss (L.label b j)) x =
      first (s::ss) x := by
  have he : (fun b i j => payment s c b i j + first ss (L.label b j)) =
      (fun b i j => 0 + (-c)*control s b i j + (s.f + first ss) (L.label b j)) := by
    funext b i j
    simp only [payment,Pi.add_apply]
    ring
  rw [he,expLinear,stepZero,mul_zero,zero_add,zero_add]
  rfl

theorem firstMoment (ss : List (Report L)) (c t : ℝ) (x : α) :
    path ss c t id x = t + first ss x := by
  induction ss generalizing t x with
  | nil => simp [path,first]
  | cons s ss ih =>
    rw [path]
    simp_rw [ih]
    calc
      _ = expand L (fun b i j => t + 0*control s b i j +
          (payment s c b i j + first ss (L.label b j))) x := by
        simp only [zero_mul,add_zero,add_assoc]
      _ = _ := by rw [expLinear,zero_mul,add_zero,correctionMean]

theorem anyStart (ss : List (Report L)) (c : ℝ) (x : α) :
    path ss c 0 id x = path ss 0 0 id x := by
  rw [firstMoment,firstMoment]

theorem secondMomentPath (ss : List (Report L)) (c t : ℝ) (x : α) :
    path ss c t (fun z => z^2) x = t^2 + 2*t*first ss x + second ss c x := by
  induction ss generalizing t x with
  | nil => simp [path,first,second]
  | cons s ss ih =>
    rw [path]
    simp_rw [ih]
    calc
      _ = expand L (fun b i j => t^2 +
           (2*t)*(payment s c b i j + first ss (L.label b j)) +
           (second ss c (L.label b j) + payment s c b i j ^ 2 +
             2*payment s c b i j * first ss (L.label b j))) x := by
        congr 1
        funext b i j
        ring
      _ = _ := by rw [expLinear,correctionMean]; rfl

theorem secondRec (s : Report L) (ss : List (Report L)) (c : ℝ) :
    avg L (second (s::ss) 0) - avg L (second (s::ss) c) =
    avg L (second ss 0) - avg L (second ss c) +
    2*c*cross L s.f (s.f+first ss) -
    c^2*avg L (expand L (fun b i j => control s b i j ^ 2)) := by
  conv_rhs =>
    rw [← stationary L (second ss 0), ← stationary L (second ss c),
      ← stepCov s (s.f+first ss)]
  unfold avg
  rw [second,second]
  unfold step expand
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [payment, Pi.add_apply]
  ring

theorem gainBound (ss : List (Report L)) {c : ℝ} (hc : 0 ≤ c) :
    c * energy L (first ss) + (c - 2*c^2) * charge ss ≤
      avg L (second ss 0) - avg L (second ss c) := by
  induction ss with
  | nil => simp [first,charge,energy,F,avg,expand,second]
  | cons s ss ih =>
    rw [charge,first,secondRec]
    have h1 := mul_le_mul_of_nonneg_left (contract L (s.f + first ss)) hc
    have h2 := mul_le_mul_of_nonneg_left (stepCost s) (sq_nonneg c)
    have h3 := congrArg (fun z => c*z) (polar L s.f (first ss))
    linarith only [ih,h1,h2,h3]

def risk (ss : List (Report L)) (c target : ℝ) : ℝ :=
  avg L (path ss c (-target) (fun z => z^2))

theorem fullPath (ss : List (Report L)) {c : ℝ} (hc : 0 ≤ c) (target : ℝ) :
    c * energy L (first ss) + (c-2*c^2) * charge ss ≤ risk ss 0 target - risk ss c target := by
  have h : risk ss 0 target - risk ss c target =
      avg L (second ss 0) - avg L (second ss c) := by
    unfold risk avg
    simp_rw [secondMomentPath]
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  exact gainBound ss hc

theorem finiteGain (ss : List (Report L)) (target : ℝ) :
    risk ss (1/3) target + charge ss / 9 ≤ risk ss 0 target := by
  have h := fullPath ss (show (0:ℝ) ≤ 1/3 by norm_num) target
  linarith only [h, energyNonneg L (first ss)]

theorem noIncrease (ss : List (Report L)) (target : ℝ) :
    risk ss (1/2) target ≤ risk ss 0 target := by
  have h := fullPath ss (show (0:ℝ) ≤ 1/2 by norm_num) target
  linarith only [h, energyNonneg L (first ss)]

/- Solvability is a consequence of the same local flow bound. Multiplying
   the desired equation by w avoids any division by weights. -/
def system (W : Window ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun g i := W.w i*g i + ∑ j, W.e i j*g j
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t v := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    rw [mul_left_comm _ t]
    congr 1
    exact sum_congr rfl fun j _ => by ring

theorem systemInjective {W : Window ι} (hw : ∀ i, 0 < W.w i) :
    Function.Injective (system W) := by
  have zero (u : ι → ℝ) (hu : system W u = 0) : u = 0 := by
    have hh : E W (fun i j => u i^2/2 + u i*u j) =
        -(∑ i, W.w i * u i^2)/2 := by
      unfold E
      rw [← sum_neg_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      have hs : W.w i*u i + ∑ j, W.e i j * u j = 0 := congrFun hu i
      calc
        _ = (∑ j, W.e i j)*(u i^2/2) + u i*(∑ j, W.e i j*u j) := by
          rw [sum_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [W.rows]
          linear_combination u i * hs
    have hh' := positive W u
    rw [hh] at hh'
    funext i
    have he := single_le_sum (f:=fun i => W.w i * u i^2)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i)
    by_contra hn
    have hp := mul_pos (hw i) (sq_pos_of_ne_zero (show u i ≠ 0 from hn))
    linarith only [hp,he,hh']
  intro u v huv
  exact sub_eq_zero.mp (zero (u-v) (by rw [map_sub,huv,sub_self]))

theorem existsReport (L : Law α β ι) (active : ∀ b i, 0 < (L.win b).w i)
    (f : α → ℝ) : ∃ s : Report L, s.f = f := by
  have ex (b : β) : ∃ g : ι → ℝ, system (L.win b) g =
      fun i => (L.win b).w i * f (L.label b i) :=
    (LinearMap.injective_iff_surjective.mp (systemInjective (active b))) _
  choose g hg using ex
  refine ⟨⟨f,g,fun b i => f (L.label b i) - g b i, ?_, ?_⟩,rfl⟩
  · intro b i
    ring
  · intro b i
    have h : (L.win b).w i*g b i + ∑ j, (L.win b).e i j*g b j =
        (L.win b).w i * f (L.label b i) := congrFun (hg b) i
    linarith only [h]

/-- No hypothesis about the mixing time or variance of the corrected path.
    Both paths sum n reports divided by n. The only stochastic hypothesis
    is the finite marked law, plus positive active weights for existence. -/
theorem stationaryAverages (L : Law α β ι) (active : ∀ b i, 0 < (L.win b).w i)
    (f : α → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ s : Report L, (∀ x, s.f x = f x / n) ∧
      (∀ x, path (List.replicate n s) (1/3) 0 id x =
        path (List.replicate n s) 0 0 id x) ∧
      (∀ t, risk (List.replicate n s) (1/3) t + energy L f / (9*n)
        ≤ risk (List.replicate n s) 0 t) := by
  obtain ⟨s,hs⟩ := existsReport L active (fun i => f i / n)
  refine ⟨s,fun x => congrFun hs x, anyStart _ _, ?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : energy L s.f = (1/(n:ℝ)^2) * energy L f := by
    unfold energy
    rw [hs, ← fscale]
    congr 1
    funext x y
    field_simp
  have cc (m : ℕ) : charge (List.replicate m s) = m * energy L s.f := by
    induction m with
    | zero => simp [charge]
    | succ m ih =>
      rw [List.replicate_succ,charge,ih,Nat.cast_succ]
      ring
  intro t
  have eq : charge (List.replicate n s) / 9 = energy L f / (9*n) := by
    rw [cc,hd]
    field_simp
  rw [← eq]
  exact finiteGain _ t

end Posterior.FinitePath
