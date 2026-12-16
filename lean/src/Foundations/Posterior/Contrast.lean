import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- An observed record leaves a hidden binary choice in each of several
   disjoint pairs. The data from any one realized choice can reveal
   the actual probability and reward of that choice alone. -/
noncomputable section
namespace Posterior.HiddenChoice

structure Pair where
  w₀ : ℝ
  w₁ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ
  d : ℝ
  positive₀ : 0 < b₀
  positive₁ : 0 < b₁
  bound₀ : b₀ ≤ w₀
  bound₁ : b₁ ≤ w₁
  order : 0 ≤ d
  contrast : d ≤ y₁-y₀

variable (p : Pair)

def conductance : ℝ := p.b₀*p.b₁/(p.b₀+p.b₁)
def transfer : ℝ := conductance p * p.d
def left : ℝ := p.y₀ + transfer p / p.w₀
def right : ℝ := p.y₁ - transfer p / p.w₁
def charge : ℝ := conductance p * p.d^2
def raw (L : ℝ → ℝ) : ℝ := p.w₀*L p.y₀ + p.w₁*L p.y₁
def revised (L : ℝ → ℝ) : ℝ := p.w₀*L (left p) + p.w₁*L (right p)
def square (t x : ℝ) : ℝ := (x-t)^2

theorem posLeft : 0 < p.w₀ := p.positive₀.trans_le p.bound₀
theorem posRight : 0 < p.w₁ := p.positive₁.trans_le p.bound₁
theorem conductancePos : 0 < conductance p := by
  have h₀ := p.positive₀
  have h₁ := p.positive₁
  unfold conductance
  positivity

theorem chargePos : 0 ≤ charge p :=
  mul_nonneg (conductancePos p).le (sq_nonneg _)

theorem noCross : p.y₀ ≤ left p ∧ left p ≤ right p ∧ right p ≤ p.y₁ := by
  have h₀ := posLeft p
  have h₁ := posRight p
  have h₂ := p.positive₀
  have h₃ := p.positive₁
  have ha : 0 ≤ transfer p := mul_nonneg (conductancePos p).le p.order
  have hl := div_le_div_of_nonneg_left ha h₂ p.bound₀
  have hr := div_le_div_of_nonneg_left ha h₃ p.bound₁
  have h : transfer p / p.b₀ + transfer p / p.b₁ = p.d := by
    unfold transfer conductance
    field_simp
    ring
  unfold left right
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hl,hr,p.contrast,h],
         sub_le_self _ (by positivity)⟩

theorem preserves : revised p id = raw p id := by
  have h₀ := posLeft p
  have h₁ := posRight p
  unfold revised raw left right
  simp only [id_eq,mul_add,mul_sub,mul_div_cancel₀ _ h₀.ne',mul_div_cancel₀ _ h₁.ne']
  ring

theorem squareIdentity (t : ℝ) :
    raw p (square t) - revised p (square t) =
       transfer p * ((p.y₁-p.y₀)+(right p-left p)) := by
  have ed (w x y : ℝ) : w*(x^2-y^2) = w*(x-y)*(x+y) := by ring
  have hl : p.w₀*(p.y₀-t-(left p-t)) = -transfer p := by
    unfold left
    rw [sub_sub_sub_cancel_right, sub_add_cancel_left, mul_neg,
      mul_div_cancel₀ _ (posLeft p).ne']
  have hr : p.w₁*(p.y₁-t-(right p-t)) = transfer p := by
    unfold right
    rw [sub_sub_sub_cancel_right, sub_sub_cancel, mul_div_cancel₀ _ (posRight p).ne']
  unfold raw revised square
  have e := ed p.w₀ (p.y₀-t) (left p-t)
  have f := ed p.w₁ (p.y₁-t) (right p-t)
  rw [hl] at e
  rw [hr] at f
  linarith only [e,f]

theorem squareSaving (t : ℝ) :
    revised p (square t) + charge p ≤ raw p (square t) := by
  have h := mul_le_mul_of_nonneg_left
    (show p.d ≤ (p.y₁-p.y₀)+(right p-left p) by linarith only [p.contrast,(noCross p).2.1])
    (show 0 ≤ transfer p from mul_nonneg (conductancePos p).le p.order)
  rw [← squareIdentity p t] at h
  have hc : charge p = transfer p * p.d := by unfold charge transfer; ring
  rw [hc]
  linarith only [h]

theorem sharpAtFloor (h₀ : p.b₀=p.w₀) (h₁ : p.b₁=p.w₁)
    (hd : p.d=p.y₁-p.y₀) (t : ℝ) :
    left p = right p ∧ revised p (square t) + charge p = raw p (square t) := by
  have h : transfer p / p.w₀ + transfer p / p.w₁ = p.d := by
    have hl := posLeft p
    have hr := posRight p
    unfold transfer conductance
    rw [h₀,h₁]
    field_simp
    ring
  have he : left p = right p := by unfold left right; linarith only [h,hd]
  have hs := squareIdentity p t
  rw [he,sub_self,add_zero,← hd] at hs
  have hc : charge p = transfer p * p.d := by unfold charge transfer; ring
  exact ⟨he,by linarith only [hs,hc]⟩

def Chord (L : ℝ → ℝ) : Prop :=
  ∀ (x y a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 → L (a*x+b*y) ≤ a*L x+b*L y

theorem interpolate {L : ℝ → ℝ} (h : Chord L)
    {x y z : ℝ} (hl : x ≤ z) (hr : z ≤ y) (hd : x < y) :
    (y-x)*L z ≤ (y-z)*L x+(z-x)*L y := by
  have hp := sub_pos.mpr hd
  have he : (y-z)/(y-x)+(z-x)/(y-x) = 1 := by field_simp; ring
  have ht := h x y _ _ (div_nonneg (sub_nonneg.mpr hr) hp.le)
    (div_nonneg (sub_nonneg.mpr hl) hp.le) he
  rw [show (y-z)/(y-x)*x+(z-x)/(y-x)*y=z by field_simp; ring] at ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hp,mul_comm (L z)] at ht
  exact ht

theorem convexSaving {L : ℝ → ℝ} (h : Chord L) : revised p L ≤ raw p L := by
  obtain ⟨ha,hb,hc⟩ := noCross p
  have hl := ha.trans (hb.trans hc)
  rcases hl.eq_or_lt with he|he
  · have h₀ : left p=p.y₀ := le_antisymm (by linarith) ha
    have h₁ : right p=p.y₁ := le_antisymm hc (by linarith)
    simp only [revised,raw,h₀,h₁,le_refl]
  · have hc₀ := mul_le_mul_of_nonneg_left (interpolate h ha (hb.trans hc) he) (posLeft p).le
    have hc₁ := mul_le_mul_of_nonneg_left (interpolate h (ha.trans hb) hc he) (posRight p).le
    have hm := preserves p
    simp only [revised,raw,id_eq] at hm
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    unfold revised raw
    linarith only [hc₀,hc₁,congrArg (fun z => z*L p.y₀) hm,congrArg (fun z => z*L p.y₁) hm]

/- Conditioned on the retained path, normalize each hidden binary
   experiment. Scaling all four masses by one factor leaves the
   actual revised values unchanged. -/

def UnitMass (ps : List Pair) : Prop := ∀ p ∈ ps, p.w₀+p.w₁=1

def sumLaw (on : Bool) : List Pair → (ℝ → ℝ) → ℝ → ℝ
  | [], L, x => L x
  | p :: ps, L, x =>
      if on then revised p (fun y => sumLaw on ps L (x+y))
      else raw p (fun y => sumLaw on ps L (x+y))

def savings (c : Pair → ℝ) : List Pair → ℝ
  | [] => 0
  | p :: ps => c p + savings c ps

def LocalGain (c : Pair → ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ (p : Pair) (x : ℝ),
    revised p (fun y => L (x+y)) + c p ≤ raw p (fun y => L (x+y))

theorem shiftRaw (ps : List Pair) (L : ℝ → ℝ) (x y : ℝ) :
    sumLaw false ps L (x+y) = sumLaw false ps (fun z => L (z+y)) x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumLaw,Bool.false_eq_true,ite_false,raw]
    rw [add_right_comm x y p.y₀,add_right_comm x y p.y₁,ih,ih]

theorem throughRaw {c : Pair → ℝ} {L : ℝ → ℝ} (hl : LocalGain c L)
    (ps : List Pair) (hm : UnitMass ps) (p : Pair) (x : ℝ) :
    revised p (fun y => sumLaw false ps L (x+y)) + c p ≤
      raw p (fun y => sumLaw false ps L (x+y)) := by
  induction ps generalizing x with
  | nil => exact hl p x
  | cons q ps ih =>
    have hq := hm q (by simp)
    have ht : UnitMass ps := fun v hv => hm v (by simp [hv])
    have ha := mul_le_mul_of_nonneg_left (ih ht (x+q.y₀)) (posLeft q).le
    have hb := mul_le_mul_of_nonneg_left (ih ht (x+q.y₁)) (posRight q).le
    simp only [raw,revised] at ha hb
    simp only [revised,sumLaw,Bool.false_eq_true,ite_false,raw]
    rw [add_right_comm x _ q.y₀,add_right_comm x _ q.y₁,
        add_right_comm x _ q.y₀,add_right_comm x _ q.y₁,
        add_right_comm x _ q.y₀,add_right_comm x _ q.y₁,
        add_right_comm x _ q.y₀,add_right_comm x _ q.y₁]
    linarith only [ha,hb,congrArg (fun z => z*c p) hq]

theorem aggregate {c : Pair → ℝ} {L : ℝ → ℝ} (hl : LocalGain c L)
    (ps : List Pair) (hm : UnitMass ps) (x : ℝ) :
    sumLaw true ps L x + savings c ps ≤ sumLaw false ps L x := by
  induction ps generalizing x with
  | nil => exact (add_zero _).le
  | cons p ps ih =>
    have hp := hm p (by simp)
    have ht : UnitMass ps := fun v hv => hm v (by simp [hv])
    have ha := mul_le_mul_of_nonneg_left (ih ht (x+left p)) (posLeft p).le
    have hb := mul_le_mul_of_nonneg_left (ih ht (x+right p)) (posRight p).le
    have h := throughRaw hl ps ht p x
    simp only [sumLaw,ite_true,Bool.false_eq_true,ite_false,raw,revised,savings] at h ⊢
    linarith only [ha,hb,h,congrArg (fun z => z*savings c ps) hp]

theorem squaredPath (ps : List Pair) (hm : UnitMass ps) (x t : ℝ) :
    sumLaw true ps (square t) x + savings charge ps ≤ sumLaw false ps (square t) x := by
  refine aggregate ?_ ps hm x
  intro p v
  have he : (fun y => square t (v+y)) = square (t-v) := by
    funext y
    unfold square
    ring
  rw [he]
  exact squareSaving p _

theorem convexPath (ps : List Pair) (hm : UnitMass ps) (x : ℝ)
    {L : ℝ → ℝ} (h : Chord L) : sumLaw true ps L x ≤ sumLaw false ps L x := by
  have hg : LocalGain (fun _ => 0) L := by
    intro p v
    rw [add_zero]
    apply convexSaving
    intro a b r s hr hs he
    change L (v+(r*a+s*b)) ≤ r*L (v+a)+s*L (v+b)
    rw [show v+(r*a+s*b) = r*(v+a)+s*(v+b) by
        linarith only [congrArg (fun z => z*v) he]]
    exact h _ _ r s hr hs he
  have hz (ls : List Pair) : savings (fun _ => 0) ls = 0 := by
    induction ls with
    | nil => rfl
    | cons q qs ih => simp only [savings,ih,zero_add]
  simpa only [hz,add_zero] using aggregate hg ps hm x

theorem meanPath (ps : List Pair) (hm : UnitMass ps) (x : ℝ) :
    sumLaw true ps id x = sumLaw false ps id x := by
  have he (on : Bool) (ls : List Pair) (v : ℝ) :
      sumLaw on ls (fun z => -z) v = -sumLaw on ls id v := by
    induction ls generalizing v with
    | nil => rfl
    | cons q qs ih =>
      cases on <;> simp only [sumLaw,ite_true,Bool.false_eq_true,ite_false,raw,revised,ih] <;> ring
  have hi : Chord id := by intro _ _ _ _ _ _ _; exact le_rfl
  have hn : Chord (fun z => -z) := by intro _ _ _ _ _ _ _; exact le_of_eq (by ring)
  have hc := convexPath ps hm x hn
  rw [he,he] at hc
  exact le_antisymm (convexPath ps hm x hi) (neg_le_neg_iff.mp hc)

end Posterior.HiddenChoice
