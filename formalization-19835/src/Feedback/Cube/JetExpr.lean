import Feedback.Cube.Secant
import Feedback.Cube.Expr

/-! Executable centered expression checking. Square roots are used by the
gain's direct interval bound; they are excluded from the centered pass. -/
namespace Feedback.Cube
open CubeCover (Point Box)
namespace Expr
private def combine (f : Jet → Jet → Jet) (a b : Option Jet) : Option Jet := do
  return f (← a) (← b)

def negJet (x : Jet) := (Jet.constant ⟨0,0⟩).sub x
def maxJet (x y : Jet) := negJet ((negJet x).minimum (negJet y))

def encloseJet (v : ι → Jet) : Expr ι → Option Jet
  | .var i => some (v i)
  | .const a b => if 0 < b then some (Jet.constant (Interval.literal a b)) else none
  | .add a b => combine Jet.add (encloseJet v a) (encloseJet v b)
  | .sub a b => combine Jet.sub (encloseJet v a) (encloseJet v b)
  | .mul a b => combine Jet.mul (encloseJet v a) (encloseJet v b)
  | .div a b => do
    let x ← encloseJet v a
    let y ← encloseJet v b
    if 0 < y.v.lo then return x.div y else none
  | .minimum a b => combine Jet.minimum (encloseJet v a) (encloseJet v b)
  | .maximum a b => combine maxJet (encloseJet v a) (encloseJet v b)
  | .neg a => (encloseJet v a).map negJet
  | .square a => (encloseJet v a).map Jet.sq
  | .sqrt _ => none
  | .positive a => (encloseJet v a).map Jet.pos

private def Safe (box : Box) (f : Point → ℝ) (x : Option Jet) :=
  ∀ j, x = some j → Sound box f j

private theorem safe₂ {box : Box} {f g : Point → ℝ} {a b : Option Jet}
    (ha : Safe box f a) (hb : Safe box g b) (op : Jet → Jet → Jet)
    (fn : ℝ → ℝ → ℝ) (hop : ∀ {x y}, Sound box f x → Sound box g y →
      Sound box (fun t => fn (f t) (g t)) (op x y)) :
    Safe box (fun t => fn (f t) (g t)) (combine op a b) := by
  intro j eqn
  cases a <;> cases b <;> simp [combine] at eqn
  subst j
  exact hop (ha _ rfl) (hb _ rfl)

private theorem safe₁ {box : Box} {f : Point → ℝ} {a : Option Jet}
    (ha : Safe box f a) (op : Jet → Jet) (fn : ℝ → ℝ)
    (hop : ∀ {x}, Sound box f x → Sound box (fun t => fn (f t)) (op x)) :
    Safe box (fun t => fn (f t)) (a.map op) := by
  intro j eqn
  cases a <;> simp at eqn
  subst j
  exact hop (ha _ rfl)

private theorem sneg {box : Box} {f : Point → ℝ} {x : Jet} (hx : Sound box f x) :
    Sound box (fun t => -f t) (negJet x) := by
  have hh := sound_sub (sound_const box (a := 0) (v := ⟨0,0⟩)
    (by norm_num [Interval.Contains, Interval.value])) hx
  simpa only [zero_sub,negJet] using hh

theorem encloseJet_sound {box : Box} {v : ι → Jet} {f : ι → Point → ℝ}
    (hv : ∀ i, Sound box (f i) (v i)) (e : Expr ι) :
    ∀ j, encloseJet v e = some j → Sound box (fun p => real (fun i => f i p) e) j := by
  change Safe box _ _
  induction e with
  | var i =>
    intro j eqn
    obtain rfl := Option.some.inj eqn
    exact hv i
  | const a b =>
    intro j eqn
    simp only [encloseJet] at eqn
    split at eqn <;> simp at eqn
    subst j
    exact sound_const _ (Interval.literal_sound _ _ (by assumption))
  | add _ _ ha hb => exact safe₂ ha hb _ _ (fun hf hg => sound_add hf hg)
  | sub _ _ ha hb => exact safe₂ ha hb _ _ (fun hf hg => sound_sub hf hg)
  | mul _ _ ha hb => exact safe₂ ha hb _ _ (fun hf hg => sound_mul hf hg)
  | div e₁ e₂ ha hb =>
    intro j eqn
    cases h₁ : encloseJet v e₁ with
    | none => simp [encloseJet,h₁] at eqn
    | some x =>
      cases h₂ : encloseJet v e₂ with
      | none => simp [encloseJet,h₁,h₂] at eqn
      | some y =>
        by_cases h : 0 < y.v.lo
        · simp [encloseJet,h₁,h₂,h] at eqn
          subst j
          exact sound_div (ha x h₁) (hb y h₂) h
        · simp [encloseJet,h₁,h₂,h] at eqn
  | minimum _ _ ha hb => exact safe₂ ha hb _ _ (fun hf hg => sound_minimum hf hg)
  | maximum _ _ ha hb =>
    apply safe₂ ha hb maxJet max
    intro x y hf hg
    have he (a b : ℝ) : -min (-a) (-b) = max a b := by
      rcases le_total a b with h | h
      · rw [max_eq_right h,min_eq_right (neg_le_neg h),neg_neg]
      · rw [max_eq_left h,min_eq_left (neg_le_neg h),neg_neg]
    simpa only [he,maxJet] using sneg (sound_minimum (sneg hf) (sneg hg))
  | neg _ ha => exact safe₁ ha _ _ (fun hf => sneg hf)
  | square _ ha => exact safe₁ ha Jet.sq (fun v : ℝ => v^2) (fun hf => sound_sq hf)
  | sqrt e => intro j eqn; cases eqn
  | positive _ ha =>
    apply safe₁ ha Jet.pos (fun x => max 0 x)
    intro x hf
    simpa only [max_comm (0:ℝ)] using sound_pos hf

end Expr
end Feedback.Cube
