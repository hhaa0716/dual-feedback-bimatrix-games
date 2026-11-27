import Feedback.Cube.Interval

/-! An interval expression with a failed positive-denominator guard has no
enclosure. Successful computations apply at every point of the closed box. -/
namespace Feedback.Cube

inductive Expr (ι : Type) where
  | var : ι → Expr ι
  | const : ℤ → ℤ → Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | sub : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  | div : Expr ι → Expr ι → Expr ι
  | minimum : Expr ι → Expr ι → Expr ι
  | maximum : Expr ι → Expr ι → Expr ι
  | neg : Expr ι → Expr ι
  | square : Expr ι → Expr ι
  | sqrt : Expr ι → Expr ι
  | positive : Expr ι → Expr ι

namespace Expr

noncomputable def real (env : ι → ℝ) : Expr ι → ℝ
  | .var i => env i
  | .const a b => (a : ℝ)/b
  | .add a b => real env a + real env b
  | .sub a b => real env a - real env b
  | .mul a b => real env a * real env b
  | .div a b => real env a / real env b
  | .minimum a b => min (real env a) (real env b)
  | .maximum a b => max (real env a) (real env b)
  | .neg a => -real env a
  | .square a => (real env a)^2
  | .sqrt a => Real.sqrt (real env a)
  | .positive a => max 0 (real env a)

private def lift₂ (f : Interval → Interval → Interval) (a b : Option Interval) :
    Option Interval := do return f (← a) (← b)

private def checkedDiv (a b : Option Interval) : Option Interval := do
  let x ← a
  let y ← b
  if 0 < y.lo then return x.div y else none

def enclose (env : ι → Interval) : Expr ι → Option Interval
  | .var i => some (env i)
  | .const a b => if 0 < b then some (Interval.literal a b) else none
  | .add a b => lift₂ Interval.add (enclose env a) (enclose env b)
  | .sub a b => lift₂ Interval.sub (enclose env a) (enclose env b)
  | .mul a b => lift₂ Interval.mul (enclose env a) (enclose env b)
  | .div a b => checkedDiv (enclose env a) (enclose env b)
  | .minimum a b => lift₂ Interval.minimum (enclose env a) (enclose env b)
  | .maximum a b => lift₂ Interval.maximum (enclose env a) (enclose env b)
  | .neg a => (enclose env a).map Interval.neg
  | .square a => (enclose env a).map Interval.square
  | .sqrt a => (enclose env a).map Interval.sqrt
  | .positive a => (enclose env a).map Interval.positive

private def Good (s : Option Interval) (x : ℝ) : Prop :=
  ∀ i, s = some i → i.Contains x

private theorem good_some {i : Interval} {x : ℝ} (h : i.Contains x) : Good (some i) x :=
  fun _ hi => Option.some.inj hi ▸ h

private theorem good_none (x : ℝ) : Good none x := by simp [Good]

private theorem lift_sound (f : Interval → Interval → Interval) (g : ℝ → ℝ → ℝ)
    (hf : ∀ {a b : Interval} {x y : ℝ}, a.Contains x → b.Contains y → (f a b).Contains (g x y))
    {a b : Option Interval} {x y : ℝ} (ha : Good a x) (hb : Good b y) :
    Good (lift₂ f a b) (g x y) := by
  cases a with
  | none => exact good_none _
  | some i =>
    cases b with
    | none => exact good_none _
    | some j => exact good_some (hf (ha i rfl) (hb j rfl))

private theorem map_sound (f : Interval → Interval) (g : ℝ → ℝ)
    (hf : ∀ {a : Interval} {x : ℝ}, a.Contains x → (f a).Contains (g x))
    {a : Option Interval} {x : ℝ} (ha : Good a x) : Good (a.map f) (g x) := by
  cases a with
  | none => exact good_none _
  | some i => exact good_some (hf (ha i rfl))

private theorem checkedDiv_sound {a b : Option Interval} {x y : ℝ}
    (ha : Good a x) (hb : Good b y) : Good (checkedDiv a b) (x/y) := by
  cases a with
  | none => exact good_none _
  | some i =>
    cases b with
    | none => exact good_none _
    | some j =>
      by_cases hj : 0 < j.lo
      · simpa [checkedDiv, hj] using good_some (Interval.div_sound hj (ha i rfl) (hb j rfl))
      · simpa [checkedDiv, hj] using good_none (x/y)

private theorem enclose_good (env : ι → Interval) (vals : ι → ℝ)
    (h : ∀ i, (env i).Contains (vals i)) (e : Expr ι) :
    Good (enclose env e) (real vals e) := by
  induction e with
  | var i => exact good_some (h i)
  | const a b =>
    by_cases hb : 0 < b
    · simpa [enclose, real, hb] using good_some (Interval.literal_sound a b hb)
    · simpa [enclose, real, hb] using good_none ((a : ℝ)/b)
  | add _ _ ha hb => exact lift_sound _ _ Interval.add_sound ha hb
  | sub _ _ ha hb => exact lift_sound _ _ Interval.sub_sound ha hb
  | mul _ _ ha hb => exact lift_sound _ _ Interval.mul_sound ha hb
  | div _ _ ha hb => exact checkedDiv_sound ha hb
  | minimum _ _ ha hb => exact lift_sound _ _ Interval.minimum_sound ha hb
  | maximum _ _ ha hb => exact lift_sound _ _ Interval.maximum_sound ha hb
  | neg _ ha => exact map_sound _ _ Interval.neg_sound ha
  | square _ ha => exact map_sound _ _ Interval.square_sound ha
  | sqrt _ ha => exact map_sound _ _ Interval.sqrt_sound ha
  | positive _ ha => exact map_sound _ _ Interval.positive_sound ha

/-- Enclosure of the exact real function, conditional only on a successful
execution and the supplied coordinate intervals actually containing the input. -/
theorem enclose_sound {env : ι → Interval} {vals : ι → ℝ}
    (h : ∀ i, (env i).Contains (vals i)) {e : Expr ι} {out : Interval}
    (ok : enclose env e = some out) : out.Contains (real vals e) :=
  enclose_good env vals h e out ok

end Expr
end Feedback.Cube

