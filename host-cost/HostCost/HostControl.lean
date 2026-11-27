import Feedback.ApproximateMeterBasic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A branching controller for a fixed-precision filter. The work fields of the
kernels are actual operand charges. The route fields record which kernels were
evaluated and are mathematical instrumentation. The caller provides the stored
encodings and their semantic projections separately. -/
namespace Feedback.HostControl
open ApproximateMeter

inductive Route | first | pure | reference | miss deriving DecidableEq, Repr

def Route.pureScans : Route → ℕ
  | .first => 0
  | _ => 1

def Route.references : Route → ℕ
  | .reference | .miss => 1
  | _ => 0

inductive Outcome (B P : Type)
  | stop (pair : P)
  | next (bank : B)
  deriving Repr

structure RoundResult (B P : Type) where
  outcome : Outcome B P
  route : Route
  ticks : ℕ

/-- The centers and both kinds of endpoint tables are materialized by the
corresponding kernels. Both sorts of endpoint games use exactly the same
oracle. A pure scan returns the selected pure column and its comparison flag. -/
structure Kernels (B X Y M A P : Type) where
  center : B → Charged X
  endpoint : Bool → X → Charged M
  oracle : M → Charged A
  feedback : A → Charged X
  gate : Bool → A → Charged Bool
  column : A → Y
  pureScan : X → Charged (Y × Bool)
  repair : X → Y → Charged P
  update : B → X → Charged B

variable {B X Y M A P : Type}

/-- In particular, the reference endpoint is not constructed on either
earlier success. Even an exhausted final round performs the grid update on
failure, agreeing with the strict finite driver. -/
def round (k : Kernels B X Y M A P) (bank : B) : RoundResult B P :=
  let x := k.center bank
  let e := k.endpoint false x.value
  let a := k.oracle e.value
  let q := k.feedback a.value
  let first := k.gate false a.value
  let t := x.ticks + e.ticks + a.ticks + q.ticks + first.ticks + 1
  if first.value then
    let out := k.repair x.value (k.column a.value)
    ⟨.stop out.value, .first, t + out.ticks⟩
  else
    let scan := k.pureScan q.value
    let t := t + scan.ticks + 1
    if scan.value.2 then
      let out := k.repair q.value scan.value.1
      ⟨.stop out.value, .pure, t + out.ticks⟩
    else
      let f := k.endpoint true q.value
      let b := k.oracle f.value
      let ref := k.gate true b.value
      let t := t + f.ticks + b.ticks + ref.ticks + 1
      if ref.value then
        let out := k.repair q.value (k.column b.value)
        ⟨.stop out.value, .reference, t + out.ticks⟩
      else
        let next := k.update bank q.value
        ⟨.next next.value, .miss, t + next.ticks⟩

structure Limits where
  center : ℕ
  endpoint : ℕ
  oracle : ℕ
  feedback : ℕ
  gate : ℕ
  pureScan : ℕ
  repair : ℕ
  update : ℕ

def Limits.round (l : Limits) : ℕ :=
  l.center + 2*(l.endpoint+l.oracle+l.gate) + l.feedback +
    l.pureScan+l.repair+l.update+3

/-- Each predicate applies to the stored operands of its own primitive.
It can combine semantic well-formedness, a coordinate bound, common denominator
bounds and a dimension bound. -/
structure Valid (B X Y M A P : Type) where
  bank : B → Prop
  row : X → Prop
  col : Y → Prop
  table : M → Prop
  reply : A → Prop
  pair : P → Prop

def Spec {α : Type} (ok : α → Prop) (bound : ℕ) (z : Charged α) : Prop :=
  ok z.value ∧ z.ticks ≤ bound

structure LocalBounds (k : Kernels B X Y M A P) (v : Valid B X Y M A P)
    (l : Limits) : Prop where
  center : ∀ b, v.bank b → Spec v.row l.center (k.center b)
  endpoint : ∀ j x, v.row x → Spec v.table l.endpoint (k.endpoint j x)
  oracle : ∀ a, v.table a → Spec v.reply l.oracle (k.oracle a)
  feedback : ∀ a, v.reply a → Spec v.row l.feedback (k.feedback a)
  gate : ∀ j a, v.reply a → (k.gate j a).ticks ≤ l.gate
  column : ∀ a, v.reply a → v.col (k.column a)
  pureScan : ∀ x, v.row x → Spec (fun r => v.col r.1) l.pureScan (k.pureScan x)
  repair : ∀ x y, v.row x → v.col y → Spec v.pair l.repair (k.repair x y)
  update : ∀ b x, v.bank b → v.row x → Spec v.bank l.update (k.update b x)

def Outcome.Valid (v : Valid B X Y M A P) : Outcome B P → Prop
  | .stop p => v.pair p
  | .next b => v.bank b

theorem round_bounds (k : Kernels B X Y M A P) (v : Valid B X Y M A P)
    (l : Limits) (h : LocalBounds k v l) (b : B) (hb : v.bank b) :
    (round k b).outcome.Valid v ∧ (round k b).ticks ≤ l.round := by
  let x := k.center b
  have hx : v.row x.value ∧ x.ticks ≤ l.center := h.center _ hb
  let e := k.endpoint false x.value
  have he : v.table e.value ∧ e.ticks ≤ l.endpoint := h.endpoint _ _ hx.1
  let a := k.oracle e.value
  have ha : v.reply a.value ∧ a.ticks ≤ l.oracle := h.oracle _ he.1
  let q := k.feedback a.value
  have hq : v.row q.value ∧ q.ticks ≤ l.feedback := h.feedback _ ha.1
  have hg := h.gate false _ ha.1
  unfold round
  dsimp only
  split
  · obtain ⟨hv,ht⟩ := h.repair _ _ hx.1 (h.column _ ha.1)
    exact ⟨hv, by dsimp only [x,e,a,q] at *; unfold Limits.round; omega⟩
  · let s := k.pureScan q.value
    have hs : v.col s.value.1 ∧ s.ticks ≤ l.pureScan := h.pureScan _ hq.1
    split
    · obtain ⟨hv,ht⟩ := h.repair _ _ hq.1 hs.1
      exact ⟨hv, by dsimp only [x,e,a,q,s] at *; unfold Limits.round; omega⟩
    · let f := k.endpoint true q.value
      have hf : v.table f.value ∧ f.ticks ≤ l.endpoint := h.endpoint _ _ hq.1
      let d := k.oracle f.value
      have hd : v.reply d.value ∧ d.ticks ≤ l.oracle := h.oracle _ hf.1
      have hr := h.gate true _ hd.1
      split
      · obtain ⟨hv,ht⟩ := h.repair _ _ hq.1 (h.column _ hd.1)
        exact ⟨hv, by dsimp only [x,e,a,q,s,f,d] at *; unfold Limits.round; omega⟩
      · obtain ⟨hv,ht⟩ := h.update _ _ hb hq.1
        exact ⟨hv, by dsimp only [x,e,a,q,s,f,d] at *; unfold Limits.round; omega⟩

structure Run (P : Type) where
  result : Option P
  visits : ℕ
  pureScans : ℕ
  references : ℕ
  repairs : ℕ
  updates : ℕ
  ticks : ℕ

/-- The pattern match is performed on the value returned by the single
charged call. An accepted pair prevents evaluation of all later rounds. -/
def loop (k : Kernels B X Y M A P) : ℕ → B → Run P
  | 0, _ => ⟨none,0,0,0,0,0,1⟩
  | left+1, bank =>
    let r := round k bank
    match r.outcome with
    | .stop p => ⟨some p,1,r.route.pureScans,r.route.references,1,0,r.ticks+1⟩
    | .next b =>
      let z := loop k left b
      ⟨z.result,z.visits+1,z.pureScans+r.route.pureScans,
        z.references+r.route.references,z.repairs,z.updates+1,r.ticks+z.ticks+1⟩

def Run.Good (r : Run P) (valid : P → Prop) (fuel perRound : ℕ) : Prop :=
  (∀ p, r.result = some p → valid p) ∧ r.visits ≤ fuel ∧
  r.pureScans ≤ r.visits ∧ r.references ≤ r.pureScans ∧
  r.repairs ≤ 1 ∧ r.repairs+r.updates = r.visits ∧
  r.ticks ≤ 1+r.visits*(perRound+1)

theorem loop_bounds (k : Kernels B X Y M A P) (v : Valid B X Y M A P)
    (l : Limits) (h : LocalBounds k v l) (fuel : ℕ) (b : B) (hb : v.bank b) :
    (loop k fuel b).Good v.pair fuel l.round := by
  induction fuel generalizing b with
  | zero => simp [loop, Run.Good]
  | succ fuel ih =>
    obtain ⟨hv,ht⟩ := round_bounds k v l h b hb
    let r := round k b
    have hp : r.route.pureScans ≤ 1 := by cases r.route <;> decide
    have hr : r.route.references ≤ r.route.pureScans := by cases r.route <;> decide
    change r.outcome.Valid v at hv
    change r.ticks ≤ l.round at ht
    cases ho : r.outcome with
    | stop p =>
      simp only [ho,Outcome.Valid] at hv
      simp only [loop, ← show r = round k b from rfl, ho, Run.Good, one_mul]
      exact ⟨fun _ hp' => (Option.some.inj hp') ▸ hv, by omega, hp, hr,
        by decide, trivial, by omega⟩
    | next y =>
      simp only [ho,Outcome.Valid] at hv
      obtain ⟨hout,hvis,hpure,href,hrep,hbal,htime⟩ := ih y hv
      simp only [loop, ← show r = round k b from rfl, ho, Run.Good, Nat.add_mul, one_mul]
      exact ⟨hout, by omega, by omega, by omega, hrep, by omega, by omega⟩

end Feedback.HostControl

