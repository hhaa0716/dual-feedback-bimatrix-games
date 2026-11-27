import Feedback.Cube.JetExpr

/-! Straight-line evaluation with common subexpressions. Each instruction
appends one register. References use absolute zero-based indices; a missing
operand, a rejected division, or a square root in jet mode yields no value.
The numerical interpreters agree exactly with evaluation of the expanded
expression, so expansion only needs to be checked once per static program. -/

namespace Feedback.Cube.DAG

inductive Unary where
  | neg | square | sqrt | positive
  deriving DecidableEq, Repr

inductive Binary where
  | add | sub | mul | div | minimum | maximum
  deriving DecidableEq, Repr

inductive Instr where
  | var (coord : Fin 3)
  | const (numerator denominator : ℤ)
  | unary (op : Unary) (source : ℕ)
  | binary (op : Binary) (left right : ℕ)
  deriving DecidableEq, Repr

private structure Machine (α : Type) where
  var : Fin 3 → Option α
  const : ℤ → ℤ → Option α
  unary : Unary → Option α → Option α
  binary : Binary → Option α → Option α → Option α

private def read (xs : Array (Option α)) (i : ℕ) : Option α := xs[i]?.join

private def next (m : Machine α) (xs : Array (Option α)) : Instr → Option α
  | .var i => m.var i
  | .const a b => m.const a b
  | .unary op i => m.unary op (read xs i)
  | .binary op i j => m.binary op (read xs i) (read xs j)

private def exec (m : Machine α) : List Instr → Array (Option α) → Array (Option α)
  | [], regs => regs
  | i :: rest, regs => exec m rest (regs.push (next m regs i))

private def output (m : Machine α) (code : List Instr) (result : ℕ) : Option α :=
  read (exec m code #[]) result

private def lift₂ (f : α → α → α) (a b : Option α) : Option α := do
  return f (← a) (← b)

private def syntaxMachine : Machine (Expr (Fin 3)) where
  var i := some (.var i)
  const a b := some (.const a b)
  unary
    | .neg => Option.map .neg
    | .square => Option.map .square
    | .sqrt => Option.map .sqrt
    | .positive => Option.map .positive
  binary
    | .add => lift₂ .add
    | .sub => lift₂ .sub
    | .mul => lift₂ .mul
    | .div => lift₂ .div
    | .minimum => lift₂ .minimum
    | .maximum => lift₂ .maximum

private def intervalMachine (env : Fin 3 → Interval) : Machine Interval where
  var i := some (env i)
  const a b := if 0 < b then some (Interval.literal a b) else none
  unary
    | .neg => Option.map Interval.neg
    | .square => Option.map Interval.square
    | .sqrt => Option.map Interval.sqrt
    | .positive => Option.map Interval.positive
  binary
    | .add => lift₂ Interval.add
    | .sub => lift₂ Interval.sub
    | .mul => lift₂ Interval.mul
    | .div => fun a b => do
      let x ← a
      let y ← b
      if 0 < y.lo then return x.div y else none
    | .minimum => lift₂ Interval.minimum
    | .maximum => lift₂ Interval.maximum

private def jetMachine (env : Fin 3 → Jet) : Machine Jet where
  var i := some (env i)
  const a b := if 0 < b then some (Jet.constant (Interval.literal a b)) else none
  unary
    | .neg => Option.map Expr.negJet
    | .square => Option.map Jet.sq
    | .sqrt => fun _ => none
    | .positive => Option.map Jet.pos
  binary
    | .add => lift₂ Jet.add
    | .sub => lift₂ Jet.sub
    | .mul => lift₂ Jet.mul
    | .div => fun a b => do
      let x ← a
      let y ← b
      if 0 < y.v.lo then return x.div y else none
    | .minimum => lift₂ Jet.minimum
    | .maximum => lift₂ Expr.maxJet

def expand := output syntaxMachine
def interval (env : Fin 3 → Interval) := output (intervalMachine env)
def jet (env : Fin 3 → Jet) := output (jetMachine env)

private structure Mirrors (m : Machine α) (E : Expr (Fin 3) → Option α) : Prop where
  var : ∀ i, (syntaxMachine.var i).bind E = m.var i
  const : ∀ a b, (syntaxMachine.const a b).bind E = m.const a b
  unary : ∀ op x, (syntaxMachine.unary op x).bind E = m.unary op (x.bind E)
  binary : ∀ op x y, (syntaxMachine.binary op x y).bind E = m.binary op (x.bind E) (y.bind E)

private theorem interval_mirrors (env : Fin 3 → Interval) :
    Mirrors (intervalMachine env) (Expr.enclose env) := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro op x
    cases x <;> cases op <;> rfl
  · intro op x y
    cases x with
    | none => cases op <;> rfl
    | some e =>
      cases y with
      | none =>
        cases h : e.enclose env <;> cases op <;>
          simp [syntaxMachine, intervalMachine, lift₂, h]
      | some e' => cases op <;> rfl

private theorem jet_mirrors (env : Fin 3 → Jet) :
    Mirrors (jetMachine env) (Expr.encloseJet env) := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro op x
    cases x <;> cases op <;> rfl
  · intro op x y
    cases x with
    | none => cases op <;> rfl
    | some e =>
      cases y with
      | none =>
        cases h : e.encloseJet env <;> cases op <;>
          simp [syntaxMachine, jetMachine, lift₂, h]
      | some e' => cases op <;> rfl

private def MatchRegs (E : Expr (Fin 3) → Option α)
    (sx : Array (Option (Expr (Fin 3)))) (sy : Array (Option α)) : Prop :=
  sx.size = sy.size ∧ ∀ i, (read sx i).bind E = read sy i

private theorem next_mirrors {m : Machine α} {E : Expr (Fin 3) → Option α}
    (hm : Mirrors m E) {sx sy} (hs : MatchRegs E sx sy) (i : Instr) :
    (next syntaxMachine sx i).bind E = next m sy i := by
  cases i with
  | var j => exact hm.var j
  | const a b => exact hm.const a b
  | unary op j => rw [next, next, hm.unary, hs.2]
  | binary op j k => rw [next, next, hm.binary, hs.2, hs.2]

private theorem push_mirrors {E : Expr (Fin 3) → Option α} {sx sy a b}
    (hs : MatchRegs E sx sy) (ha : a.bind E = b) :
    MatchRegs E (sx.push a) (sy.push b) := by
  refine ⟨by simp [hs.1], ?_⟩
  intro i
  by_cases hi : i = sx.size
  · have hj : i = sy.size := hi.trans hs.1
    simpa only [read, Array.getElem?_push, if_pos hi, if_pos hj, Option.join_some] using ha
  · have hj : i ≠ sy.size := fun h => hi (h.trans hs.1.symm)
    simpa only [read, Array.getElem?_push, if_neg hi, if_neg hj] using hs.2 i

private theorem exec_mirrors {m : Machine α} {E : Expr (Fin 3) → Option α}
    (hm : Mirrors m E) (code : List Instr) {sx sy} (hs : MatchRegs E sx sy) :
    MatchRegs E (exec syntaxMachine code sx) (exec m code sy) := by
  induction code generalizing sx sy with
  | nil => exact hs
  | cons i is ih => exact ih (push_mirrors hs (next_mirrors hm hs i))

private theorem output_mirrors {m : Machine α} {E : Expr (Fin 3) → Option α}
    (hm : Mirrors m E) (code : List Instr) (i : ℕ) :
    (expand code i).bind E = output m code i := by
  have h0 : MatchRegs E #[] #[] := ⟨rfl, fun j => by simp [read]⟩
  exact (exec_mirrors hm code h0).2 i

theorem interval_eq_expansion (env : Fin 3 → Interval) (code : List Instr) (i : ℕ)
    {e : Expr (Fin 3)} (static : expand code i = some e) :
    interval env code i = Expr.enclose env e := by
  have h := output_mirrors (interval_mirrors env) code i
  rw [static] at h
  exact h.symm

theorem jet_eq_expansion (env : Fin 3 → Jet) (code : List Instr) (i : ℕ)
    {e : Expr (Fin 3)} (static : expand code i = some e) :
    jet env code i = Expr.encloseJet env e := by
  have h := output_mirrors (jet_mirrors env) code i
  rw [static] at h
  exact h.symm

theorem interval_sound (env : Fin 3 → Interval) (ρ : Fin 3 → ℝ)
    (hp : ∀ i, (env i).Contains (ρ i)) (code : List Instr) (i : ℕ) (e : Expr (Fin 3))
    (static : expand code i = some e) (r : Interval) (num : interval env code i = some r) :
    r.Contains (e.real ρ) := by
  rw [interval_eq_expansion env code i static] at num
  exact Expr.enclose_sound hp num

/-- One symbolic row, resolved against a claimed table of mathematical syntax.
The cutoff makes forward references produce exactly the interpreter's failure. -/
def row (table : ℕ → Option (Expr (Fin 3))) (pc : ℕ) (i : Instr) : Option (Expr (Fin 3)) :=
  let get := fun j => if j < pc then table j else none
  match i with
  | .var j => syntaxMachine.var j
  | .const a b => syntaxMachine.const a b
  | .unary op j => syntaxMachine.unary op (get j)
  | .binary op j k => syntaxMachine.binary op (get j) (get k)

def Rows (table : ℕ → Option (Expr (Fin 3))) : ℕ → List Instr → Prop
  | _, [] => True
  | pc, i :: rest => row table pc i = table pc ∧ Rows table (pc + 1) rest

theorem rows_append (t : ℕ → Option (Expr (Fin 3))) (pc : ℕ) (a b : List Instr) :
    Rows t pc a → Rows t (pc+a.length) b → Rows t pc (a++b) := by
  induction a generalizing pc with
  | nil => simp
  | cons op rest ih =>
    intro h ht
    exact ⟨h.1, ih _ h.2 (by convert ht using 1; simp [Nat.add_comm, Nat.add_left_comm])⟩

private theorem rows_exec (t : ℕ → Option (Expr (Fin 3))) (code : List Instr)
    (regs : Array (Option (Expr (Fin 3))))
    (h : ∀ i, read regs i = if i < regs.size then t i else none)
    (hr : Rows t regs.size code) (i : ℕ) :
    read (exec syntaxMachine code regs) i = if i < regs.size+code.length then t i else none := by
  induction code generalizing regs with
  | nil => simpa only [exec, List.length_nil, Nat.add_zero] using h i
  | cons op rest ih =>
    have he : next syntaxMachine regs op = t regs.size := by
      rw [← hr.1]
      cases op <;> simp only [next, row, h]
    have hr' : Rows t (regs.push (next syntaxMachine regs op)).size rest := by
      simpa only [Array.size_push] using hr.2
    have hs (j : ℕ) : read (regs.push (next syntaxMachine regs op)) j =
        if j < (regs.push (next syntaxMachine regs op)).size then t j else none := by
      by_cases hj : j = regs.size
      · subst j
        simpa only [read, Array.getElem?_push_size, Option.join_some, Array.size_push,
          Nat.lt_succ_self, if_true] using he
      · have heq : (j < regs.size + 1) = (j < regs.size) := propext (by omega)
        simpa only [read, Array.getElem?_push, if_neg hj, Array.size_push, heq] using h j
    have result := ih _ hs hr'
    simpa only [exec, Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using result

theorem expand_of_rows (t : ℕ → Option (Expr (Fin 3))) (code : List Instr) (i : ℕ)
    (rows : Rows t 0 code) (hi : i < code.length) :
    expand code i = t i := by
  have h := rows_exec t code #[] (fun j => by simp [read]) rows i
  change read (exec syntaxMachine code #[]) i = t i
  simpa only [Array.size_empty, Nat.zero_add, if_pos hi] using h

theorem rows_congr (s t : ℕ → Option (Expr (Fin 3))) (pc : ℕ) (code : List Instr)
    (hs : Rows s pc code) (h : ∀ j < pc+code.length, s j = t j) : Rows t pc code := by
  induction code generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    have hb : pc < pc+(op :: rest).length := by simp
    have hr : row s pc op = row t pc op := by
      have hf : (fun j => if j < pc then s j else none) = (fun j => if j < pc then t j else none) := by
        funext j
        by_cases hj : j < pc
        · simp only [if_pos hj, h j (hj.trans hb)]
        · simp only [if_neg hj]
      cases op with
      | var | const => rfl
      | unary op j => exact congrArg (syntaxMachine.unary op) (congrFun hf j)
      | binary op j k => exact congrArg₂ (syntaxMachine.binary op) (congrFun hf j) (congrFun hf k)
    refine ⟨hr.symm.trans (hs.1.trans (h pc hb)), ih _ hs.2 ?_⟩
    intro j hj
    exact h j (by simp only [List.length_cons]; omega)

end Feedback.Cube.DAG
