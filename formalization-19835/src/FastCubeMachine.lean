import Init.Data.Nat.Sqrt.Basic
import Init.Data.Int.Bitwise.Lemmas
import Init.Data.Int.DivMod.Lemmas

namespace FastCubeMachine
namespace Radical
def rootDown (a : Int) : Int := ((a * 2 ^ 40).toNat.sqrt : Nat)

/-- Upper endpoint; the increment is taken exactly for positive non-squares. -/
def rootUp (a : Int) : Int :=
  if rootDown a ^ 2 < a * 2 ^ 40 then rootDown a + 1 else rootDown a

end Radical

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Interval

def scale : Int := 1099511627776

def literal (a b : Int) : Interval :=
  ⟨(a * scale) / b, -((-(a * scale)) / b)⟩

def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def sub (a b : Interval) : Interval := add a (neg b)
def minimum (a b : Interval) : Interval := ⟨min a.lo b.lo, min a.hi b.hi⟩
def maximum (a b : Interval) : Interval := ⟨max a.lo b.lo, max a.hi b.hi⟩
def positive (a : Interval) : Interval := maximum ⟨0, 0⟩ a
def hull (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Enclose a single product between exact grid points. -/
def cornerProduct (a b : Int) : Interval :=
  ⟨(a * b) / scale, -((-(a * b)) / scale)⟩

/-- Enclose outputs at the four pairs of endpoints. -/
def corners (f : Int → Int → Interval) (a b : Interval) : Interval :=
  hull (hull (f a.lo b.lo) (f a.lo b.hi)) (hull (f a.hi b.lo) (f a.hi b.hi))

def mul := corners cornerProduct
def div := corners literal

/-- Exact branchwise interval extension of a square including sign changes. -/
def square (a : Interval) : Interval :=
  let p := cornerProduct a.lo a.lo
  let q := cornerProduct a.hi a.hi
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min p.lo q.lo, max p.hi q.hi⟩

def sqrt (a : Interval) : Interval := ⟨Radical.rootDown a.lo, Radical.rootUp a.hi⟩




/-- Round the extremal full-precision products just once in each direction.
The formula also covers reversed intervals, as does the four-corner definition. -/
def mulRounded (a b : Interval) : Interval :=
  let ll := a.lo * b.lo
  let lh := a.lo * b.hi
  let hl := a.hi * b.lo
  let hh := a.hi * b.hi
  let low := min (min ll lh) (min hl hh)
  let high := max (max ll lh) (max hl hh)
  ⟨low >>> 40, -((-high) >>> 40)⟩

private theorem min_floor (p q : Int) :
    min (p / scale) (q / scale) = min p q / scale := by
  rcases Int.le_total p q with h | h
  · rw [Int.min_eq_left h, Int.min_eq_left (Int.ediv_le_ediv (by decide : 0 < scale) h)]
  · rw [Int.min_eq_right h, Int.min_eq_right (Int.ediv_le_ediv (by decide : 0 < scale) h)]

private theorem max_ceil (p q : Int) :
    max (-((-p) / scale)) (-((-q) / scale)) = -((-(max p q)) / scale) := by
  rcases Int.le_total p q with h | h
  · rw [Int.max_eq_right h, Int.max_eq_right
      (Int.neg_le_neg (Int.ediv_le_ediv (by decide : 0 < scale) (Int.neg_le_neg h)))]
  · rw [Int.max_eq_left h, Int.max_eq_left
      (Int.neg_le_neg (Int.ediv_le_ediv (by decide : 0 < scale) (Int.neg_le_neg h)))]

/-- Lower and upper grid endpoints agree separately on every integer input. -/
theorem mul_eq_rounded : @mul = @mulRounded := by
  funext a b
  simp only [mul, corners, hull, cornerProduct, mulRounded, Int.shiftRight_eq_div_pow,
    min_floor, max_ceil] <;> rfl

/-- The sign crossing already determines the lower endpoint of the square. -/
def squareRounded (a : Interval) : Interval :=
  let p := a.lo * a.lo
  let q := a.hi * a.hi
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else (min p q) >>> 40, -((-(max p q)) >>> 40)⟩

theorem square_eq_rounded : @square = @squareRounded := by
  funext a
  simp only [square, squareRounded, cornerProduct, Int.shiftRight_eq_div_pow, min_floor, max_ceil] <;> rfl

/-- Exact zero and singleton intervals occur throughout jet coordinates.
Both branches reduce to the same corner extrema. -/
def mulSparse (a b : Interval) : Interval :=
  if a.lo = a.hi then
    if a.hi = 0 then ⟨0, 0⟩ else
      let x := a.hi * b.lo
      let y := a.hi * b.hi
      ⟨(min x y) >>> 40, -((-(max x y)) >>> 40)⟩
  else if b.lo = b.hi then
    if b.hi = 0 then ⟨0, 0⟩ else
      let x := a.lo * b.hi
      let y := a.hi * b.hi
      ⟨(min x y) >>> 40, -((-(max x y)) >>> 40)⟩
  else mulRounded a b

theorem mul_eq_sparse : @mul = @mulSparse := by
  rw [mul_eq_rounded]
  funext a b
  by_cases ha : a.lo = a.hi
  · by_cases hz : a.hi = 0 <;>
      simp [mulSparse, mulRounded, ha, hz, Int.min_self, Int.max_self]
  · by_cases hb : b.lo = b.hi
    · by_cases hz : b.hi = 0 <;>
        simp [mulSparse, mulRounded, ha, hb, hz, Int.min_self, Int.max_self]
    · simp [mulSparse, ha, hb]

attribute [csimp] square_eq_rounded mul_eq_sparse



/-- Smallest downward quotient over a positive denominator interval. -/
def quotientLower (x lo hi : Int) : Int :=
  if x = 0 then 0 else x / (if 0 ≤ x then hi else lo)

private theorem min_quotients (x : Int) {lo hi : Int} (hp : 0 < lo) (hh : lo ≤ hi) :
    min (x / lo) (x / hi) = quotientLower x lo hi := by
  have hhp := Int.lt_of_lt_of_le hp hh
  unfold quotientLower
  by_cases hz : x = 0
  · simp [hz]
  · rw [if_neg hz]
    by_cases hx : 0 ≤ x
    · rw [if_pos hx]
      apply Int.min_eq_right
      apply (Int.le_ediv_iff_mul_le hp).2
      have hq : 0 ≤ x / hi := Int.ediv_nonneg hx (Int.le_of_lt hhp)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hh hq) (Int.ediv_mul_le _ (Int.ne_of_gt hhp))
    · rw [if_neg hx]
      apply Int.min_eq_left
      apply (Int.le_ediv_iff_mul_le hhp).2
      have hq : x / lo ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) hp
      exact Int.le_trans (Int.mul_le_mul_of_nonpos_left hq hh) (Int.ediv_mul_le _ (Int.ne_of_gt hp))

/-- Two directed divisions suffice when intervals are ordered and the denominator is positive. -/
def divFast (a b : Interval) : Interval :=
  if a.lo ≤ a.hi ∧ 0 < b.lo ∧ b.lo ≤ b.hi then
    ⟨quotientLower (a.lo * scale) b.lo b.hi,
      -quotientLower (-(a.hi * scale)) b.lo b.hi⟩
  else corners literal a b

@[csimp] theorem div_eq_divFast : @div = @divFast := by
  funext a b
  unfold divFast div
  split
  next h =>
    obtain ⟨ha,hb,hab⟩ := h
    have hh := Int.lt_of_lt_of_le hb hab
    have hn : a.lo * scale ≤ a.hi * scale := Int.mul_le_mul_of_nonneg_right ha (by decide)
    let l := a.lo * scale
    let u := a.hi * scale
    have h0 : l / b.lo ≤ u / b.lo := Int.ediv_le_ediv hb hn
    have h1 : l / b.hi ≤ u / b.hi := Int.ediv_le_ediv hh hn
    have h2 : (-u) / b.lo ≤ (-l) / b.lo := Int.ediv_le_ediv hb (Int.neg_le_neg hn)
    have h3 : (-u) / b.hi ≤ (-l) / b.hi := Int.ediv_le_ediv hh (Int.neg_le_neg hn)
    have hlow : min (min (l/b.lo) (l/b.hi)) (min (u/b.lo) (u/b.hi)) = min (l/b.lo) (l/b.hi) := by omega
    have hhigh : min (min ((-l)/b.lo) ((-l)/b.hi)) (min ((-u)/b.lo) ((-u)/b.hi)) = min ((-u)/b.lo) ((-u)/b.hi) := by omega
    change Interval.mk _ _ = _
    congr 1
    · exact hlow.trans (min_quotients l hb hab)
    · change max (max (-((-l)/b.lo)) (-((-l)/b.hi))) (max (-((-u)/b.lo)) (-((-u)/b.hi))) = _
      simp only [Int.neg_max_neg]
      rw [hhigh, min_quotients (-u) hb hab]
  next => rfl


end Interval
/-- The three secant components are stored as interval values.
Thus a DAG register computes each coordinate once, including when it is shared. -/
structure Jet where
  v : Interval
  dz : Interval
  du : Interval
  dv : Interval
  deriving DecidableEq, Repr

namespace Jet

def constant (v : Interval) : Jet := ⟨v, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩
def add (x y : Jet) : Jet :=
  ⟨x.v.add y.v, (x.dz).add (y.dz), (x.du).add (y.du), (x.dv).add (y.dv)⟩
def sub (x y : Jet) : Jet :=
  ⟨x.v.sub y.v, (x.dz).sub (y.dz), (x.du).sub (y.du), (x.dv).sub (y.dv)⟩
def mul (x y : Jet) : Jet :=
  ⟨x.v.mul y.v, ((x.dz).mul y.v).add (x.v.mul (y.dz)), ((x.du).mul y.v).add (x.v.mul (y.du)), ((x.dv).mul y.v).add (x.v.mul (y.dv))⟩
def div (x y : Jet) : Jet :=
  let v := x.v.div y.v
  ⟨v, ((x.dz).sub (v.mul (y.dz))).div y.v, ((x.du).sub (v.mul (y.du))).div y.v, ((x.dv).sub (v.mul (y.dv))).div y.v⟩
def sq (x : Jet) : Jet :=
  let factor := (Interval.literal 2 1).mul x.v
  ⟨x.v.square, factor.mul (x.dz), factor.mul (x.du), factor.mul (x.dv)⟩
def minimum (x y : Jet) : Jet :=
  if x.v.hi ≤ y.v.lo then x else if y.v.hi ≤ x.v.lo then y else
    ⟨x.v.minimum y.v, x.dz.hull y.dz, x.du.hull y.du, x.dv.hull y.dv⟩

def pos (x : Jet) : Jet :=
  if 0 ≤ x.v.lo then x else if x.v.hi ≤ 0 then constant ⟨0,0⟩ else
    let zero : Interval := ⟨0,0⟩
    ⟨x.v.positive, zero.hull x.dz, zero.hull x.du, zero.hull x.dv⟩

def neg (x : Jet) : Jet := (constant ⟨0,0⟩).sub x
def maximum (x y : Jet) : Jet := neg ((neg x).minimum (neg y))

end Jet

inductive Unary where
  | neg | square | sqrt | positive
  deriving DecidableEq, Repr

inductive Binary where
  | add | sub | mul | div | minimum | maximum
  deriving DecidableEq, Repr

inductive Instr where
  | var (coord : Fin 3)
  | const (numerator denominator : Int)
  | unary (op : Unary) (source : Nat)
  | binary (op : Binary) (left right : Nat)
  deriving DecidableEq, Repr

structure Machine (α : Type) where
  var : Fin 3 → Option α
  const : Int → Int → Option α
  unary : Unary → Option α → Option α
  binary : Binary → Option α → Option α → Option α

@[inline] def read (xs : Array (Option α)) (i : Nat) : Option α := xs[i]?.join

@[inline] def next (m : Machine α) (xs : Array (Option α)) : Instr → Option α
  | .var i => m.var i
  | .const a b => m.const a b
  | .unary op i => m.unary op (read xs i)
  | .binary op i j => m.binary op (read xs i) (read xs j)

@[specialize m] def exec (m : Machine α) : List Instr → Array (Option α) → Array (Option α)
  | [], regs => regs
  | i :: rest, regs => exec m rest (regs.push (next m regs i))

@[inline] def output (m : Machine α) (code : List Instr) (result : Nat) : Option α :=
  read (exec m code #[]) result

@[inline] def lift₂ (f : α → α → α) (a b : Option α) : Option α := do
  return f (← a) (← b)

@[inline] def intervalMachine (env : Fin 3 → Interval) : Machine Interval where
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

@[inline] def jetMachine (env : Fin 3 → Jet) : Machine Jet where
  var i := some (env i)
  const a b := if 0 < b then some (Jet.constant (Interval.literal a b)) else none
  unary
    | .neg => Option.map Jet.neg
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
    | .maximum => lift₂ Jet.maximum

def interval (env : Fin 3 → Interval) := output (intervalMachine env)
def jet (env : Fin 3 → Jet) := output (jetMachine env)

/-- Specialize the loop at a fixed interpretation so every arithmetic operation
in a register update is a direct call in native code. -/
def execInterval (env : Fin 3 → Interval) : List Instr → Array (Option Interval) → Array (Option Interval)
  | [], xs => xs
  | op :: tail, xs => execInterval env tail (xs.push (next (intervalMachine env) xs op))

def execJet (env : Fin 3 → Jet) : List Instr → Array (Option Jet) → Array (Option Jet)
  | [], xs => xs
  | op :: tail, xs => execJet env tail (xs.push (next (jetMachine env) xs op))

def directInterval (env : Fin 3 → Interval) (code : List Instr) (result : Nat) : Option Interval :=
  read (execInterval env code #[]) result

def directJet (env : Fin 3 → Jet) (code : List Instr) (result : Nat) : Option Jet :=
  read (execJet env code #[]) result

theorem execInterval_eq (env : Fin 3 → Interval) (code : List Instr) (xs) :
    exec (intervalMachine env) code xs = execInterval env code xs := by
  induction code generalizing xs with
  | nil => rfl
  | cons i tail ih => exact ih _

theorem execJet_eq (env : Fin 3 → Jet) (code : List Instr) (xs) :
    exec (jetMachine env) code xs = execJet env code xs := by
  induction code generalizing xs with
  | nil => rfl
  | cons i tail ih => exact ih _

@[csimp] theorem directInterval_eq : @interval = @directInterval := by
  funext env code result
  simp only [interval, output, execInterval_eq, directInterval]

@[csimp] theorem directJet_eq : @jet = @directJet := by
  funext env code result
  simp only [jet, output, execJet_eq, directJet]


end FastCubeMachine
