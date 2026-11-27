import ResourceAudit.LPHeader
import ResourceAudit.LPRatBits
import Mathlib.Data.List.OfFn

/-! Dense, self-delimiting LP queries. The first three unary headers specify
row count, column count, and a common binary exponent; then come the matrix
in row order, the right-hand side, and the linear objective. A rational
field has one sign bit and two (b+1)-bit unsigned magnitudes. -/
namespace Feedback.DenseLPBits

private def readMany {α : Type*} (readOne : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, s => some ([],s)
  | n+1, s => do
      let (a,s') ← readOne s
      let (as,s'') ← readMany readOne n s'
      return (a::as,s'')

private theorem readMany_flatMap {α : Type*} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool)) (xs : List α) (tail : List Bool)
    (h : ∀ x ∈ xs, ∀ t, dec (enc x ++ t) = some (x,t)) :
    readMany dec xs.length (xs.flatMap enc ++ tail) = some (xs,tail) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := h x (by simp) (xs.flatMap enc ++ tail)
    have h₂ := ih tail (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [readMany, List.append_assoc, h₁,h₂]

private theorem flatMap_size {α : Type*} (xs : List α) (enc : α → List Bool)
    (w : ℕ) (h : ∀ x ∈ xs, (enc x).length = w) :
    (xs.flatMap enc).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [h₁,h₂,Nat.succ_mul,Nat.add_comm]

def matrixRows {r d : ℕ} (A : Fin r → Fin d → ℚ) : List (List ℚ) :=
  List.ofFn fun i => List.ofFn (A i)

def wire {r d : ℕ} (b : ℕ) (A : Fin r → Fin d → ℚ)
    (rhs : Fin r → ℚ) (obj : Fin d → ℚ) : List Bool :=
  header r ++ header d ++ header b ++
    (matrixRows A).flatMap (fun row => row.flatMap (ratBits b)) ++
    (List.ofFn rhs).flatMap (ratBits b) ++ (List.ofFn obj).flatMap (ratBits b)

theorem wire_length {r d : ℕ} (b : ℕ) (A : Fin r → Fin d → ℚ)
    (rhs : Fin r → ℚ) (obj : Fin d → ℚ) :
    (wire b A rhs obj).length =
      (r+1)+(d+1)+(b+1)+(r*d+r+d)*(2*(b+1)+1) := by
  let w := 2*(b+1)+1
  have block (xs : List ℚ) : (xs.flatMap (ratBits b)).length = xs.length*w :=
    flatMap_size xs _ w (fun q _ => ratBits_length b q)
  have rows := flatMap_size (matrixRows A) (fun row => row.flatMap (ratBits b)) (d*w) (by
    intro row hrow
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    simpa only [List.length_ofFn] using block (List.ofFn (A i)))
  simp only [wire,List.length_append,header_length,rows,block]
  simp only [matrixRows,List.length_ofFn]
  dsimp [w]
  ring

structure QueryData where
  rows : ℕ
  columns : ℕ
  exponent : ℕ
  matrix : List (List ℚ)
  rhs : List ℚ
  objective : List ℚ
deriving DecidableEq

def queryData {r d : ℕ} (b : ℕ) (A : Fin r → Fin d → ℚ)
    (rhs : Fin r → ℚ) (obj : Fin d → ℚ) : QueryData :=
  ⟨r,d,b,matrixRows A,List.ofFn rhs,List.ofFn obj⟩

/-- Read one complete query, retaining any following stream. -/
def readQuery (s : List Bool) : Option (QueryData × List Bool) := do
  let (r,s) ← parseHeader s
  let (d,s) ← parseHeader s
  let (b,s) ← parseHeader s
  let (A,s) ← readMany (readMany (readRat b) d) r s
  let (rhs,s) ← readMany (readRat b) r s
  let (obj,s) ← readMany (readRat b) d s
  return (⟨r,d,b,A,rhs,obj⟩,s)

theorem readQuery_append {r d : ℕ} (b : ℕ) (A : Fin r → Fin d → ℚ)
    (rhs : Fin r → ℚ) (obj : Fin d → ℚ) (tail : List Bool)
    (hA : ∀ i j, |(A i j).num| ≤ (2:ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(rhs i).num| ≤ (2:ℤ)^b ∧ (rhs i).den ≤ 2^b)
    (ho : ∀ j, |(obj j).num| ≤ (2:ℤ)^b ∧ (obj j).den ≤ 2^b) :
    readQuery (wire b A rhs obj ++ tail) = some (queryData b A rhs obj,tail) := by
  have vec {n : ℕ} (f : Fin n → ℚ) (t : List Bool)
      (hh : ∀ i, |(f i).num| ≤ (2:ℤ)^b ∧ (f i).den ≤ 2^b) :
      readMany (readRat b) n ((List.ofFn f).flatMap (ratBits b) ++ t) =
        some (List.ofFn f,t) := by
    simpa only [List.length_ofFn] using
      readMany_flatMap (ratBits b) (readRat b) (List.ofFn f) t (by
        intro q hq rest
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
        exact readRat_ratBits b (f i) rest (hh i))
  have mat (t : List Bool) :
      readMany (readMany (readRat b) d) r
        ((matrixRows A).flatMap (fun row => row.flatMap (ratBits b)) ++ t) =
        some (matrixRows A,t) := by
    have hlen : (matrixRows A).length = r := by simp [matrixRows]
    simpa only [hlen] using
      readMany_flatMap (fun row : List ℚ => row.flatMap (ratBits b))
        (readMany (readRat b) d) (matrixRows A) t (by
          intro row hrow rest
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
          exact vec (A i) rest (hA i))
  have rr (s : List Bool) := vec rhs s hr
  have ro (s : List Bool) := vec obj s ho
  simp [wire,readQuery,queryData,List.append_assoc,mat,rr,ro]

theorem readQuery_wire {r d : ℕ} (b : ℕ) (A : Fin r → Fin d → ℚ)
    (rhs : Fin r → ℚ) (obj : Fin d → ℚ)
    (hA : ∀ i j, |(A i j).num| ≤ (2:ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(rhs i).num| ≤ (2:ℤ)^b ∧ (rhs i).den ≤ 2^b)
    (ho : ∀ j, |(obj j).num| ≤ (2:ℤ)^b ∧ (obj j).den ≤ 2^b) :
    readQuery (wire b A rhs obj) = some (queryData b A rhs obj,[]) := by
  simpa only [List.append_nil] using readQuery_append b A rhs obj [] hA hr ho

#print axioms wire_length
#print axioms readQuery_wire

end Feedback.DenseLPBits


