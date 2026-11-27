import ResourceAudit.DenseLPBits

/-! A game input table stores exactly its rational entries. The surrounding
game header gives the row/column dimensions and the common magnitude exponent. -/
namespace Feedback.GameInputTable
open DenseLPBits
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


/-- Consecutive rows, with no LP right-hand side, objective or table header. -/
def encode {m n : ℕ} (b : ℕ) (R : Fin m → Fin n → ℚ) : List Bool :=
  (matrixRows R).flatMap (fun row => row.flatMap (ratBits b))

theorem size {m n : ℕ} (b : ℕ) (R : Fin m → Fin n → ℚ) :
    (encode b R).length = m*n*(2*(b+1)+1) := by
  let w := 2*(b+1)+1
  have block (xs : List ℚ) : (xs.flatMap (ratBits b)).length = xs.length*w :=
    flatMap_size xs _ w (fun q _ => ratBits_length b q)
  have rows := flatMap_size (matrixRows R) (fun row => row.flatMap (ratBits b)) (n*w) (by
    intro row hrow
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    simpa only [List.length_ofFn] using block (List.ofFn (R i)))
  simpa only [encode, matrixRows, List.length_ofFn, Nat.mul_assoc, w] using rows

def decode (m n b : ℕ) (s : List Bool) : Option (List (List ℚ) × List Bool) :=
  readMany (readMany (readRat b) n) m s

theorem decode_append {m n : ℕ} (b : ℕ) (R : Fin m → Fin n → ℚ) (tail : List Bool)
    (hR : ∀ i j, |(R i j).num| ≤ (2:ℤ)^b ∧ (R i j).den ≤ 2^b) :
    decode m n b (encode b R ++ tail) = some (matrixRows R,tail) := by
  have vec (i : Fin m) (t : List Bool) :
      readMany (readRat b) n ((List.ofFn (R i)).flatMap (ratBits b) ++ t) =
        some (List.ofFn (R i),t) := by
    simpa only [List.length_ofFn] using
      readMany_flatMap (ratBits b) (readRat b) (List.ofFn (R i)) t (by
        intro q hq rest
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
        exact readRat_ratBits b (R i j) rest (hR i j))
  have hlen : (matrixRows R).length = m := by simp [matrixRows]
  simpa only [decode, encode, hlen] using
    readMany_flatMap (fun row : List ℚ => row.flatMap (ratBits b))
      (readMany (readRat b) n) (matrixRows R) tail (by
        intro row hrow rest
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
        exact vec i rest)

#print axioms size
#print axioms decode_append

end Feedback.GameInputTable
