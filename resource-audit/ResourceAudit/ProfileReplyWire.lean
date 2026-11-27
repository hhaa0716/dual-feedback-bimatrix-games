import ResourceAudit.ScalarReplyBits
import ResourceAudit.RationalOracleLoop

/-! Serialization of the final rational strategy pair. The game fixes the
row and column counts. Each rational coordinate has its own self-delimiting
width header and is written in increasing action order. -/
namespace Feedback.ProfileReplyWire
open RationalOracleLoop EndpointEncoding

def vectorBits {d : ℕ} (x : Fin d → ℚ) : List Bool :=
  (List.ofFn x).flatMap ScalarReplyBits.encode

def encode {m n : ℕ} (xy : Profile m n) : List Bool := vectorBits xy.1 ++ vectorBits xy.2

private theorem vector_succ {n : ℕ} (x : Fin (n+1) → ℚ) :
    vectorBits x = ScalarReplyBits.encode (x 0) ++ vectorBits (fun i => x i.succ) := by
  simp only [vectorBits, List.ofFn_succ, List.flatMap_cons]

private theorem vector_length {d e : ℕ} (x : Fin d → ℚ) (hx : ∀ i, Bits e (x i)) :
    (vectorBits x).length ≤ d*(3*(e+1)+1) := by
  induction d with
  | zero => simp [vectorBits]
  | succ d ih =>
    rw [vector_succ,List.length_append,Nat.succ_mul]
    exact (Nat.add_le_add (ScalarReplyBits.encoded_length (hx 0).canonical)
      (ih (fun i => x i.succ) (fun i => hx i.succ))).trans_eq (Nat.add_comm _ _)

theorem length_bound {m n lim : ℕ} {xy : Profile m n}
    (hx : ∀ i, Bits lim (xy.1 i)) (hy : ∀ j, Bits lim (xy.2 j)) :
    (encode xy).length ≤ (m+n)*(3*(lim+1)+1) := by
  rw [encode,List.length_append,Nat.add_mul]
  exact Nat.add_le_add (vector_length _ hx) (vector_length _ hy)

/-- Parse the required number of fields and return the unconsumed tail. -/
def readVector : (d : ℕ) → List Bool → Option ((Fin d → ℚ) × List Bool)
  | 0, bits => some (Fin.elim0,bits)
  | d+1, bits => do
    let (q,rest) ← ScalarReplyBits.read bits
    let (qs,tail) ← readVector d rest
    pure (Fin.cons q qs,tail)

theorem read_vector_append {d : ℕ} (x : Fin d → ℚ) (tail : List Bool) :
    readVector d (vectorBits x ++ tail) = some (x,tail) := by
  induction d generalizing tail with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → ℚ) = x := funext (fun i => Fin.elim0 i)
    simp [readVector,vectorBits,he]
  | succ n ih =>
    rw [vector_succ,List.append_assoc]
    simp only [readVector,ScalarReplyBits.read_encode_append]
    change (do
      let (qs,rest) ← readVector n (vectorBits (fun i => x i.succ) ++ tail)
      pure (Fin.cons (α := fun _ : Fin (n+1) => ℚ) (x 0) qs,rest)) = some (x,tail)
    rw [ih (fun i => x i.succ) tail]
    change some (Fin.cons (x 0) (Fin.tail x),tail) = some (x,tail)
    rw [Fin.cons_self_tail]

/-- Decode both strategies in their given dimensions, consuming every bit. -/
def decode (m n : ℕ) (bits : List Bool) : Option (Profile m n) := do
  let (x,rest) ← readVector m bits
  let (y,tail) ← readVector n rest
  if tail = [] then some (x,y) else none

@[simp] theorem decode_encode {m n : ℕ} (xy : Profile m n) : decode m n (encode xy) = some xy := by
  have hy := read_vector_append xy.2 []
  rw [List.append_nil] at hy
  simp [decode,encode,read_vector_append,hy]

end Feedback.ProfileReplyWire


