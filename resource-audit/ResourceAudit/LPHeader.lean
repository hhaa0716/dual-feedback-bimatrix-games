import Init

/-! A unary length header, terminated by a false bit. -/

namespace Feedback.DenseLPBits

def header (n : Nat) : List Bool := List.replicate n true ++ [false]

def parseHeader : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => (parseHeader tail).map (fun p => (p.1 + 1, p.2))

@[simp] theorem header_length (n : Nat) : (header n).length = n + 1 := by
  simp [header]

@[simp] theorem parseHeader_header (n : Nat) (tail : List Bool) :
    parseHeader (header n ++ tail) = some (n, tail) := by
  induction n with
  | zero => simp [header, parseHeader]
  | succ n ih =>
    change (parseHeader (header n ++ tail)).map _ = _
    rw [ih]
    rfl

end Feedback.DenseLPBits
