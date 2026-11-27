import ResourceAudit.LPRatBits
import ResourceAudit.LPHeader
import ResourceAudit.MatrixWidth

/-! Canonical binary replies for scalar exact LP values. A unary header
sets the common exponent for the two binary magnitudes. A reply contains
one rational field and ends immediately after the denominator. -/
namespace Feedback.ScalarReplyBits

open DenseLPBits

def width (q : ℚ) : ℕ := Nat.clog 2 (max q.num.natAbs q.den)

theorem width_le_iff (q : ℚ) (b : ℕ) :
    width q ≤ b ↔ BasicSaddle.Fits b q := by
  simpa [MatrixWidth.width, width] using
    (MatrixWidth.width_le_iff (fun _ : Unit => fun _ : Unit => q) b)

theorem fits (q : ℚ) : BasicSaddle.Fits (width q) q :=
  (width_le_iff q _).mp le_rfl

def encode (q : ℚ) : List Bool := header (width q) ++ ratBits (width q) q

def read (s : List Bool) : Option (ℚ × List Bool) := do
  let (b,rest) ← parseHeader s
  readRat b rest

theorem read_encode_append (q : ℚ) (tail : List Bool) :
    read (encode q ++ tail) = some (q,tail) := by
  unfold read encode
  rw [List.append_assoc, parseHeader_header]
  exact readRat_ratBits _ _ tail (fits q)

theorem read_encode (q : ℚ) : read (encode q) = some (q,[]) := by
  simpa only [List.append_nil] using read_encode_append q []

/-- Check the exact field boundary and canonical representation, so every
accepted packet obeys the measured reply length of its decoded value. -/
def decode (s : List Bool) : Option ℚ :=
  match read s with
  | some (q,[]) => if s = encode q then some q else none
  | _ => none

@[simp] theorem decode_encode (q : ℚ) : decode (encode q) = some q := by
  simp [decode, read_encode]

theorem decode_eq_some_iff (s : List Bool) (q : ℚ) :
    decode s = some q ↔ s = encode q := by
  constructor
  · intro hs
    cases h : read s with
    | none => simp [decode,h] at hs
    | some p =>
      rcases p with ⟨r,tail⟩
      cases tail with
      | nil =>
        by_cases he : s = encode r
        · have eq : r = q := by simpa only [decode, h, if_pos he, Option.some.injEq] using hs
          exact eq ▸ he
        · simp [decode,h,he] at hs
      | cons x xs => simp [decode,h] at hs
  · rintro rfl
    exact decode_encode q

theorem decode_exhausts {s : List Bool} {q : ℚ} (h : decode s = some q) :
    read s = some (q,[]) := by
  rw [(decode_eq_some_iff s q).mp h, read_encode]

theorem encoded_length_eq (q : ℚ) : (encode q).length = 3*(width q+1)+1 := by
  simp only [encode, List.length_append, header_length, ratBits_length]
  omega

theorem encoded_length {q : ℚ} {b : ℕ} (hq : BasicSaddle.Fits b q) :
    (encode q).length ≤ 3*(b+1)+1 := by
  rw [encoded_length_eq]
  have h := (width_le_iff q b).mpr hq
  omega

theorem accepted_length {s : List Bool} {q : ℚ} {b : ℕ}
    (h : decode s = some q) (hq : BasicSaddle.Fits b q) :
    s.length ≤ 3*(b+1)+1 := by
  rw [(decode_eq_some_iff s q).mp h]
  exact encoded_length hq

#print axioms decode_eq_some_iff
#print axioms accepted_length

end Feedback.ScalarReplyBits

