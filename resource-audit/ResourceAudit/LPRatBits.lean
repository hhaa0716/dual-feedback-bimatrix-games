import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! A signed rational field uses one sign bit followed by two
little-endian magnitudes, each occupying exactly b+1 bits. -/
namespace Feedback.DenseLPBits

private def unsignedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => decide (n % 2 = 1) :: unsignedBits w (n/2)

private def readUnsigned : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, s => some (0,s)
  | _+1, [] => none
  | w+1, bit :: s => do
    let (high, tail) ← readUnsigned w s
    return ((if bit then 1 else 0) + 2*high, tail)

private theorem unsigned_length (w n : ℕ) : (unsignedBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [unsignedBits, ih]

private theorem read_unsigned_bits (w n : ℕ) (tail : List Bool) (hn : n < 2^w) :
    readUnsigned w (unsignedBits w n ++ tail) = some (n,tail) := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [pow_succ] at hn
    have hq : n/2 < 2^w := by omega
    simp only [unsignedBits, List.cons_append, readUnsigned, ih _ hq,
      pure, decide_eq_true_eq]
    split <;> simp_all <;> omega

def ratBits (b : ℕ) (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (unsignedBits (b+1) q.num.natAbs ++ unsignedBits (b+1) q.den)

@[simp] theorem ratBits_length (b : ℕ) (q : ℚ) :
    (ratBits b q).length = 2*(b+1)+1 := by
  simp only [ratBits, List.length_cons, List.length_append, unsigned_length]
  omega

/-- Decode one signed rational and leave any following fields untouched. -/
def readRat (b : ℕ) : List Bool → Option (ℚ × List Bool)
  | [] => none
  | negative :: s =>
    match readUnsigned (b+1) s with
    | none => none
    | some (n, rest) =>
      match readUnsigned (b+1) rest with
      | none => none
      | some (d, tail) =>
        if d = 0 then none else
          some (mkRat (if negative then -(n:ℤ) else (n:ℤ)) d, tail)

theorem readRat_ratBits (b : ℕ) (q : ℚ) (tail : List Bool)
    (h : |q.num| ≤ (2:ℤ)^b ∧ q.den ≤ 2^b) :
    readRat b (ratBits b q ++ tail) = some (q,tail) := by
  have hp : (2:ℕ)^b < 2^(b+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos b
    omega
  have hn : q.num.natAbs < 2^(b+1) := by
    apply lt_of_le_of_lt _ hp
    have H : (q.num.natAbs : ℤ) ≤ 2^b := by simpa only [Int.natCast_natAbs] using h.1
    exact_mod_cast H
  have hd := lt_of_le_of_lt h.2 hp
  have hs : (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num := by
    by_cases hq : q.num < 0
    · simp [hq, abs_of_neg hq]
    · simp [hq, abs_of_nonneg (le_of_not_gt hq)]
  simp only [ratBits, List.cons_append, List.append_assoc, readRat, read_unsigned_bits _ _ _ hn,
    read_unsigned_bits _ _ _ hd, hs, Rat.mkRat_self, if_neg q.den_ne_zero]

end Feedback.DenseLPBits

