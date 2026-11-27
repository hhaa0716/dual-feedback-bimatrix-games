import ResourceAudit.GameInputSize
import ResourceAudit.ProfileReplyWire
import ResourceAudit.ScalarBinaryClient
import ResourceAudit.ScalarGame

/-! An executable boundary from a complete encoded game to the encoded strategy
profile. The supplied ordinary LP callback receives and returns bit strings. -/
namespace Feedback.WireGameHost
open GameInputSize RationalOracleLoop

/-- Materialize both table indices for repeated lookups by the rational solver. -/
def matrix {m n : ℕ} (xs : List (List ℚ)) : Table m n :=
  let rows := (xs.map List.toArray).toArray
  fun i j => ((rows[i.val]?.getD #[])[j.val]?).getD 0

theorem matrix_rows {m n : ℕ} (M : Table m n) : matrix (DenseLPBits.matrixRows M) = M := by
  funext i j
  simp [matrix, DenseLPBits.matrixRows]

/-- Preserve the paired-solve counter while serializing a successful exit. -/
def serialize {m n : ℕ} (out : ℕ × Option (Profile m n)) : ℕ × Option (List Bool) :=
  (out.1, out.2.map ProfileReplyWire.encode)

/-- Reject a failed parse, trailing bits, or an empty action set. The inner
option and count are the ordinary solver result on a well-formed game. -/
def run (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (c : Clock) (s : ℚ) (input : List Bool) : Option (ℕ × Option (List Bool)) :=
  match GameInputSize.read input with
  | some (d, []) =>
    if h : 0 < d.rows ∧ 0 < d.columns then
      letI : Nonempty (Fin d.rows) := ⟨⟨0,h.1⟩⟩
      letI : Nonempty (Fin d.columns) := ⟨⟨0,h.2⟩⟩
      let R : Table d.rows d.columns := matrix d.rowPayoffs
      let C : Table d.rows d.columns := matrix d.columnPayoffs
      some (serialize (ScalarGame.game (ScalarBinaryClient.scalar wire)
        (ScalarBinaryClient.scalar_exact wire hw) R C c s))
    else none
  | _ => none

variable (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire) (c : Clock) (s : ℚ)

theorem run_encode {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Table m n) :
    run wire hw c s (GameInputSize.encode R C) =
      some (serialize (ScalarGame.game (ScalarBinaryClient.scalar wire)
        (ScalarBinaryClient.scalar_exact wire hw) R C c s)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  have hn : 0 < n := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt
  simp only [run,read_encode,data,dif_pos (And.intro hm hn),matrix_rows]

theorem reject_tail {m n : ℕ} (R C : Table m n) (bit : Bool) (tail : List Bool) :
    run wire hw c s (GameInputSize.encode R C ++ bit :: tail) = none := by
  simp only [run,read_append]

theorem reject_empty {m n : ℕ} (R C : Table m n) (h : m = 0 ∨ n = 0) :
    run wire hw c s (GameInputSize.encode R C) = none := by
  have hz : ¬(0 < m ∧ 0 < n) := by omega
  simp only [run,read_encode,data,dif_neg hz]

#print axioms run_encode
end Feedback.WireGameHost
