import ResourceAudit.WireGameHost
import ResourceAudit.ScalarCallAccount

/-! Read one game and run the measured scalar-LP client once. Its two counters
and the encoded profile are returned together on the binary boundary. -/
namespace Feedback.WireGameAccount
open GameInputSize RationalOracleLoop

def serialize {m n : ℕ} (out : ℕ × ℕ × Option (Profile m n)) : ℕ × ℕ × Option (List Bool) :=
  (out.1, out.2.1, out.2.2.map ProfileReplyWire.encode)

def run (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (c : Clock) (s : ℚ) (input : List Bool) : Option (ℕ × ℕ × Option (List Bool)) :=
  match GameInputSize.read input with
  | some (d, []) =>
    if h : 0 < d.rows ∧ 0 < d.columns then
      letI : Nonempty (Fin d.rows) := ⟨⟨0,h.1⟩⟩
      letI : Nonempty (Fin d.columns) := ⟨⟨0,h.2⟩⟩
      let R : Table d.rows d.columns := WireGameHost.matrix d.rowPayoffs
      let C : Table d.rows d.columns := WireGameHost.matrix d.columnPayoffs
      some (serialize (ScalarCallAccount.measure (ScalarBinaryClient.scalar wire)
        (ScalarBinaryClient.scalar_exact wire hw) R C c s))
    else none
  | _ => none

variable (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire) (c : Clock) (s : ℚ)
variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Table m n)

theorem run_encode :
    run wire hw c s (GameInputSize.encode R C) =
      some (serialize (ScalarCallAccount.measure (ScalarBinaryClient.scalar wire)
        (ScalarBinaryClient.scalar_exact wire hw) R C c s)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  have hn : 0 < n := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt
  simp only [run,read_encode,data,dif_pos (And.intro hm hn),WireGameHost.matrix_rows]

/-- Both returned counters and the word refer to the same execution. -/
theorem run_encode_exact :
    run wire hw c s (GameInputSize.encode R C) =
      some ((RationalGameResources.exactGame R C c s).1, RationalGameResources.scalarCalls R C c s,
        (RationalGameResources.exactGame R C c s).2.map ProfileReplyWire.encode) := by
  let lp := ScalarBinaryClient.scalar wire
  have hlp : ScalarLPClient.Exact lp := ScalarBinaryClient.scalar_exact wire hw
  have hp := (ScalarCallAccount.paired_output_eq lp hlp R C c s).trans (ScalarGame.game_eq lp hlp R C c s)
  have hc := ScalarCallAccount.scalar_eq lp hlp R C c s
  rw [run_encode,serialize]
  change some ((ScalarCallAccount.measure lp hlp R C c s).1, (ScalarCallAccount.measure lp hlp R C c s).2.1,
    (ScalarCallAccount.measure lp hlp R C c s).2.2.map ProfileReplyWire.encode) = _
  have hpaired := congrArg (fun z : ℕ × Option (Profile m n) => z.1) hp
  have hout := congrArg (fun z : ℕ × Option (Profile m n) => z.2) hp
  dsimp only at hpaired hout
  rw [hpaired,hc,hout]

#print axioms run_encode
#print axioms run_encode_exact
end Feedback.WireGameAccount
