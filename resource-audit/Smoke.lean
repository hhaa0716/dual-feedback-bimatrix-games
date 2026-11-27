import ResourceAudit.ScalarBinaryClient

/-! Exercise every binary request and reply on the single 1 × 1 game [1/3].
The sole row and column probabilities are 1, and the value is 1/3. This
fixture decodes the ordinary objective to choose the corresponding reply. -/
namespace ScalarWireSmoke
open Feedback

def matrix : Fin 1 → Fin 1 → ℚ := fun _ _ => 1/3

def singletonWire (message : List Bool) : List Bool :=
  match QueryEncodingLength.readPacket message with
  | some (false, data, []) =>
      if data.objective = [0,0,1] then ScalarReplyBits.encode (1/3)
      else if data.objective = [1,0,0] ∨ data.objective = [0,1,0] then ScalarReplyBits.encode 1
      else []
  | _ => []

def replay : ℕ × List ℚ :=
  let order := Equiv.refl (Fin 1)
  let ask := ScalarLPClient.query order order matrix (ScalarBinaryClient.scalar singletonWire)
  let out := ScalarTranscript.recover ask 3 (by decide)
  (out.1,out.2.toList)

#eval replay
#guard replay = (3,[1,1,1/3])
end ScalarWireSmoke


