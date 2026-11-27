import ResourceAudit.ExactWireTheorem
import Feedback.Cube.ForestInterface

/-! Checked finite cover trees suffice to specialize the resource guarantee.
The caller supplies the verified trees. This file imports only the checker
interface and the exact LP client. -/
namespace Feedback.ExactWireTheorem
open AllGamesReduction EndpointEncoding AlgorithmExit OracleLift

/-- The same complete wire-client theorem with a family of checked finite
covers as the numeric evidence. -/
theorem game_of_checked_forest
    (forest : (br : CubeCover.Branch) → CubeCover.Computed.Piece br (CubeCover.roots br))
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (R C : OracleLift.Mat (Fin m) (Fin n))
    (hr : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hc : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    let input := GameInputSize.encode R C
    let L := input.length + 18
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset .long) 9).eval L
    let result := ScalarCallAccount.measure (ScalarBinaryClient.scalar wire) (ScalarBinaryClient.scalar_exact wire hw)
      R C Clock.long rationalTarget
    ∃ xy, result.2.2 = some xy ∧
      WireGameAccount.run wire hw .long rationalTarget input =
        some (result.1,result.2.1,some (ProfileReplyWire.encode xy)) ∧
      RationalOracleSound.Good R C rationalTarget xy ∧
      result.1 ≤ 2+2*Clock.long.T ∧
      result.2.1 ≤
        2*(m+n+1)+2*Clock.long.T*(2*(m+n)+1) ∧
      (∀ i, Bits lim (xy.1 i)) ∧ (∀ j, Bits lim (xy.2 j)) ∧
      (ProfileReplyWire.encode xy).length ≤ (m+n)*(3*(lim+1)+1) ∧
      ActualWireTraffic.RunBound wire .long rationalTarget R C 18 (GameInputSize.exponent R C) L ∧
      ActualWireTraffic.RunBound wire .long rationalTarget (swap C) (swap R)
        18 (GameInputSize.exponent R C) L := by
  apply game_of_cube _ wire hw R C hr hc
  intro p hp
  simpa only [neg_div] using CubeCover.Computed.all_checked forest p hp

#print axioms game_of_checked_forest
end Feedback.ExactWireTheorem
