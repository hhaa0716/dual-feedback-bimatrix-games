import ResourceAudit.ActualWireTraffic
import ResourceAudit.WireGameAccount
import ResourceAudit.RationalGameCube

/-! The single finite, deterministic bit-string client for the stronger
long-clock target. The exact ordinary LP oracle is the only computational
callback. The quantified cube inequality is the mathematical premise. -/
namespace Feedback.ExactWireTheorem
open AllGamesReduction EndpointEncoding AlgorithmExit OracleLift

private theorem target_bits : Bits 18 rationalTarget := by
  refine ⟨39703,200000,by norm_num,by norm_num,by norm_num,?_⟩
  norm_num [rationalTarget]

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- Both real regrets refer to the very same returned pair whose encoding
appears in the output of the byte driver. All bounds use the length of the
two original rational tables. The constant offset covers the fixed target. -/
theorem game_of_cube (cube : PhysicalConclusion.UniversalBound)
    (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (R C : Mat (Fin m) (Fin n)) (hr : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (hc : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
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
  dsimp only
  let lp := ScalarBinaryClient.scalar wire
  have good : ScalarLPClient.Exact lp := ScalarBinaryClient.scalar_exact wire hw
  let L := (GameInputSize.encode R C).length + 18
  obtain ⟨hm,hn,hb⟩ := GameInputSize.bounds R C
  have leL : (GameInputSize.encode R C).length ≤ L := Nat.le_add_right _ _
  have hp : 18 ≤ L+3 := by dsimp only [L]; omega
  obtain ⟨hR,hC⟩ := GameInputSize.fits R C
  have hs : 0 < rationalTarget := by norm_num [rationalTarget]
  have hs' : rationalTarget ≤ 1/2 := by norm_num [rationalTarget]
  have rs : 0 < (rationalTarget:ℝ) := by exact_mod_cast hs
  have rs' : (rationalTarget:ℝ) ≤ 1/2 := by norm_num [rationalTarget]
  obtain ⟨xy,ret,hgood,_⟩ := RationalGameCube.game_of_cube R C
    (ScalarGame.security lp good) (ScalarGame.security lp good)
    (ScalarGame.endpoint lp good) (ScalarGame.endpoint lp good) cube hr hc
  change (ScalarGame.game lp good R C .long rationalTarget).2 = some xy at ret
  have exactRet := ret
  rw [ScalarGame.game_eq] at exactRet
  obtain ⟨bitsX,bitsY⟩ := RationalGameResources.returned_bits target_bits hs hs' .long R C
    hR hC (hm.trans leL) (hn.trans leL) (hb.trans leL) hp exactRet
  have meterEq := ScalarCallAccount.paired_output_eq lp good R C .long rationalTarget
  have meterRet : (ScalarCallAccount.measure lp good R C .long rationalTarget).2.2 = some xy :=
    (congrArg (fun z : ℕ × Option (RationalOracleLoop.Profile m n) => z.2) meterEq).trans ret
  have totals := ScalarCallAccount.call_bounds lp good R C .long rationalTarget
  refine ⟨xy,meterRet,?_,hgood,totals.1,totals.2,
    bitsX,bitsY,ProfileReplyWire.length_bound bitsX bitsY,?_,?_⟩
  · rw [WireGameAccount.run_encode]
    change some (_, _, (ScalarCallAccount.measure lp good R C .long rationalTarget).2.2.map _) = _
    rw [meterRet]
    rfl
  · apply ActualWireTraffic.of_bounded wire hw
    exact ExactGameExchange.bounded wire hw target_bits rs rs' .long R C hR hC
      (hm.trans leL) (hn.trans leL) (hb.trans leL) hp
  · apply ActualWireTraffic.of_bounded wire hw
    exact ExactGameExchange.bounded wire hw target_bits rs rs' .long (swap C) (swap R)
      (fun j i => hC i j) (fun j i => hR i j) (hn.trans leL) (hm.trans leL) (hb.trans leL) hp

#print axioms game_of_cube
end Feedback.ExactWireTheorem
