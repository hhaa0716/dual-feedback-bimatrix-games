import ResourceAudit.ScalarBinaryClient
import ResourceAudit.GameQueryLengths

/-! On either player orientation, every actual scalar query and its
canonical binary answer are bounded by fixed polynomials in input size. -/
namespace Feedback.ExactGameExchange
open BasicSaddle OracleLift QueryEncodingLength ExactRoundBudget ExactOracleReduction EndpointEncoding
open AlgorithmExit RationalStage
variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

def Exchange {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (wire : ScalarBinaryClient.Oracle) (r : Fin m ≃ ι) (c : Fin n ≃ κ)
    (M : Mat ι κ) (sent received : ℕ) : Prop :=
  ∀ v, LexBasic.Correct (feasibleSet M) (coordinateOrder r c) v →
    ∀ (k : Fin (dim m n)) (q : Fin k.val → ℚ),
      (∀ a, (q a : ℝ) = LexBasic.answer (feasibleSet M) (coordinateOrder r c) v
        (ValueOraclePrefix.prefixIndex k a)) →
      let msg := packet r c M (MatrixWidth.width M) false k q
      msg.length ≤ sent ∧ (wire msg).length ≤ received

omit [Nonempty (Fin m)] [Nonempty (Fin n)] in
private theorem exchange {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (r : Fin m ≃ ι) (c : Fin n ≃ κ) (M : Mat ι κ) {b W sent : ℕ}
    (hM : ∀ i j, Bits b (M i j)) (he : exponent m n b ≤ W)
    (served : Served r c M (MatrixWidth.width M) sent) :
    Exchange wire r c M sent (3*(W+1)+1) := by
  intro v hv k q hq
  have h := ScalarBinaryClient.reply_bound wire hw r c M (fun i j => (hM i j).canonical) v hv k q hq
  exact ⟨(served false v hv k q hq).1,h.trans (by omega)⟩

def Bounded (wire : ScalarBinaryClient.Oracle) (c : Clock) (s : ℚ)
    (R C : Mat (Fin m) (Fin n)) (p b L : ℕ) : Prop :=
  let W := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8).eval L
  let u := (sizePoly (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8)).eval L
  let ans := 3*(W+1)+1
  Exchange wire (Equiv.refl _) (Equiv.refl _) R u ans ∧
  Exchange wire (Equiv.refl _) (Equiv.refl _) (swap C) u ans ∧
  ∀ t : ℕ, ∃ rec : Record R C endpointOracle c s (security R).x t (sizes c m n p b),
    let M₁ := raw s R C rec.x
    let M₂ := raw (1/5) R C (feedback (endpointOracle M₁))
    Exchange wire finSumFinEquiv.symm (Equiv.refl _) M₁ u ans ∧
    Exchange wire finSumFinEquiv.symm (Equiv.refl _) M₂ u ans

theorem bounded (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < (s:ℝ))
    (hs' : (s:ℝ) ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3) :
    Bounded wire c s R C p b L := by
  obtain ⟨init₁,init₂,rounds⟩ := game_packets hsbits hs hs' c R C hR hC hm hn hb hp
  have ph := (reachable hsbits hs hs' c R C hR hC hm hn hb hp).2.1
  have sw := (reachable hsbits hs hs' c (swap C) (swap R) (fun j i => hC i j)
    (fun j i => hR i j) hn hm hb hp).2.1
  refine ⟨exchange wire hw _ _ _ hR ph.security_le init₁,
    exchange wire hw _ _ _ (fun j i => hC i j) sw.security_le init₂,?_⟩
  intro t
  obtain ⟨rec,h₁,h₂⟩ := rounds t
  exact ⟨rec,exchange wire hw _ _ _ rec.first_table ph.basic₁_le h₁,
    exchange wire hw _ _ _ rec.second_table ph.remainder.2.1 h₂⟩

#print axioms bounded
end Feedback.ExactGameExchange
