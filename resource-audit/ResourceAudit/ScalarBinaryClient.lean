import ResourceAudit.ScalarLPClient
import ResourceAudit.ScalarReplyBits

/-! Bit-string requests and replies. Ordinary exact LP correctness is
required only on parsed messages with an attained real minimum. -/
namespace Feedback.ScalarBinaryClient
open BasicSaddle QueryEncodingLength
abbrev Oracle := List Bool → List Bool

def Exact (wire : Oracle) : Prop :=
  ∀ msg z, ScalarLPClient.MinValue msg z →
    ∃ q : ℚ, wire msg = ScalarReplyBits.encode q ∧ (q:ℝ) = z

def scalar (wire : Oracle) (msg : List Bool) : ℚ :=
  (ScalarReplyBits.decode (wire msg)).getD 0

theorem scalar_exact (wire : Oracle) (h : Exact wire) : ScalarLPClient.Exact (scalar wire) := by
  intro r d msg b A rhs obj x hparse hfeas hmin
  obtain ⟨q,hq,hz⟩ := h msg _ ⟨r,d,b,A,rhs,obj,x,hparse,hfeas,hmin,rfl⟩
  simpa only [scalar,hq,ScalarReplyBits.decode_encode,Option.getD_some] using hz

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
  [DecidableEq ι] [DecidableEq κ] {m n : ℕ}

/-- Every returned binary word of the actual lexicographic solve has size
bounded by its original, unaugmented paired system; adding more prefix
equalities does not compound denominators. -/
theorem reply_bound (wire : Oracle) (hw : Exact wire)
    (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) {b : ℕ}
    (hM : ∀ i j, Fits b (M i j))
    (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ)
    (hv : LexBasic.Correct (feasibleSet M) (coordinateOrder rOrd cOrd) v)
    (k : Fin (dim m n)) (q : Fin k.val → ℚ)
    (hq : ∀ a, (q a : ℝ) = LexBasic.answer (feasibleSet M)
      (coordinateOrder rOrd cOrd) v (ValueOraclePrefix.prefixIndex k a)) :
    (wire (packet rOrd cOrd M (MatrixWidth.width M) false k q)).length ≤
      3*(exponent m n b+1)+1 := by
  let e := coordinateOrder rOrd cOrd
  obtain ⟨out,ho,hoz⟩ := hw _ _ (ScalarLPClient.packet_minimizes rOrd cOrd M v hv k q hq)
  obtain ⟨_,_,_,D,hD,hd,N,hN,_,ha⟩ := lex_saddle_encoding M b hM e v hv
  have hi : Fintype.card ι = m := by simpa using (Fintype.card_congr rOrd).symm
  have hj : Fintype.card κ = n := by simpa using (Fintype.card_congr cOrd).symm
  rw [hi,hj] at hd hN
  have hqout : (out:ℝ) = (N (e k):ℝ)/D := hoz.trans (ha k)
  have hbits : EndpointEncoding.Bits (exponent m n b) out :=
    ⟨N (e k),D,hD,hN _,hd,by exact_mod_cast hqout⟩
  rw [ho]
  exact ScalarReplyBits.encoded_length hbits.canonical

#print axioms scalar_exact
#print axioms reply_bound
end Feedback.ScalarBinaryClient
