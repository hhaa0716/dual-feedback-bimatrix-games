import ResourceAudit.QueryEncodingLength
import ResourceAudit.ExactOracleReduction
import ResourceAudit.MatrixWidth

/-! The polynomial packet-length bound for the actual security matrices and
the two endpoint LPs made from the first gate's returned dual strategy. -/
open scoped BigOperators
namespace Feedback.QueryEncodingLength
open AlgorithmExit EndpointEncoding RationalGateOutput OracleLift RationalStage ExactRoundBudget ExactOracleReduction
noncomputable section

/-- Every legal previous reply is round-tripped in the dense packet. -/
def Served {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {m n : ℕ}
    (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b limit : ℕ) : Prop :=
  ∀ (maximize : Bool) (v : Set (BasicSaddle.Var ι κ → ℝ) → BasicSaddle.Var ι κ → ℝ),
    LexBasic.Correct (BasicSaddle.feasibleSet M) (BasicSaddle.coordinateOrder rOrd cOrd) v →
    ∀ (k : Fin (dim m n)) (q : Fin k.val → ℚ),
      (∀ a, (q a : ℝ) = LexBasic.answer (BasicSaddle.feasibleSet M)
        (BasicSaddle.coordinateOrder rOrd cOrd) v (ValueOraclePrefix.prefixIndex k a)) →
      let data := packet rOrd cOrd M b maximize k q
      data.length ≤ limit ∧ readPacket data =
        some (maximize, DenseLPBits.queryData (width m n b) (matrix rOrd cOrd M k)
          (right rOrd cOrd k q) (objective rOrd cOrd maximize k),[])

theorem served_of_cap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] {m n b limit : ℕ}
    (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ)
    (hM : ∀ i j, Bits b (M i j)) (hc : cap m n b ≤ limit) : Served rOrd cOrd M b limit := by
  intro maximize v hv k q hq
  exact ⟨(packet_le_cap rOrd cOrd M b maximize k q).trans hc,
    packet_decodes rOrd cOrd M b (fun i j => (hM i j).canonical) maximize v hv k q hq⟩

/-- The sender measures the exponent from the actual table. The external
complexity estimate need not be supplied to the algorithm. -/
theorem served_measured_of_cap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] {m n b limit : ℕ}
    (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ)
    (hM : ∀ i j, Bits b (M i j)) (hc : cap m n b ≤ limit) :
    Served rOrd cOrd M (MatrixWidth.width M) limit := by
  have hfit := MatrixWidth.fits M
  exact served_of_cap rOrd cOrd M (fun i j => of_canonical (hfit i j))
    ((measured_cap_le M m n (fun i j => (hM i j).canonical)).trans hc)

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- One explicit input-length polynomial includes every written field of all
coordinate LP instances. The row-oriented statement also applies to the
transposed branch by exchanging the two players' matrices and dimensions. -/
theorem game_packets {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < (s:ℝ))
    (hs' : (s:ℝ) ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3) :
    let h := sizes c m n p b
    let limit := (sizePoly (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8)).eval L
    Served (Equiv.refl _) (Equiv.refl _) R (MatrixWidth.width R) limit ∧
    Served (Equiv.refl _) (Equiv.refl _) (swap C) (MatrixWidth.width (swap C)) limit ∧
    ∀ t : ℕ, ∃ rec : Record R C endpointOracle c s (security R).x t h,
      let M₁ := raw s R C rec.x
      let M₂ := raw (1/5) R C (feedback (endpointOracle M₁))
      Served finSumFinEquiv.symm (Equiv.refl _) M₁ (MatrixWidth.width M₁) limit ∧
      Served finSumFinEquiv.symm (Equiv.refl _) M₂ (MatrixWidth.width M₂) limit := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := phase_caps (p:=p) (b:=b) c hm hn hb hp
  refine ⟨served_measured_of_cap _ _ R hR h₁,served_measured_of_cap _ _ (swap C) (fun j i => hC i j) h₂,?_⟩
  intro t
  obtain ⟨rec⟩ := (reachable hsbits hs hs' c R C hR hC hm hn hb hp).1 t
  exact ⟨rec, served_measured_of_cap _ _ _ rec.first_table h₃,
    served_measured_of_cap _ _ _ rec.second_table h₄⟩

#print axioms game_packets
end
end Feedback.QueryEncodingLength


