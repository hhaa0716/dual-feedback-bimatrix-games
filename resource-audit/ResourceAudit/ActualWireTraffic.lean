import ResourceAudit.ExactGameExchange

/-! Bounds on requests and replies along the actual prefix of a paired
saddle solve. Indexing those requests here describes the existing client;
the solver itself uses the single-pass recursion `ScalarTranscript.recover`. -/
open scoped BigOperators
namespace Feedback.ActualWireTraffic
open BasicSaddle QueryEncodingLength

variable {ι κ : Type*} {m n : ℕ} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The argument supplied to the binary oracle at the specified step. -/
def request (wire : ScalarBinaryClient.Oracle) (r : Fin m ≃ ι) (c : Fin n ≃ κ)
    (M : ι → κ → ℚ) (k : Fin (dim m n)) : List Bool :=
  let ask := ScalarLPClient.query r c M (ScalarBinaryClient.scalar wire)
  let stored := ScalarTranscript.history ask k.val k.isLt.le
  packet r c M (MatrixWidth.width M) false k stored.get

/-- This very request and its decoded response extend the saved vector at
the next step of the client's existing recursion. -/
theorem history_succ (wire : ScalarBinaryClient.Oracle) (r : Fin m ≃ ι) (c : Fin n ≃ κ)
    (M : ι → κ → ℚ) (k : Fin (dim m n)) :
    let ask := ScalarLPClient.query r c M (ScalarBinaryClient.scalar wire)
    ScalarTranscript.history ask (k.val+1) k.isLt =
      (ScalarTranscript.history ask k.val k.isLt.le).push
        ((ScalarReplyBits.decode (wire (request wire r c M k))).getD 0) := rfl

/-- Each message in the solve and the sum of its two-way traffic. -/
def PerSolve (wire : ScalarBinaryClient.Oracle)
    (r : Fin m ≃ ι) (c : Fin n ≃ κ) (M : ι → κ → ℚ) (sent received : ℕ) : Prop :=
  (∀ k, (request wire r c M k).length ≤ sent ∧
    (wire (request wire r c M k)).length ≤ received) ∧
  (∑ k, ((request wire r c M k).length + (wire (request wire r c M k)).length))
    ≤ dim m n * (sent+received)

variable [Nonempty ι] [Nonempty κ]

/-- The prefix in the stored rational vector agrees at all its coordinates
with any correct description of the lexicographic face minima. -/
theorem prefix_correct (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (r : Fin m ≃ ι) (c : Fin n ≃ κ) (M : ι → κ → ℚ)
    (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ)
    (hv : LexBasic.Correct (feasibleSet M) (coordinateOrder r c) v)
    (k : Fin (dim m n)) (a : Fin k.val) :
    (((ScalarTranscript.history (ScalarLPClient.query r c M (ScalarBinaryClient.scalar wire))
      k.val k.isLt.le).get a : ℚ) : ℝ) =
      LexBasic.answer (feasibleSet M) (coordinateOrder r c) v (ValueOraclePrefix.prefixIndex k a) := by
  let e : Fin (dim m n) ≃ Var ι κ := coordinateOrder r c
  let P := feasibleSet M
  let ask := ScalarLPClient.query r c M (ScalarBinaryClient.scalar wire)
  have correct := ScalarLPClient.query_correct r c M _ (ScalarBinaryClient.scalar_exact wire hw)
  have step (i : Fin (dim m n)) (q : Fin i.val → ℚ)
      (hq : ∀ j, (q j : ℝ) = LexBasic.answer P e v ⟨j.val,by omega⟩) :
      (ask i q : ℝ) = LexBasic.answer P e v i := by
    obtain ⟨y,hy,ey,ly⟩ := hv i
    obtain ⟨x,hx,ex,lx⟩ := correct v hv i q hq
    exact le_antisymm ((lx y hy).trans_eq ey) ((ly x hx).trans_eq ex)
  exact ScalarTranscript.history_eq ask (LexBasic.answer P e v) step k.val k.isLt.le a

theorem bound (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    (r : Fin m ≃ ι) (c : Fin n ≃ κ) (M : ι → κ → ℚ) {sent received : ℕ}
    (ex : ExactGameExchange.Exchange wire r c M sent received) :
    PerSolve wire r c M sent received := by
  obtain ⟨v,hv⟩ := LexBasic.exists_correct (feasibleSet M) (coordinateOrder r c)
    (feasible_isCompact _) (feasible_nonempty _)
  have terms (k : Fin (dim m n)) :
      (request wire r c M k).length ≤ sent ∧ (wire (request wire r c M k)).length ≤ received :=
    ex v hv k _ (prefix_correct wire hw r c M v hv k)
  refine ⟨terms,?_⟩
  calc
    _ ≤ ∑ _ : Fin (dim m n), (sent+received) :=
      Finset.sum_le_sum (fun k _ => Nat.add_le_add (terms k).1 (terms k).2)
    _ = _ := by simp

section
open AlgorithmExit OracleLift ExactRoundBudget ExactOracleReduction RationalStage
variable [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- Actual traffic for both security solves and both endpoint matrices from
every reachable round, with the second table built using the first dual. -/
def RunBound (wire : ScalarBinaryClient.Oracle) (c : Clock) (s : ℚ)
    (R C : Mat (Fin m) (Fin n)) (p b L : ℕ) : Prop :=
  let W := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8).eval L
  let u := (sizePoly (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8)).eval L
  let ans := 3*(W+1)+1
  PerSolve wire (Equiv.refl _) (Equiv.refl _) R u ans ∧
  PerSolve wire (Equiv.refl _) (Equiv.refl _) (swap C) u ans ∧
  ∀ t : ℕ, ∃ rec : Record R C endpointOracle c s (security R).x t (sizes c m n p b),
    let M₁ := raw s R C rec.x
    let M₂ := raw (1/5) R C (feedback (endpointOracle M₁))
    PerSolve wire finSumFinEquiv.symm (Equiv.refl _) M₁ u ans ∧
    PerSolve wire finSumFinEquiv.symm (Equiv.refl _) M₂ u ans

theorem of_bounded (wire : ScalarBinaryClient.Oracle) (hw : ScalarBinaryClient.Exact wire)
    {c : Clock} {s : ℚ} {R C : Mat (Fin m) (Fin n)} {p b L : ℕ}
    (h : ExactGameExchange.Bounded wire c s R C p b L) :
    RunBound wire c s R C p b L := by
  obtain ⟨hR,hC,rounds⟩ := h
  refine ⟨bound wire hw _ _ _ hR,bound wire hw _ _ _ hC,?_⟩
  intro t
  obtain ⟨rec,h₁,h₂⟩ := rounds t
  exact ⟨rec,bound wire hw _ _ _ h₁,bound wire hw _ _ _ h₂⟩
end

#print axioms prefix_correct
#print axioms bound
#print axioms of_bounded
end Feedback.ActualWireTraffic
