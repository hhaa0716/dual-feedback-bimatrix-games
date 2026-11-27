import ResourceAudit.ExactRoundBudget
import ResourceAudit.OraclePolynomial
import ResourceAudit.GridTransitionEncoding

/-! Uniform input-length bounds for the integer update of every branch.
A round needs one common denominator for the row supplied by its first
LP. That same denominator can be used at every scale, for arbitrary ties
in the sort of the fractional remainders. -/

noncomputable section
open Polynomial
namespace Feedback.ExactGridBudget
open ExactRoundBudget GridTransitionEncoding OracleLift RationalStage RationalGateOutput EndpointEncoding

private def stepPolynomial (a o : ℕ) (F : ℕ[X]) : ℕ[X] :=
  C (a+o) + X + 1 + X*F

/-- Binary magnitude exponent for the temporary integers of a physical
grid update, as a polynomial in the dense input length. -/
def envelope (c : Clock) : ℕ[X] :=
  stepPolynomial (c.T.log2+1) (OraclePolynomial.clockOffset c)
    (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8)

private theorem eval_shape (a o L : ℕ) (F : ℕ[X]) :
    (stepPolynomial a o F).eval L = a+(o+L+L*F.eval L+1) := by
  simp only [stepPolynomial, eval_add, eval_C, eval_X, eval_one, eval_mul]
  omega

private theorem parametric_bound (a o L m f : ℕ) (F : ℕ[X]) (hm : m ≤ L)
    (hf : f ≤ F.eval L) :
    a + (o+m+m*f+1) ≤ (stepPolynomial a o F).eval L := by
  rw [eval_shape]
  exact Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hm _) (Nat.mul_le_mul hm hf)) 1) a

theorem step_exponent_le (c : Clock) {m L f : ℕ} (hm : m ≤ L)
    (hf : f ≤ (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8).eval L) :
    stepExponent c m (m*f) ≤ (envelope c).eval L :=
  (Nat.add_le_add_left (OraclePolynomial.center_input c m (m*f)) (c.T.log2+1)).trans
    (parametric_bound (c.T.log2+1) (OraclePolynomial.clockOffset c) L m f
      (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 8) hm hf)

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- A single common denominator for the feedback of this round and
integer representatives for each rate's entire pre-round row. Division
and integer remainder sorting recover the next stored grid coordinates. -/
def SizedUpdate (R C : Mat (Fin m) (Fin n)) (O : Solve (Fin m ⊕ Fin m) (Fin n))
    (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) (t qbits limit : ℕ) : Prop :=
  let solve := OracleLift.selector R C O
  let bank := FilterAlgorithm.bank (castMatrix R) (castMatrix C) solve c (s:ℝ) (lit anchor)
  let center := FilterAlgorithm.center (castMatrix R) (castMatrix C) solve c (s:ℝ) (lit anchor) t
  let q := feedbackRow (s:ℝ) (solve s center).π
  ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2^qbits ∧ CenterEncoding.OnGrid Q q ∧ c.T*c.D m*Q ≤ 2^limit ∧
    ∀ k : Fin c.K,
      let z := mixRows (rate c.h k.val) (bank t k.val) q
      ∃ N : Fin m → ℕ,
        (∀ i, N i ≤ c.T*c.D m*Q ∧ z i = (N i:ℝ)/(c.T*c.D m*Q : ℕ) ∧
          (c.D m:ℝ)*z i = (N i:ℝ)/(c.T*Q : ℕ)) ∧
        (∀ i, bank (t+1) k.val i =
          (GridIntegerSorting.count (c.D m) (c.T*Q) N i : ℝ) / c.D m)

/-- The reduced rational denominators in the recorded first-LP reply
bound a common denominator for the actual feedback consumed by the bank. -/
theorem record_step {R C : Mat (Fin m) (Fin n)} {O : Solve (Fin m ⊕ Fin m) (Fin n)}
    {c : Clock} {s : ℚ} {anchor : Fin m → ℚ} {t : ℕ} {h : Sizes}
    (rec : Record R C O c s anchor t h) (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) ≤ 1/2)
    {limit : ℕ} (hlim : stepExponent c m (m*h.feedback) ≤ limit) :
    SizedUpdate R C O c s anchor t (m*h.feedback) limit := by
  let solve := OracleLift.selector R C O
  let center := FilterAlgorithm.center (castMatrix R) (castMatrix C) solve c (s:ℝ) (lit anchor) t
  let q := feedbackRow (s:ℝ) (solve s center).π
  have grids : ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2^(m*h.feedback) ∧ CenterEncoding.OnGrid Q q := by
    dsimp only [q, solve, center]
    rw [← rec.x_eq]
    simpa only [Nat.mul_comm h.feedback m] using first_feedback_grid hs hs' _
      (feedback (O (raw s R C rec.x))) (selector_feedback R C O s rec.x).symm
      (fun i => (rec.next_row i).canonical.2)
  obtain ⟨Q, hQ, hsize, hgrid⟩ := grids
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  refine ⟨Q, hQ, hsize, hgrid, (step_size c hsize).trans (Nat.pow_le_pow_right (by decide) hlim), ?_⟩
  intro k
  obtain ⟨N, _, hN, he⟩ := actual_step (castMatrix R) (castMatrix C) solve c (s:ℝ)
    (lit anchor) hm hs hs' t k hQ hsize hgrid
  exact ⟨N, hN, he⟩

/-- Along the actual trajectory, including either orientation and any
basic oracle, a polynomial in the input length bounds the numerators and
common denominators before the next rounding. -/
theorem actual_grid {b p L : ℕ} {s : ℚ} (hsbits : Bits p s)
    (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) ≤ 1/2) (c : Clock)
    (R C : Mat (Fin m) (Fin n)) (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (row : Saddle R) (hrow : BasicSaddle.IsBasic row)
    (O : Solve (Fin m ⊕ Fin m) (Fin n)) (hO : ∀ M, BasicSaddle.IsBasic (O M)) (t : ℕ)
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3) :
    SizedUpdate R C O c s row.x t (m*(sizes c m n p b).feedback) ((envelope c).eval L) := by
  obtain ⟨rec⟩ := actual_round hsbits hs hs' c R C hR hC row hrow O hO t
  have hphase := OraclePolynomial.phase_bounds (OraclePolynomial.clockOffset c) L m n b p 3 p
    (CenterEncoding.centerExponent c m (BasicSaddle.exponent m n b)) (BasicSaddle.exponent m n b)
    hm hn hb hp (by omega) hp (le_max_left _ _) (OraclePolynomial.center_input c m _)
  exact record_step rec hs hs' (step_exponent_le c hm hphase.feedback_le)

#print axioms record_step
#print axioms actual_grid
end Feedback.ExactGridBudget
