import ResourceAudit.ExactCallSchedule
import ResourceAudit.ExactRoundBudget
import ResourceAudit.OraclePolynomial
import ResourceAudit.BasicLexSaddle

/-! Resource interface for the finite paper algorithm relative to an exact
rational LP value oracle. The coordinate order is explicit, so every correct
value oracle reconstructs the same paired basic solution. -/
noncomputable section
namespace Feedback.ExactOracleReduction
open OracleLift ExactRoundBudget RationalStage RationalGateOutput EndpointEncoding
open scoped BigOperators

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

def security (M : Mat (Fin m) (Fin n)) : Saddle M :=
  BasicSaddle.lexSelectWith (BasicSaddle.coordinateOrder (Equiv.refl _) (Equiv.refl _)) M

def endpointOracle : Solve (Fin m ⊕ Fin m) (Fin n) :=
  BasicSaddle.lexSelectWith (BasicSaddle.coordinateOrder finSumFinEquiv.symm (Equiv.refl _))

theorem endpoint_basic (M : Mat (Fin m ⊕ Fin m) (Fin n)) :
    BasicSaddle.IsBasic (endpointOracle M) := (BasicSaddle.lexSelectWith_spec _ M).1

theorem security_basic (M : Mat (Fin m) (Fin n)) :
    BasicSaddle.IsBasic (security M) := (BasicSaddle.lexSelectWith_spec _ M).1

abbrev solve (R C : Mat (Fin m) (Fin n)) := OracleLift.selector R C endpointOracle

def run (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :=
  ExactCallSchedule.scan (castMatrix R) (castMatrix C) (solve R C) c s (lit (security R).x) c.T
    (ExactCallSchedule.atRound (castMatrix R) (castMatrix C) (solve R C) c s (lit (security R).x) 0)

/-- Two initializers cost m+n+1 scalar queries each. An oriented endpoint
program costs 2m+n+1; the bound on the right works in both orientations. -/
theorem value_call_bound (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :
    2*(m+n+1) + (run R C c s).1*(m+m+n+1) ≤ 2*(m+n+1) + 2*c.T*(2*(m+n)+1) := by
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (ExactCallSchedule.scan_calls _ _ _ _ _ _ _ _) (by omega)

/-- A complete set of bounds independent of the time step, measured against
the same polynomial in the dense input length in either orientation. -/
theorem reachable {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < (s:ℝ))
    (hs' : (s:ℝ) ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3) :
    let sec := BasicSaddle.exponent m n b
    let h := sizes c m n p b
    let off := OraclePolynomial.clockOffset c
    (∀ t, Nonempty (Record R C endpointOracle c s (security R).x t h)) ∧
    OraclePolynomial.RoundBounds m n b p 3 p h.center sec ((OraclePolynomial.envelope off 8).eval L) ∧
    exitSize m n p b h ≤ (OraclePolynomial.envelope off 9).eval L := by
  dsimp only
  have hbnd := OraclePolynomial.phase_bounds (OraclePolynomial.clockOffset c) L m n b p 3 p
    (CenterEncoding.centerExponent c m (BasicSaddle.exponent m n b)) (BasicSaddle.exponent m n b)
    hm hn hb hp (by omega) hp (le_max_left _ _) (OraclePolynomial.center_input c m _)
  refine ⟨fun t => actual_round hsbits hs hs' c R C hR hC _ (security_basic R) _ endpoint_basic t,
    hbnd, ?_⟩
  exact OraclePolynomial.combined_exit_bound hm hn hb hp hbnd

/-- Every actual successful return of the oriented cached evaluator has
a uniformly polynomial binary encoding. This assertion does not assume that
the value oracle's arbitrary optimizing vectors are small: only scalar
coordinate minima enter the lexicographic recovery. -/
theorem returned_bits {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < (s:ℝ))
    (hs' : (s:ℝ) ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3)
    {pair : ExactCallSchedule.Profile m n} (hret : (run R C c s).2 = some pair) :
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L
    ∃ x : Fin m → ℚ, ∃ y : Fin n → ℚ, pair = (lit x,lit y) ∧
      (∀ i, Bits lim (x i)) ∧ (∀ j, Bits lim (y j)) := by
  classical
  dsimp only
  have eq := (ExactCallSchedule.exact_call_schedule (castMatrix R) (castMatrix C)
    (solve R C) c s (lit (security R).x)).1
  change (run R C c s).2 = _ at eq
  rw [eq] at hret
  unfold FilterAlgorithm.output at hret
  split_ifs at hret with h
  · obtain ⟨rr,_,he⟩ := reachable hsbits hs hs' c R C hR hC hm hn hb hp
    obtain ⟨r⟩ := rr (Nat.find h)
    obtain ⟨x,y,hen,hx,hy⟩ := repair_size r hsbits hR hC
    refine ⟨x,y,(Option.some.inj hret).symm.trans hen,fun i => (hx i).mono he,
      fun j => (hy j).mono he⟩


end Feedback.ExactOracleReduction

