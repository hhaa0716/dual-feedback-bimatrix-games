import Feedback.ApproximatePrimitives
import HostCost.HostEuclidSteps

/-! A primitive-instruction execution of Euclid's algorithm on natural
inputs. Only the proofs identify the computed remainder with natural mod. -/
namespace Feedback.HostEuclidTrace
open ApproximatePrimitives

private def test (b : ℕ) : Instruction := ⟨.eq, b, 0⟩
private def quotient (a b : ℕ) : Instruction := ⟨.floorDiv, a, b⟩
private def whole (a b : ℕ) : Instruction := ⟨.mul, (quotient a b).result, b⟩
private def difference (a b : ℕ) : Instruction := ⟨.sub, a, (whole a b).result⟩

private theorem test_eq (b : ℕ) : (test b).result = 1 ↔ b = 0 := by
  simp [test, Instruction.result, eval]

private theorem difference_eq (a b : ℕ) : (difference a b).result.toNat = a%b := by
  rw [Nat.mod_eq_sub_div_mul]
  exact Int.toNat_sub _ _

/-- The terminal comparison is charged even when the second input is zero. -/
def run (a b : ℕ) : ℕ × List Instruction :=
  let zeroTest := test b
  if _h : zeroTest.result = 1 then (a, [zeroTest])
  else
    let q := quotient a b
    let m : Instruction := ⟨.mul, q.result, b⟩
    let r : Instruction := ⟨.sub, a, m.result⟩
    let next := run b r.result.toNat
    (next.1, zeroTest :: q :: m :: r :: next.2)
termination_by b
decreasing_by
  change (difference a b).result.toNat < b
  rw [difference_eq]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hb => _h ((test_eq b).mpr hb)))

private theorem run_zero (a : ℕ) : run a 0 = (a, [test 0]) := by
  rw [run, dif_pos ((test_eq 0).mpr rfl)]

private theorem run_next (a b : ℕ) (hb : b ≠ 0) :
    run a b = ((run b (a%b)).1,
      test b :: quotient a b :: whole a b :: difference a b :: (run b (a%b)).2) := by
  rw [run, dif_neg (fun h => hb ((test_eq b).mp h))]
  change ((run b (difference a b).result.toNat).1,
    test b :: quotient a b :: whole a b :: difference a b ::
    (run b (difference a b).result.toNat).2) = _
  rw [difference_eq]

theorem run_value (a b : ℕ) : (run a b).1 = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hz : b = 0
    · simp [hz, run_zero]
    · rw [run_next a b hz, ih _ (Nat.mod_lt a (Nat.pos_of_ne_zero hz)) b,
        Nat.gcd_comm b (a%b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]

theorem run_inputs (a b B : ℕ) (ha : a ≤ 2^B) (hb : b ≤ 2^B)
    (i : Instruction) (hi : i ∈ (run a b).2) :
    i.x.natAbs ≤ 2^B ∧ i.y.natAbs ≤ 2^B := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      simp only [run_zero, List.mem_singleton] at hi
      subst i
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    have hrem := Nat.mod_lt a (Nat.pos_of_ne_zero hz)
    rw [run_next a b hz] at hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | rfl | hnext
    · exact ⟨hb, Nat.zero_le _⟩
    · exact ⟨ha, hb⟩
    · exact ⟨(Nat.div_le_self a b).trans ha, hb⟩
    · exact ⟨ha, (Nat.div_mul_le_self a b).trans ha⟩
    · exact ih _ hrem b hb (hrem.le.trans hb) hnext

theorem run_length (a b : ℕ) : (run a b).2.length = 4 * HostEuclidSteps.steps a b + 1 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hz : b = 0
    · simp [hz,run_zero]
    have hp := Nat.pos_of_ne_zero hz
    rw [run_next a b hz, HostEuclidSteps.steps_succ a b hp]
    simp only [List.length_cons, ih _ (Nat.mod_lt a hp) b]
    omega

/-- The bound includes the final zero test and the quotient, product, and
subtraction at every nonzero divisor. The two-step shrinkage controls the
number of divisions even if the first pair is in increasing order. -/
theorem run_cost (a b B : ℕ) (ha : a ≤ 2^B) (hb : b ≤ 2^B) :
    traceCost (run a b).2 ≤ (4*(2*B+2)+1)*(B+2)^2 := by
  have ht := traceCostBound _ B (run_inputs a b B ha hb)
  rw [run_length] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (HostEuclidSteps.steps_bound a b B hb)) 1))

end Feedback.HostEuclidTrace
