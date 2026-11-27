import Feedback.AlgorithmRun
import Feedback.RationalStage
import Feedback.RationalGateOutput

/-! Rationality of the concrete filter trajectory, using the same selector
for the primal column and dual feedback of each program. A rounded grid
row has rational coordinates even when the row about to be rounded is an
arbitrary real vector. -/

noncomputable section
namespace Feedback.RationalRun
open RationalStage FilterAlgorithm
open scoped BigOperators

variable {m n : ℕ}

private theorem pure_rational (i : Fin m) : RatVector (AlgorithmExit.pureAt i) := by
  refine ⟨AlgorithmExit.pureAt i, ?_⟩
  funext k
  by_cases h : k = i <;> simp [AlgorithmExit.pureAt,h]

theorem grid_rational (D : ℕ) (x : Fin m → ℝ) : RatVector (gridRow D x) := by
  refine ⟨fun i => (gridCount D x (roundedGridIndices D x) i : ℚ) / D, ?_⟩
  funext i
  simp [gridRow]

private theorem anchor_rational {K : ℕ} {a : Fin m → ℝ} {b : Fin K → Fin m → ℝ}
    (ha : RatVector a) (hb : ∀ k, RatVector (b k)) : RatVector (anchoredRows a b) := by
  obtain ⟨u,hu⟩ := ha
  choose v hv using hb
  refine ⟨fun i => u i / 4 + (3/(4*(K : ℚ))) * ∑ k, v k i, ?_⟩
  funext i
  have hc (k : Fin K) : (v k i : ℝ) = b k i := congrFun (hv k) i
  have hq : (u i : ℝ) = a i := congrFun hu i
  simp [anchoredRows, hq, hc]

variable [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- The assertion on the bank is valid even for an arbitrary real solver. -/
theorem bank_rational (R C : Fin m → Fin n → ℝ) (solve : Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ) (t k : ℕ) :
    RatVector (bank R C solve c s anchor t k) := by
  cases t with
  | zero => exact pure_rational _
  | succ t => exact grid_rational _ _

theorem center_rational (R C : Fin m → Fin n → ℝ) (solve : Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ) (ha : RatVector anchor) (t : ℕ) :
    RatVector (center R C solve c s anchor t) :=
  anchor_rational ha (fun k => bank_rational R C solve c s anchor t k.val)

variable (R C : Fin m → Fin n → ℚ)

/-- A rational optimizer at an arbitrary rational center is propagated
through the second LP at the first one’s actual feedback. -/
theorem selected_round_rational (s : ℚ) (x : Fin m → ℝ) (hx : RatVector x) :
    let first := selector R C s x
    let second := selector R C (1/5) (feedbackRow s first.π)
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
      AlgorithmExit.roundOutput (castMatrix R) (castMatrix C) x first second =
        (RationalGateOutput.lit a, RationalGateOutput.lit b) := by
  obtain ⟨u,rfl⟩ := hx
  have hu : RatVector (RationalGateOutput.lit u) := ⟨u,rfl⟩
  have h₁ := selector_rational R C s hu
  have hcast : ((1/5 : ℚ) : ℝ) = 1/5 := by norm_num
  have h₂ : RationalOutputs (selector R C (1/5)
      (feedbackRow s (selector R C s (RationalGateOutput.lit u)).π)) := by
    rw [← hcast]
    exact selector_rational R C (1/5 : ℚ) h₁.feedback
  obtain ⟨q,hq⟩ := h₁.feedback
  obtain ⟨y₁,hy₁⟩ := h₁.y
  obtain ⟨y₂,hy₂⟩ := h₂.y
  exact RationalGateOutput.roundOutput_rational_coordinates s (1/5) R C u
    _ _ q y₁ y₂ hq.symm hy₁.symm hy₂.symm

def outputAt (c : Clock) (s : ℚ) (anchor : Fin m → ℝ) (t : ℕ) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  let x := center (castMatrix R) (castMatrix C) (selector R C) c s anchor t
  let first := selector R C s x
  let second := selector R C (1/5) (feedbackRow s first.π)
  AlgorithmExit.roundOutput (castMatrix R) (castMatrix C) x first second

/-- On every passing round, including the first, the output of the fixed
solver on the actual rounded trajectory is the embedding of a rational
profile whose two maximum real regrets are at most s. -/
theorem pass_returns_rational (c : Clock) (s : ℚ) (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (anchor : Fin m → ℚ) (ha : isRowMix (RationalGateOutput.lit anchor)) (t : ℕ)
    (passed : Pass (castMatrix R) (castMatrix C) (selector R C) c s
      (RationalGateOutput.lit anchor) t) :
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
      outputAt R C c s (RationalGateOutput.lit anchor) t =
          (RationalGateOutput.lit a, RationalGateOutput.lit b) ∧
      AlgorithmExit.eqm s R C a b ∧
      WeightedTest.rowRegret (castMatrix R) (RationalGateOutput.lit a)
        (RationalGateOutput.lit b) ≤ (s : ℝ) ∧
      WeightedTest.colRegret (castMatrix C) (RationalGateOutput.lit a)
        (RationalGateOutput.lit b) ≤ (s : ℝ) := by
  let x := center (castMatrix R) (castMatrix C) (selector R C) c s (RationalGateOutput.lit anchor) t
  have hmx : RatVector x := center_rational _ _ _ _ _ _ ⟨anchor,rfl⟩ _
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast hs
  have hx := FilterAlgorithm.center_mix (castMatrix R) (castMatrix C) (selector R C) c
    (s : ℝ) _ hm hs₀ (hs'.trans (by norm_num)) ha t
  have unit (M : Fin m → Fin n → ℚ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
      ∀ i j, 0 ≤ castMatrix M i j ∧ castMatrix M i j ≤ 1 := by
    intro i j
    change 0 ≤ (M i j : ℝ) ∧ (M i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hM i j).1, by exact_mod_cast (hM i j).2⟩
  obtain ⟨a,b,hab⟩ := selected_round_rational R C s x hmx
  have hout := AlgorithmExit.roundOutput_sound (castMatrix R) (castMatrix C)
    (unit R hR) (unit C hC) x hx hs₀ hs' (by norm_num)
    (selector R C s x) (selector R C (1/5) _) passed
  rw [hab] at hout
  exact ⟨a,b,hab,(RationalGateOutput.eqm_cast_iff s R C a b).mp hout,
    ((AlgorithmExit.eqm_iff_regrets (castMatrix R) (castMatrix C) _ _).mp hout).2.2⟩

/-- The bounded run returns the rational profile of its first passing round. -/
theorem first_pass_returns_rational (c : Clock) (s : ℚ) (hs : 0 < s)
    (hs' : (s : ℝ) ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (anchor : Fin m → ℚ) (ha : isRowMix (RationalGateOutput.lit anchor))
    (h : ∃ t, t < c.T ∧ Pass (castMatrix R) (castMatrix C) (selector R C) c s
      (RationalGateOutput.lit anchor) t) :
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
      output (castMatrix R) (castMatrix C) (selector R C) c s (RationalGateOutput.lit anchor) =
        some (RationalGateOutput.lit a, RationalGateOutput.lit b) ∧
      AlgorithmExit.eqm s R C a b ∧
      WeightedTest.rowRegret (castMatrix R) (RationalGateOutput.lit a)
        (RationalGateOutput.lit b) ≤ (s : ℝ) ∧
      WeightedTest.colRegret (castMatrix C) (RationalGateOutput.lit a)
        (RationalGateOutput.lit b) ≤ (s : ℝ) := by
  classical
  obtain ⟨a,b,hab,hgood⟩ := pass_returns_rational R C c s hs hs' hR hC anchor ha
    (Nat.find h) (Nat.find_spec h).2
  refine ⟨a,b,?_,hgood⟩
  unfold output
  rw [dif_pos h]
  exact congrArg some hab

#print axioms center_rational
#print axioms pass_returns_rational
#print axioms first_pass_returns_rational

end Feedback.RationalRun
