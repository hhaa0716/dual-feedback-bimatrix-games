import Feedback.AlgorithmRun

/-! Exact endpoint calls in the paper's finite algorithm. This evaluator carries
the finite array of rounded branch rows forward. It asks the reference solver
only after both the target solution and its pure-column candidates have failed.
The trace count charges the selected solution once; its column and feedback row
are reused for every branch. -/
noncomputable section
open scoped BigOperators Classical
namespace Feedback.ExactCallSchedule
open FilterAlgorithm AlgorithmExit WeightedTest

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℝ) (solve : Selector R C) (c : Clock)
variable (s : ℝ) (anchor : Fin m → ℝ)

abbrev Bank (m : ℕ) (c : Clock) := Fin c.K → Fin m → ℝ
abbrev Profile (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def atRound (t : ℕ) : Bank m c := fun k => bank R C solve c s anchor t k.val

def purePass (q : Fin m → ℝ) (j : Fin n) : Prop :=
  psi s (rowRegret R q (pureAt j)) (colRegret C q (pureAt j)) ≤ s

/-- One host step. Left results halt. Right results store the physically rounded
bank for the next step; the same dual row is used by all K updates. -/
def queryRound (b : Bank m c) : ℕ × (Profile m n ⊕ Bank m c) := by
  classical
  let x := anchoredRows anchor b
  let first := solve s x
  let q := feedbackRow s first.π
  exact if first.value ≤ s then (1,.inl (repairedPair s R C x first.y))
    else if hp : ∃ j, purePass R C s q j then
      (1,.inl (repairedPair s R C q (pureAt (Classical.choose hp))))
    else
      let refsol := solve (1/5) q
      if refsol.value ≤ s*(1-1/5)/(1-s) then
        (2,.inl (repairedPair s R C q refsol.y))
      else (2,.inr (fun k => gridRow (c.D m) (mixRows (rate c.h k.val) (b k) q)))

theorem queryRound_calls (b : Bank m c) : (queryRound R C solve c s anchor b).1 ≤ 2 := by
  classical
  simp only [queryRound]
  split_ifs <;> norm_num

def outputAt (t : ℕ) : Profile m n :=
  let x := center R C solve c s anchor t
  let first := solve s x
  let refsol := solve (1/5) (feedbackRow s first.π)
  roundOutput R C x first refsol

/-- The operational round observes exactly the three legacy gates, and its
non-terminating branch is the original bank recurrence. -/
theorem queryRound_transition (t : ℕ) :
    (queryRound R C solve c s anchor (atRound R C solve c s anchor t)).2 =
      (if Pass R C solve c s anchor t then .inl (outputAt R C solve c s anchor t)
       else .inr (atRound R C solve c s anchor (t+1))) := by
  classical
  let x := center R C solve c s anchor t
  let first := solve s x
  let q := feedbackRow s first.π
  let second := solve (1/5) q
  have econ : anchoredRows anchor (atRound R C solve c s anchor t) = x := rfl
  unfold queryRound
  rw [econ]
  change (if first.value ≤ s then _ else if hp : ∃ j, purePass R C s q j then _ else
    if second.value ≤ s*(1-1/5)/(1-s) then _ else _ : ℕ × (Profile m n ⊕ Bank m c)).2 = _
  have gates : Pass R C solve c s anchor t ↔ first.value ≤ s ∨
      (∃ j, purePass R C s q j) ∨ second.value ≤ s*(1-1/5)/(1-s) := Iff.rfl
  by_cases h : first.value ≤ s
  · have pass := gates.mpr (Or.inl h)
    simp only [if_pos h, if_pos pass]
    change _ = Sum.inl (roundOutput R C x first second)
    simp [roundOutput, h]
    rfl
  · by_cases hp : ∃ j, purePass R C s q j
    · have pass := gates.mpr (Or.inr (Or.inl hp))
      simp only [if_neg h, dif_pos hp, if_pos pass]
      change _ = Sum.inl (roundOutput R C x first second)
      unfold purePass at hp
      simp only [roundOutput, if_neg h, dif_pos hp, q]
      rfl
    · by_cases hh : second.value ≤ s*(1-1/5)/(1-s)
      · have pass := gates.mpr (Or.inr (Or.inr hh))
        simp only [if_neg h, dif_neg hp, if_pos hh, if_pos pass]
        change _ = Sum.inl (roundOutput R C x first second)
        unfold purePass at hp
        simp only [roundOutput, if_neg h, dif_neg hp, q]
        rfl
      · have fail : ¬Pass R C solve c s anchor t := by
          exact fun p => ((gates.mp p).resolve_left h).elim hp hh
        simp only [if_neg h, dif_neg hp, if_neg hh, if_neg fail]
        rfl

/-- Run forward from the stored bank, stopping before any later oracle calls. -/
def scan : ℕ → Bank m c → ℕ × Option (Profile m n)
  | 0, _ => (0,none)
  | k+1, b =>
    let step := queryRound R C solve c s anchor b
    match step.2 with
    | .inl pair => (step.1,some pair)
    | .inr b' =>
      let rest := scan k b'
      (step.1+rest.1,rest.2)

theorem scan_calls (fuel : ℕ) (b : Bank m c) :
    (scan R C solve c s anchor fuel b).1 ≤ 2*fuel := by
  induction fuel generalizing b with
  | zero => simp [scan]
  | succ k ih =>
    have bound := queryRound_calls R C solve c s anchor b
    simp only [scan]
    split <;> rename_i z hz
    · simpa using (bound.trans (by omega : 2 ≤ 2*(k+1)))
    · exact (Nat.add_le_add bound (ih z)).trans (by omega)

private theorem scan_first (start j fuel : ℕ) (hj : j < fuel)
    (hp : Pass R C solve c s anchor (start+j))
    (prev : ∀ i < j, ¬Pass R C solve c s anchor (start+i)) :
    (scan R C solve c s anchor fuel (atRound R C solve c s anchor start)).2 =
      some (outputAt R C solve c s anchor (start+j)) := by
  classical
  induction j generalizing start fuel with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    simp only [Nat.add_zero] at hp ⊢
    simp [scan, queryRound_transition, hp]
  | succ j ih =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    have fail : ¬Pass R C solve c s anchor start := by simpa using prev 0 (Nat.succ_pos j)
    simp only [scan, queryRound_transition, if_neg fail]
    have hsum : start + 1 + j = start + (j+1) := by omega
    rw [← hsum]
    apply ih (start+1) k (by omega) (hsum ▸ hp)
    intro i hi
    simpa only [show start+1+i=start+(i+1) by omega] using prev (i+1) (by omega)

private theorem scan_none (start fuel : ℕ)
    (h : ∀ i < fuel, ¬Pass R C solve c s anchor (start+i)) :
    (scan R C solve c s anchor fuel (atRound R C solve c s anchor start)).2 = none := by
  classical
  induction fuel generalizing start with
  | zero => rfl
  | succ k ih =>
    have fail : ¬Pass R C solve c s anchor start := by simpa using h 0 (Nat.succ_pos k)
    simp only [scan, queryRound_transition, if_neg fail]
    apply ih
    intro i hi
    simpa only [show start+1+i=start+(i+1) by omega] using h (i+1) (by omega)

/-- Starting from the paper's first pure action, the operational evaluator
returns precisely the original profile. Including the two initialization games
it makes at most 2 + 2T calls to the paired saddle LP on either orientation. -/
theorem exact_call_schedule :
    let run := scan R C solve c s anchor c.T (atRound R C solve c s anchor 0)
    run.2 = output R C solve c s anchor ∧ 2 + run.1 ≤ 2 + 2*c.T := by
  classical
  dsimp only
  refine ⟨?_, Nat.add_le_add_left (scan_calls R C solve c s anchor c.T _) _⟩
  unfold output
  split_ifs with h
  · have H := scan_first R C solve c s anchor 0 (Nat.find h) c.T (Nat.find_spec h).1
      (by simpa using (Nat.find_spec h).2) (by
        intro i hi hp
        exact Nat.find_min h hi ⟨lt_trans hi (Nat.find_spec h).1, by simpa using hp⟩)
    rw [Nat.zero_add] at H
    exact H
  · apply scan_none
    intro i hi hp
    exact h ⟨i,hi,by simpa using hp⟩

end Feedback.ExactCallSchedule


