import Feedback.ApproximateCube

/-! Counts the two security solves, visited center solves and reached
reference solves on the same execution of the additive rational game solver.
The three exit tests reuse the first endpoint's dual feedback. -/
namespace Feedback.ApproximateCalls
open ApproximateRun ApproximateCandidates ApproximateGateData ApproximateEndpoint
open ApproximateGates AlgorithmExit RationalGateOutput WeightedTest

set_option compiler.extract_closed false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1500
attribute [local irreducible] solveAt fixPair score pureMinimum feedbackQ
  ApproximateRun.center ApproximateRun.update ApproximateRun.security Clock.T

variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem inner_unit : 0 ≤ p ∧ p ≤ 1 := by norm_num [p, s]
private theorem ref_unit : 0 ≤ r ∧ r ≤ 1 := by norm_num [r]

/-- The first component of the outcome pair is the number of reference
solves. The call at the center has already happened on every branch. -/
def round (g : Game m n) (x : Row m) : Row m × (ℕ × Option (Pair m n)) :=
  let first := solveAt p g.R g.C x.1 g.hR g.hC x.2 inner_unit
  let q : Fin m → ℚ := feedbackQ (p:=p) (R:=g.R) (base:=baseQ g.R x.1) (gap:=gapQ g.C x.1) first
  have hq : mixed q := mixed_feedbackAt p g.R g.C x.1 g.hR g.hC x.2 inner_unit
    (by norm_num [p,s]) (by norm_num [p,s])
  let outcome : ℕ × Option (Pair m n) :=
    if first.upper ≤ p+δ then (0,some (fixPair s g.R g.C x.1 first.y))
    else
      let y := pureAt (F := ℚ) (pureMinimum p g.R g.C q)
      if score p g.R g.C q y ≤ p then (0,some (fixPair s g.R g.C q y))
      else
        let second := solveAt r g.R g.C q g.hR g.hC hq ref_unit
        (1,if second.upper ≤ b+δ then some (fixPair s g.R g.C q second.y) else none)
  (⟨q,hq⟩,outcome)

theorem round_feedback (g : Game m n) (x : Row m) :
    (round g x).1 = ApproximateRun.feedback g x := rfl

theorem round_output (g : Game m n) (x : Row m) :
    (round g x).2.2 = (stage g x).output := by
  simp only [round,stage,ApproximateGates.step]
  split_ifs <;> rfl

theorem round_references (g : Game m n) (x : Row m) : (round g x).2.1 ≤ 1 := by
  simp only [round]
  split_ifs <;> first | exact Nat.zero_le 1 | exact le_rfl

structure Result (m n : ℕ) where
  rounds : ℕ
  references : ℕ
  output : Option (Pair m n)

/-- Each game has two initialization solves, then one per visited round
and one more whenever both earlier exit tests fail. -/
def Result.calls (z : Result m n) := 2 + z.rounds + z.references

def loop (g : Game m n) (c : Clock) (a : Row m) : ℕ → Bank m → Result m n
  | 0, _ => ⟨0,0,none⟩
  | fuel+1, bank =>
    let z := round g (center c a bank)
    match z.2.2 with
    | some xy => ⟨1,z.2.1,some xy⟩
    | none =>
      let tail := loop g c a fuel (update c bank z.1)
      ⟨1+tail.rounds,z.2.1+tail.references,tail.output⟩

theorem loop_output (g : Game m n) (c : Clock) (a : Row m) (fuel : ℕ) (bank : Bank m) :
    (loop g c a fuel bank).output = ApproximateRun.loop g c a fuel bank := by
  induction fuel generalizing bank with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop,ApproximateRun.loop,round_output,round_feedback]
    cases h : (stage g (center c a bank)).output with
    | some xy => rfl
    | none => exact ih _

theorem loop_bounds (g : Game m n) (c : Clock) (a : Row m) (fuel : ℕ) (bank : Bank m) :
    (loop g c a fuel bank).rounds ≤ fuel ∧
    (loop g c a fuel bank).references ≤ (loop g c a fuel bank).rounds := by
  induction fuel generalizing bank with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ fuel ih =>
    have h := round_references g (center c a bank)
    simp only [loop]
    split
    · exact ⟨by change 1 ≤ fuel+1; omega,h⟩
    · obtain ⟨h₁,h₂⟩ := ih (update c bank (round g (center c a bank)).1)
      exact ⟨by dsimp only; omega,by dsimp only; omega⟩

def filter (g : Game m n) (c : Clock) (a : Row m) : Result m n :=
  loop g c a (ApproximateGrid.qT c) initialBank

theorem filter_output (g : Game m n) (c : Clock) (a : Row m) :
    (filter g c a).output = ApproximateRun.filter g c a := loop_output _ _ _ _ _

theorem filter_bounds (g : Game m n) (c : Clock) (a : Row m) :
    (filter g c a).rounds ≤ c.T ∧ (filter g c a).references ≤ (filter g c a).rounds := by
  simpa only [filter, ApproximateGrid.qT_eq] using loop_bounds g c a (ApproximateGrid.qT c) initialBank

def dispatchOn (c : Clock) (g : Game m n) (row : ApproximateLP.Certificate g.R error)
    (col : ApproximateLP.Certificate g.flip.R error) : Result m n :=
  if s < row.upper then
    filter g c ⟨row.x,row.x_nonneg,row.x_sum⟩
  else if s < col.upper then
    let z := filter g.flip c ⟨col.x,col.x_nonneg,col.x_sum⟩
    ⟨z.rounds,z.references,z.output.map Prod.swap⟩
  else ⟨0,0,some (col.y,row.y)⟩

abbrev dispatch (g : Game m n) := dispatchOn Clock.long g

/-- One stored pair of payoff tables, two cached security certificates, and
at most one oriented filtering run. -/
def solve (g : Game m n) : Result m n :=
  let a := g.store
  dispatch a (security a.R a.hR) (security a.flip.R a.flip.hR)

theorem output_eq (g : Game m n) : (solve g).output = ApproximateRun.solve g := by
  simp only [solve,ApproximateRun.solve,dispatch,dispatchOn,ApproximateRun.dispatch]
  split_ifs <;> simp only [filter_output]

private theorem dispatchOn_bounds (c : Clock) (a : Game m n) (row : ApproximateLP.Certificate a.R error)
    (col : ApproximateLP.Certificate a.flip.R error) :
    (dispatchOn c a row col).rounds ≤ c.T ∧
    (dispatchOn c a row col).references ≤ (dispatchOn c a row col).rounds := by
  by_cases hr : s < row.upper
  · simpa only [dispatchOn,if_pos hr] using
      filter_bounds a c ⟨row.x,row.x_nonneg,row.x_sum⟩
  · by_cases hc : s < col.upper
    · simpa only [dispatchOn,if_neg hr,if_pos hc] using
        filter_bounds a.flip c ⟨col.x,col.x_nonneg,col.x_sum⟩
    · simp only [dispatchOn,if_neg hr,if_neg hc]
      exact ⟨Nat.zero_le _,le_rfl⟩

omit [NeZero m] [NeZero n] in
private theorem bound_of_counts (z : Result m n) (T : ℕ)
    (h : z.rounds ≤ T ∧ z.references ≤ z.rounds) :
    z.references ≤ z.rounds ∧ z.rounds ≤ T ∧ z.calls ≤ 2+2*T :=
  ⟨h.2,h.1,by unfold Result.calls; omega⟩

theorem call_bounds (g : Game m n) :
    (solve g).references ≤ (solve g).rounds ∧ (solve g).rounds ≤ Clock.long.T ∧
    (solve g).calls ≤ 2+2*Clock.long.T :=
  bound_of_counts _ _ (dispatchOn_bounds Clock.long g.store (security g.store.R g.store.hR)
    (security g.store.flip.R g.store.flip.hR))
/-- Uniform guarantee for the actual early-stopping execution, given
exclusion of failed trajectories at the inner threshold. -/
theorem all_games (exclude : ExcludeAtInner) (g : Game m n) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), (solve g).output = some (x,y) ∧
      (solve g).calls ≤ 2+2*Clock.long.T ∧ eqm (39703/200000) g.R g.C x y ∧
      rowRegret (table g.R) (lit x) (lit y) ≤ (39703/200000 : ℝ) ∧
      colRegret (table g.C) (lit x) (lit y) ≤ (39703/200000 : ℝ) := by
  obtain ⟨x,y,hout,he,hr,hc⟩ := ApproximateRun.all_games exclude g
  exact ⟨x,y,(output_eq g).trans hout,(call_bounds g).2.2,he,hr,hc⟩

theorem all_games_of_cube (cube : ∀ z : CubeCover.Point, CubeCover.InsideCube z →
    Cube.finalObjective z.z z.u z.v ≤ -1/1000000) (g : Game m n) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), (solve g).output = some (x,y) ∧
      (solve g).calls ≤ 2+2*Clock.long.T ∧ eqm (39703/200000) g.R g.C x y ∧
      rowRegret (table g.R) (lit x) (lit y) ≤ (39703/200000 : ℝ) ∧
      colRegret (table g.C) (lit x) (lit y) ≤ (39703/200000 : ℝ) :=
  all_games (ApproximateRun.exclusion_of_cube cube) g

#print axioms round_output
#print axioms output_eq
#print axioms call_bounds
#print axioms all_games_of_cube

end Feedback.ApproximateCalls







