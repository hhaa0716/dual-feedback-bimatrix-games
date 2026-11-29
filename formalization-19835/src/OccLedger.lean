import Mathlib.Tactic

/-! Scalar end of the local slow-tail estimate. The only input from the game is
the pair of bounds on the same sequence of delayed payoffs and the minimax
bound on the mean of column deficits. The recurrence is closed at step 33. -/

namespace Feedback.Occupancy35

noncomputable section

def target : ℝ := 3967/20000
def odds : ℝ := target/(1-target)
def excessCap : ℝ := 164/10000
def deficitCap : ℝ := 123/2000
def stepError : ℝ := 1/10000
def anchorPoint : ℝ := 4*deficitCap/3
def winnerCap (k : ℕ) : ℝ := 3/4*(1-(1-anchorPoint)^(k+1))

/-- Fixed-security averaging converts a small mean excess slope into a small
mean deficit on current column best responses. -/
theorem security_deficit_cap {B D eta : ℝ} (hB : B ≤ excessCap)
    (hD : D ≤ 1/4 - odds + B)
    (hsec : odds * eta ≤ (1-target)*D + 1/100000000)
    : eta + 1/1000000000 ≤ deficitCap := by
  norm_num [target, odds, excessCap, deficitCap] at *
  linarith

private def lowerValue (k : ℕ) : ℝ :=
  target + 4*odds - 3/4 +
    3/4*(1-anchorPoint)^(k+1) / (4-3*(1-anchorPoint)) -
    (6+2*(k:ℝ)/3)*excessCap - 4*stepError - (4/3)^k/100000

private theorem lowerValue_step (k : ℕ) :
    lowerValue k = target/4 + odds + 3/4*lowerValue (k+1)
      - winnerCap k/4 -
      (1 + (k:ℝ)/6)*excessCap - stepError := by
  unfold lowerValue winnerCap
  rw [pow_succ (1-anchorPoint) (k+1), pow_succ (4/3:ℝ) k]
  push_cast
  unfold anchorPoint deficitCap
  ring

/-- The integrated primary separation pays a center tracking error, a winner
coupling error, a bounded-excess coupling error, and the prehistory mass.
This is the common per-step budget used in the backward induction. -/
theorem recurrence_with_slack {k : ℕ} (hk : k ≤ 32)
    {B C Y bad err Qnext Qnow : ℝ}
    (herr : err ≤ 1/1000000000)
    (hC : C ≤ winnerCap k + 1/1000000000 + (3/4)*((k:ℝ)*err))
    (hY : Y ≤ (1+(k:ℝ)/6)*B + 4*(k:ℝ)*err)
    (hbad : bad ≤ 1/(10:ℝ)^14)
    (hrow : target/4 + odds + 3/4*Qnext - C/4 - Y - 2*bad - 1/1000000000 ≤ Qnow) :
    target/4 + odds + 3/4*Qnext - winnerCap k/4 - (1+(k:ℝ)/6)*B - stepError ≤ Qnow := by
  have hk' : (k:ℝ) ≤ 32 := by exact_mod_cast hk
  have hprod : (k:ℝ)*err ≤ 32/1000000000 := by
    calc
      _ ≤ (k:ℝ)*(1/1000000000) := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  unfold stepError
  linarith only [hC,hY,hbad,hrow,hprod]

/-- Thirty-two consecutive backward inequalities conflict with the pure-column
upper bound. A flat bound of 10⁻⁴ is available separately at every step. -/
theorem no_small_excess_path (Q : ℕ → ℝ)
    (hlast : 0 ≤ Q 33)
    (hfirst : Q 1 ≤ 1-odds + 4*deficitCap/3 + stepError)
    (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ 32 →
      target/4 + odds + 3/4*Q (k+1)
        - winnerCap k/4 -
        (1 + (k:ℝ)/6)*excessCap - stepError ≤ Q k) :
    False := by
  suffices h : lowerValue 1 ≤ Q 1 by
    have hgap : 1-odds + 4*deficitCap/3 + stepError < lowerValue 1 := by
      norm_num [lowerValue, target, odds, anchorPoint, deficitCap, excessCap, stepError]
    exact (not_lt_of_ge (h.trans hfirst)) hgap
  have hind : ∀ n : ℕ, n ≤ 32 → lowerValue (33-n) ≤ Q (33-n) := by
    intro n
    induction n with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        have hend : lowerValue 33 ≤ 0 := by
          norm_num [lowerValue, target, odds, anchorPoint, deficitCap, excessCap, stepError]
        exact hend.trans hlast
    | succ n ih =>
        intro hn
        let k := 33-(n+1)
        have hk : 1 ≤ k := by dsimp [k]; omega
        have hstop : k ≤ 32 := by dsimp [k]; omega
        have hindex : 33-n = k+1 := by dsimp [k]; omega
        have hprev := ih (by omega)
        rw [hindex] at hprev
        change lowerValue k ≤ Q k
        rw [lowerValue_step]
        linarith [hrec k hk hstop]
  exact hind 32 (by decide)

/-- Form in which a trace proof can supply the two integrated inequalities
before replacing its actual excess and deficits by the fixed cutoffs. -/
theorem excess_gt_of_ancestry (Q : ℕ → ℝ) {B D eta : ℝ}
    (hD : D ≤ 1/4 - odds + B)
    (hsec : odds * eta ≤ (1-target)*D + 1/100000000)
    (hlast : 0 ≤ Q 33)
    (hfirst : Q 1 ≤ 1-odds + 4*(eta + 1/1000000000)/3 + stepError)
    (hrec : eta+1/1000000000 ≤ deficitCap →
      ∀ k : ℕ, 1 ≤ k → k ≤ 32 →
      target/4 + odds + 3/4*Q (k+1) -
        winnerCap k/4 -
        (1+(k:ℝ)/6)*B - stepError ≤ Q k) :
    excessCap < B := by
  by_contra! h
  have he := security_deficit_cap h hD hsec
  apply no_small_excess_path Q hlast (by linarith)
  intro k hk hk'
  have hcoef : 0 ≤ 1+(k:ℝ)/6 := by positivity
  linarith [mul_le_mul_of_nonneg_left h hcoef, hrec he k hk hk']

/-- A conversion retaining 95.5% of the discrete excess, even with a further
10⁻⁵ additive loss, suffices for the dyadic continuous-filter floor. -/
theorem tail_floor_of_excess {v B : ℝ} (h : excessCap < B)
    (hv : 1/4+955/1000*B-1/100000 ≤ v) : (17:ℝ)/64 < v := by
  unfold excessCap at h
  linarith

end
end Feedback.Occupancy35
