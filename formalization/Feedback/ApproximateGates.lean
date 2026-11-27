import Feedback.ApproximateGateData
import Feedback.ApproximateCandidates

/-! # One executable round at the inner accuracy

The center and reference programs are additive rational oracles. Their
acceptance thresholds include the oracle width. Each accepted pair is
repaired at the published accuracy. If all gates fail, the first dual
separates at the inner accuracy, every pure column fails there and the
reference program separates at the uninflated reference threshold.
-/

namespace Feedback.ApproximateGates
open AlgorithmExit ApproximateEndpoint ApproximateGateData ApproximateCandidates
open RationalGateOutput WeightedTest

def s : ℚ := 39703/200000
def p : ℚ := s-1/2^48
def δ : ℚ := ApproximateGateData.tol
def r : ℚ := 1/5
def b : ℚ := p*(1-r)/(1-p)

private theorem p_unit : 0 ≤ p ∧ p ≤ 1 := by norm_num [p, s]
private theorem r_unit : 0 ≤ r ∧ r ≤ 1 := by norm_num [r]
private theorem p_pos : 0 < p := by norm_num [p, s]
private theorem p_half : p ≤ 1/2 := by norm_num [p, s]
private theorem s_pos : 0 < s := by norm_num [s]
private theorem s_half : s ≤ 1/2 := by norm_num [s]
private theorem p_le_s : p ≤ s := by norm_num [p, s]
private theorem s_le_r : s ≤ r := by norm_num [s,r]
private theorem r_half : r ≤ 1/2 := by norm_num [r]
private theorem center_budget : p+δ ≤ s := by norm_num [p,δ,s,ApproximateGateData.tol]
private theorem ref_budget : b+δ ≤ s*(1-r)/(1-s) := by
  norm_num [b,p,δ,r,s,ApproximateGateData.tol]

structure StepResult (m n : ℕ) where
  q : Fin m → ℚ
  output : Option ((Fin m → ℚ) × (Fin n → ℚ))

variable {m n : ℕ} [NeZero m] [NeZero n]
variable (R C : Fin m → Fin n → ℚ)
variable (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
variable (x : Fin m → ℚ) (hx : mixed x)

local notation "F₁" => solveAt p R C x hR hC hx p_unit
local notation "B₁" => boundsAt p R C x hR hC hx p_unit
local notation "Q₁" => feedbackAt p R C x hR hC hx p_unit
local notation "hQ₁" => mixed_feedbackAt p R C x hR hC hx p_unit p_pos p_half
local notation "F₂" => solveAt r R C Q₁ hR hC hQ₁ r_unit
local notation "B₂" => boundsAt r R C Q₁ hR hC hQ₁ r_unit
local notation "J₁" => pureMinimum p R C Q₁
local notation "U₁" => pureAt (F := ℚ) J₁

/-- The second call sits inside the branch reached after both earlier
tests fail. The returned feedback drives the next filter update. -/
def step : StepResult m n :=
  let first := F₁
  let q := ApproximateEndpoint.feedbackQ first
  { q := q
    output := if first.upper ≤ p+δ then some (fixPair s R C x first.y)
      else
        let y := pureAt (F := ℚ) (pureMinimum p R C q)
        if score p R C q y ≤ p then some (fixPair s R C q y)
        else
          let second := solveAt r R C q hR hC hQ₁ r_unit
          if second.upper ≤ b+δ then some (fixPair s R C q second.y)
          else none }

private theorem step_output :
    (step R C hR hC x hx).output =
      (if (F₁).upper ≤ p+δ then some (fixPair s R C x (F₁).y)
       else if score p R C Q₁ U₁ ≤ p then some (fixPair s R C Q₁ U₁)
       else if (F₂).upper ≤ b+δ then some (fixPair s R C Q₁ (F₂).y)
       else none) := rfl

theorem step_q_mixed : mixed (step R C hR hC x hx).q := hQ₁

noncomputable def firstDual : DualWeights m := (B₁).π

theorem step_q_cast :
    lit (step R C hR hC x hx).q = feedbackRow (p : ℝ) (firstDual R C hR hC x hx) :=
  feedbackAt_cast p R C x hR hC hx p_unit

private theorem none_tests (hf : (step R C hR hC x hx).output = none) :
    p+δ < (F₁).upper ∧ p < score p R C Q₁ U₁ ∧ b+δ < (F₂).upper := by
  rw [step_output] at hf
  by_cases ha : (F₁).upper ≤ p+δ
  · simp only [if_pos ha, reduceCtorEq] at hf
  · by_cases hb : score p R C Q₁ U₁ ≤ p
    · simp only [if_neg ha, if_pos hb, reduceCtorEq] at hf
    · by_cases hc : (F₂).upper ≤ b+δ
      · simp only [if_neg ha, if_neg hb, if_pos hc, reduceCtorEq] at hf
      · exact ⟨lt_of_not_ge ha, lt_of_not_ge hb, lt_of_not_ge hc⟩

theorem step_none_first (hf : (step R C hR hC x hx).output = none) :
    ∀ j, (p : ℝ) < dualScore (p : ℝ) (firstDual R C hR hC x hx)
      (fun i => table R i j) (WeightedTest.base (table R) (lit x) j)
      (WeightedTest.gap (table C) (lit x) j) := by
  apply (B₁).separates
  rw [boundsAt_upper]
  exact_mod_cast (none_tests R C hR hC x hx hf).1

theorem step_none_pure (hf : (step R C hR hC x hx).output = none) (j : Fin n) :
    (p : ℝ) < psi (p : ℝ)
      (rowRegret (table R) (lit (step R C hR hC x hx).q) (pureAt j))
      (colRegret (table C) (lit (step R C hR hC x hx).q) (pureAt j)) := by
  have h := (none_tests R C hR hC x hx hf).2.1.trans_le (pureMinimum_le p R C Q₁ j)
  have h' : (p : ℝ) < ((score p R C Q₁ (pureAt j) : ℚ) : ℝ) := by exact_mod_cast h
  rw [score_cast] at h'
  have hcast : lit (pureAt (F := ℚ) j) = pureAt j := by
    ext k
    by_cases hkj : k = j <;> simp [pureAt, lit, hkj]
  rwa [hcast] at h'

theorem step_none_reference (hf : (step R C hR hC x hx).output = none) :
    ∀ w : EndpointSaddle (1/5) (table R) (WeightedTest.base (table R) (lit (step R C hR hC x hx).q))
      (WeightedTest.gap (table C) (lit (step R C hR hC x hx).q)),
      (b : ℝ) < psi (1/5) (rowRegret (table R) (lit (step R C hR hC x hx).q) w.y)
        (colRegret (table C) (lit (step R C hR hC x hx).q) w.y) := by
  have hr : (r : ℝ) = 1/5 := by norm_num [r]
  rw [← hr]
  intro w
  apply (B₂).exact_reference_score (by norm_num [r]) (by norm_num [r])
    (table R) (table C) (lit Q₁) _ w
  rw [boundsAt_upper]
  exact_mod_cast (none_tests R C hR hC x hx hf).2.2

/-- The reference LP's actual single dual weight works on every column,
with the uninflated inner threshold b. -/
theorem step_none_common (hf : (step R C hR hC x hx).output = none) :
    ∃ η : ℝ, (1/5 : ℝ) ≤ η ∧ η ≤ 1-1/5 ∧ ∀ j,
      (1-η)*WeightedTest.base (table R) (lit (step R C hR hC x hx).q) j +
        η*WeightedTest.base (table C) (lit (step R C hR hC x hx).q) j < 1-(b : ℝ) := by
  have unit (M : Fin m → Fin n → ℚ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
      ∀ i j, 0 ≤ table M i j ∧ table M i j ≤ 1 := by
    intro i j
    change 0 ≤ (M i j : ℝ) ∧ (M i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hM i j).1, by exact_mod_cast (hM i j).2⟩
  have hupper : (b : ℝ)+(δ : ℝ) < (B₂).upper := by
    rw [boundsAt_upper]
    exact_mod_cast (none_tests R C hR hC x hx hf).2.2
  have hsep := failed_reference (table R) (table C) (lit Q₁) B₂
    (unit R hR) (unit C hC) (by norm_num [r]) (by norm_num [r])
    ((mixed_cast_iff Q₁).2 hQ₁) hupper
  refine ⟨dualWeight (r : ℝ) (B₂).π, ?_⟩
  rw [show (step R C hR hC x hx).q = Q₁ from rfl]
  simpa only [show (r : ℝ) = 1/5 by norm_num [r]] using hsep

private theorem score_of_upper (w : ℚ) (hw : 0 ≤ w ∧ w ≤ 1) (hw' : w ≤ 1/2)
    (t : ℚ) (accepted : (solveAt w R C x hR hC hx hw).upper ≤ t) :
    score w R C x (solveAt w R C x hR hC hx hw).y ≤ t := by
  let z := boundsAt w R C x hR hC hx hw
  have hu : z.upper ≤ (t : ℝ) := by
    rw [show z.upper = _ from boundsAt_upper w R C x hR hC hx hw]
    exact_mod_cast accepted
  have hwHalf : (w : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hw'
  have hp := (psi_le_iff_all_endpoint_rows (by exact_mod_cast hw.1 : (0 : ℝ) ≤ (w : ℝ))
    (by simpa using hwHalf) (table R) (table C) (lit x) z.y z.y_mix (t : ℝ)).2 (z.passes hu)
  rw [show z.y = _ from boundsAt_y w R C x hR hC hx hw, ← score_cast] at hp
  exact_mod_cast hp

theorem step_sound {z : (Fin m → ℚ) × (Fin n → ℚ)}
    (hz : (step R C hR hC x hx).output = some z) :
    eqm s R C z.1 z.2 ∧ rowRegret (table R) (lit z.1) (lit z.2) ≤ (s : ℝ) ∧
      colRegret (table C) (lit z.1) (lit z.2) ≤ (s : ℝ) := by
  suffices h : eqm s R C z.1 z.2 by
    have hr := (eqm_cast_iff s R C z.1 z.2).mpr h
    exact ⟨h, ((eqm_iff_regrets (table R) (table C) _ _).mp hr).2.2⟩
  rw [step_output] at hz
  by_cases ha : (F₁).upper ≤ p+δ
  · simp only [if_pos ha, Option.some.injEq] at hz
    subst z
    apply fixed_sound s R C hR hC x (F₁).y hx ⟨(F₁).y_nonneg, (F₁).y_sum⟩ s_pos s_half
    exact (score_antitone p_le_s R C x (F₁).y).trans
      ((score_of_upper R C hR hC x hx p p_unit p_half _ ha).trans center_budget)
  · by_cases hb : score p R C Q₁ U₁ ≤ p
    · simp only [if_neg ha, if_pos hb, Option.some.injEq] at hz
      subst z
      apply fixed_sound s R C hR hC Q₁ U₁ hQ₁ (pure_mixed _) s_pos s_half
      exact (score_antitone p_le_s R C Q₁ U₁).trans (hb.trans p_le_s)
    · by_cases hc : (F₂).upper ≤ b+δ
      · simp only [if_neg ha, if_neg hb, if_pos hc, Option.some.injEq] at hz
        subst z
        have hy : mixed (F₂).y := ⟨(F₂).y_nonneg, (F₂).y_sum⟩
        apply fixed_sound s R C hR hC Q₁ (F₂).y hQ₁ hy s_pos s_half
        apply score_reference s_le_r r_half R C Q₁ (F₂).y hQ₁ hy
        exact (score_of_upper R C hR hC Q₁ hQ₁ r r_unit r_half _ hc).trans ref_budget
      · simp only [if_neg ha, if_neg hb, if_neg hc, reduceCtorEq] at hz

#print axioms step_sound
#print axioms step_none_first
#print axioms step_none_pure
#print axioms step_none_reference

end Feedback.ApproximateGates
