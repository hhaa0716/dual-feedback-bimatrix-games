import Feedback35.Cube.Objective
import Mathlib.Tactic

/-! At the old corner the retuned objective itself has a positive value. -/
noncomputable section
namespace Feedback.Cube.New35.CornerCheck
open scoped BigOperators

private abbrev q : ℝ := 1/4
private abbrev panels (j : Fin 32) := restrictPanel q 0 j (panel q q q j)

private theorem panel_at (j : Fin 32) :
    panels j = ⟨3*(j.val:ℝ)/128, 3*((j.val:ℝ)+1)/128,
      3*(j.val:ℝ)/512, 3*((j.val:ℝ)+1)/512⟩ := by
  have hlo : 0 ≤ (j.val:ℝ) := by positivity
  have hhi : (j.val:ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold panels restrictPanel panel
  rw [gate_eq_one (by norm_num : q ≤ 7/8)]
  dsimp only
  congr 1 <;> simp only [posPart, q, max_def, min_def] <;>
    split_ifs <;> linarith

private theorem normal_le : sumNormal panels ≤ 9 := by
  have h (j : Fin 32) : max (panels j).excessRow (panels j).excessCol ≤ 9*(j.val:ℝ)/512 := by
    rw [panel_at]
    simp only [Panel.excessRow,Panel.excessCol,posPart,max_le_iff]
    have hj : 0 ≤ (j.val:ℝ) := by positivity
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have sj : (∑ j : Fin 32, (j.val:ℝ)) = 496 := by
    exact_mod_cast (show (∑ j : Fin 32, j.val) = 496 by decide)
  unfold sumNormal
  calc
    _ ≤ ∑ j : Fin 32, 9*(j.val:ℝ)/512 := Finset.sum_le_sum fun j _ => h j
    _ = 9*496/512 := by rw [← Finset.sum_div, ← Finset.mul_sum, sj]
    _ ≤ 9 := by norm_num

private theorem shared_zero : min (sumLow panels) (sumHigh panels) = 0 := by
  have hhigh : sumHigh panels = 0 := by
    unfold sumHigh
    apply Finset.sum_eq_zero
    intro j _
    rw [panel_at]
    simp only [Panel.excessCol, posPart]
    have h : 0 ≤ (j.val:ℝ) := by positivity
    rw [max_eq_left (by linarith)]
    rw [mul_zero, min_eq_right (by positivity)]
  rw [hhigh, min_eq_right]
  exact Finset.sum_nonneg fun i _ => le_min
    (mul_nonneg (by norm_num) (by rw [panel_at]; positivity))
    (mul_nonneg (by norm_num) (le_max_left _ _))

private theorem bins : activeBins q = {0} := by
  ext i
  fin_cases i <;> norm_num [activeBins, varianceCap, binStart, posPart,q]

private theorem var_zero : headVariance q q q = 0 := by
  norm_num [headVariance, smallVariance, generalVariance, gate, posPart, q]

theorem corner_exact : finalObjective (1/4) (1/4) (1/4) = 189623/35966720000 := by
  change finalObjective q q q = _
  have htr : trapezoid24 (-(3/4)) 0 = 0 := trapezoid24_nonpositive (by norm_num) (by norm_num)
  have hbase : baseValue q q q = 2664623/35966720000 := by
    unfold baseValue
    rw [var_zero]
    norm_num [baseWithVariance,headAndTail,gate_eq_one (by norm_num : q ≤ 7/8),
      tailBound,tailK,tailRatio,posPart,q,lossA,lossB, htr]
  have hgain : binnedGain q q q = 495/7193344 := by
    unfold binnedGain
    simp only [bins, Finset.inf'_singleton]
    have he : binEnd q 0 = 0 := by norm_num [q,binEnd,varianceCap,posPart,binStart]
    have hs : signedPanelMass q q q = 3/64 := by norm_num [q,signedPanelMass,gate,posPart]
    have hd : binStart (0 : Fin 6).val = 0 := rfl
    unfold binGain
    simp only [he, hd, var_zero, hs, zero_div, Real.sqrt_zero, mul_zero, sub_zero]
    change (1-weightFactor)*max (q/48*sumNormal panels) (posPart (3/64)) +
      weightFactor*lossFactor*(q/48)*min (sumLow panels) (sumHigh panels) + (posPart 0)^2 = _
    rw [shared_zero, max_eq_right (show q/48*sumNormal panels ≤ posPart (3/64) from by
      norm_num [posPart,q] at *; linarith only [normal_le])]
    norm_num [weightFactor,posPart]
  rw [finalObjective_eq_binned (by norm_num : 0 ≤ q), hbase, hgain]
  norm_num

/-- The unconditioned cube at this target contains a violating point. -/
theorem corner_positive : 0 < finalObjective (1/4) (1/4) (1/4) := by
  rw [corner_exact]
  norm_num

#print axioms corner_exact
end Feedback.Cube.New35.CornerCheck
