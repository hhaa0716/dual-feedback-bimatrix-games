import Feedback35.Cube.Objective
import Feedback.Cube.Interval

/-! The integer leaf acceptance alternatives are direct enclosure, the fallback
saving, or a lower saving on every possibly occupied closed variance bin. -/

namespace Feedback.Cube.New35

def binStartInt (i : Fin 6) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 4294967296
  | 2 => 8589934592
  | 3 => 17179869184
  | 4 => 34359738368
  | _ => 68719476736

theorem binStartInt_exact (i : Fin 6) : Interval.value (binStartInt i) = binStart i.val := by
  fin_cases i <;> norm_num [binStartInt, binStart, Interval.value, Interval.scale]

theorem binStartInt_le_cap {i : Fin 6} {u : ℝ} {cap : ℤ}
    (hc : varianceCap u ≤ Interval.value cap) (hi : binStart i.val ≤ varianceCap u) :
    binStartInt i ≤ cap := by
  have h := hi.trans hc
  rw [← binStartInt_exact i] at h
  unfold Interval.value at h
  have hp : (0 : ℝ) < (Interval.scale : ℝ) := by norm_num [Interval.scale]
  exact_mod_cast (div_le_div_iff_of_pos_right hp).mp h

/-- The last alternative tests all six bins. A bin whose lower boundary is
strictly above the cap is empty throughout the box. Equality keeps the bin. -/
def acceptLeaf (baseUpper fallbackLower cap : ℤ) (binLower : Fin 6 → ℤ) (targetUpper : ℤ) :
    Bool :=
  decide (baseUpper ≤ targetUpper) ||
  decide (baseUpper - fallbackLower ≤ targetUpper) ||
  decide (∀ i : Fin 6, binStartInt i ≤ cap → baseUpper - binLower i ≤ targetUpper)

private theorem value_sub (x y : ℤ) : Interval.value (x-y) = Interval.value x - Interval.value y := by
  simp [sub_eq_add_neg]

/-- Convert a successful integer test into a real pointwise objective bound.
Only the bins actually active at the point need semantic lower enclosures. -/
theorem acceptLeaf_sound {z u v : ℝ} {baseUpper fallbackLower cap limit : ℤ}
    {binLower : Fin 6 → ℤ} (hu : 0 ≤ u)
    (hbase : baseValue z u v ≤ Interval.value baseUpper)
    (hfallback : Interval.value fallbackLower ≤ fallbackGain z u v)
    (hcap : varianceCap u ≤ Interval.value cap)
    (hbin : ∀ i : Fin 6, binStart i.val ≤ varianceCap u →
      Interval.value (binLower i) ≤ binGain z u v i)
    (pass : acceptLeaf baseUpper fallbackLower cap binLower limit = true) :
    finalObjective z u v ≤ Interval.value limit := by
  simp only [acceptLeaf, Bool.or_eq_true, decide_eq_true_eq] at pass
  rcases pass with (hd | hf) | hall
  · exact (finalObjective_le_base hu).trans (hbase.trans (Interval.value_mono hd))
  · have hh := Interval.value_mono hf
    rw [value_sub] at hh
    exact (finalObjective_le_fallback z u v).trans ((sub_le_sub hbase hfallback).trans hh)
  · have hgain : Interval.value baseUpper - Interval.value limit ≤ binnedGain z u v := by
      apply Finset.le_inf'
      intro i hi
      have hi' : binStart i.val ≤ varianceCap u := (Finset.mem_filter.mp hi).2
      have hlim := Interval.value_mono (hall i (binStartInt_le_cap hcap hi'))
      rw [value_sub] at hlim
      linarith [hbin i hi']
    exact (finalObjective_le_binned z u v).trans (by linarith)

end Feedback.Cube.New35
