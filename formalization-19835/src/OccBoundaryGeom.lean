import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The backward offset of a geometric branch is one more than the number
of failed trials. A branch at time zero therefore always enters the prehistory. -/

noncomputable section
namespace Feedback.OccBoundary

theorem geometric_tail {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    (∑' d : ℕ, p*(1-p)^d * (if t < 0+(d+1) then 1 else 0)) = (1-p)^t := by
  let f (d : ℕ) : ℝ := p*(1-p)^d * (if t < 0+(d+1) then 1 else 0)
  have hs : HasSum f ((1-p)^t) := by
    apply (hasSum_nat_add_iff' t).mp
    have hzero : ∑ d ∈ Finset.range t, f d = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hn : ¬ t < 0+(d+1) := by
        have := Finset.mem_range.mp hd
        omega
      simp only [f, if_neg hn, mul_zero]
    rw [hzero, sub_zero]
    have hshift (n : ℕ) : f (n+t) = (p*(1-p)^t)*(1-p)^n := by
      simp only [f, if_pos (show t < 0+(n+t+1) by omega), mul_one, pow_add]
      ring
    simp_rw [hshift]
    have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1)
      (sub_lt_self 1 hp)).mul_left (p*(1-p)^t)
    simpa [show 1-(1-p) = p by ring, mul_comm p ((1-p)^t), mul_assoc,
      hp.ne'] using h
  exact hs.tsum_eq

theorem geometric_markov {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    (1-p)^t ≤ 1/(1+(t:ℝ)*p) := by
  have hm (n : ℕ) : (1-p)^n * (1+(n:ℝ)*p) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hfactor : (1-p)*(1+((n:ℝ)+1)*p) ≤ 1+(n:ℝ)*p := by
        nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg p)]
      rw [Nat.cast_succ, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hfactor (pow_nonneg (sub_nonneg.mpr hp1) _)).trans ih
  exact (le_div_iff₀ (by positivity)).mpr (hm t)

end Feedback.OccBoundary
