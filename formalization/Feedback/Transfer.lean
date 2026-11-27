import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Pointwise use of a failed LP and the last step of the cross-round slope bound. -/

namespace Feedback

/-- A historical failed LP forces a lower bound on its feedback payoff
    against the particular column that is optimal at the later center.
    The explicit broken line is `profile` in the finite quadrature module. -/
theorem history_lower {s c z xR qR D : ℝ}
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hz : 0 ≤ z)
    (hc : s/(1-s) ≤ c) (hc' : c ≤ 1/s-5/4)
    (hx : s/4 ≤ xR) (hq : 0 ≤ qR) (hD : D ≤ (3/2)*z)
    (hsep : xR+s+c*(s-D) < qR) :
    s * max 0 (5/4 + min ((99/401)*(1-(250/33)*z))
                            ((500/99-5/4)*(1-(250/33)*z))) ≤ qR := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < 1-s := by linarith
  have hlo : 99/401 ≤ c := by
    apply le_trans ?_ hc
    apply (le_div_iff₀ hs1).2
    linarith
  have hhi : c ≤ 500/99-5/4 := by
    have hinv : 1/s ≤ 500/99 := (div_le_iff₀ hs0).2 (by linarith)
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hgap : s*(1-(250/33)*z) ≤ s-D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hz]
  have hmin : min ((99/401)*(1-(250/33)*z)) ((500/99-5/4)*(1-(250/33)*z))
      ≤ c*(1-(250/33)*z) := by
    by_cases h : 0 ≤ 1-(250/33)*z
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlo h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhi (le_of_not_ge h))
  rcases le_total (5/4 + min ((99/401)*(1-(250/33)*z))
                                ((500/99-5/4)*(1-(250/33)*z))) 0 with h | h
  · simpa [max_eq_left h] using hq
  · rw [max_eq_right h]
    calc
      _ ≤ s*(5/4 + c*(1-(250/33)*z)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hmin _) hs0.le
      _ ≤ xR+s+c*(s-D) := by
        nlinarith [mul_le_mul_of_nonneg_left hgap hc0]
      _ ≤ qR := hsep.le

/-- At the current best column the column regret is zero. The lower bound on
    the center payoff and the ceiling one on feedback payoffs force the cap. -/
theorem cap_from_gain {s anchor c xR qR : ℝ} (hs : 0 < s) (hv : s < anchor)
    (hx : anchor/4 + 3*s/20 ≤ xR) (hq : qR ≤ 1) (hsep : xR+s*(1+c) < qR) :
    c < 1/s-5/4-3/20 := by
  have h : c+5/4+3/20 < 1/s := by
    apply (lt_div_iff₀ hs).2
    linarith
  linarith

end Feedback
