import Feedback.ScaleIntegrals
import Feedback.HeadPanels
import Feedback.TailCoordinates

/-! Identify the continuous scale support with the head and tail primitives
of one and the same profile, keeping the paper's endpoint convention. -/
noncomputable section
namespace Feedback.PhysicalCoefficients
open MeasureTheory Set

def profileRow (f x : ℝ) : ℝ := if x ≤ 2/3 then 3/4*f*(1-3*x/2) else 0

def profileColumn (c : ℝ → ℝ) (f x : ℝ) : ℝ :=
  (3/4)*((∫ t in x..1, ScaleIntegrals.gate f t*c t) -
    ScaleIntegrals.gate f x*(∫ t in (0:ℝ)..x, c t))

def profileSupport (c : ℝ → ℝ) (f η b κ x : ℝ) : ℝ :=
  c x*(κ*Support.value η b (profileRow f x) (profileColumn c f x))

theorem continuumSupport_eq {K : ℕ} (A : Fin K → ℝ) (f η b κ x : ℝ) :
    ScaleIntegrals.continuumSupport A f η b κ x =
      profileSupport (ScaleIntegrals.stepProfile A) f η b κ x := rfl

private theorem sub {c : ℝ → ℝ} {l h : ℝ} (hc : IntervalIntegrable c volume 0 1)
    (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) : IntervalIntegrable c volume l h := by
  apply hc.mono_set
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc hl hh

private theorem tail_gate {f : ℝ} {x : ℝ} (hx : (2/3:ℝ) < x) :
    ScaleIntegrals.gate f x = paperTailDensity x := by
  simp only [ScaleIntegrals.gate, if_neg (not_le.mpr hx), paperTailDensity]

private theorem density_cont : ContinuousOn paperTailDensity (uIcc (2/3:ℝ) 1) := by
  rw [uIcc_of_le (by norm_num : (2/3:ℝ) ≤ 1)]
  unfold paperTailDensity
  fun_prop (disch := intro x hx; have h := hx.2; positivity [show 0 < 1-3*x/4 by linarith])

theorem head_coefficients {c : ℝ → ℝ} {f u v x : ℝ}
    (hc : IntervalIntegrable c volume 0 1) (hm : (∫ t in (0:ℝ)..(2/3), c t) = (2/3)*u)
    (hv : TailCoordinates.mass c = v) (hx : x ∈ Icc (0:ℝ) (2/3)) :
    profileRow f x = Head.headA f x ∧ profileColumn c f x = Head.headT c f u v x := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hL : (2/3:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have xx : x ∈ Icc 0 1 := ⟨hx.1,hx.2.trans hL.2⟩
  have hxc := sub hc xx hL
  have tailInt := (sub hc hL h1).continuousOn_mul density_cont
  have headEq : EqOn (fun t => ScaleIntegrals.gate f t*c t)
      (fun t => ((3/4)*f)*c t) (uIoo x (2/3:ℝ)) := by
    rw [uIoo_of_le hx.2]
    intro t ht
    simp only [ScaleIntegrals.gate, if_pos ht.2.le]
  have tailEq : EqOn (fun t => ScaleIntegrals.gate f t*c t)
      (fun t => paperTailDensity t*c t) (uIoo (2/3:ℝ) 1) := by
    rw [uIoo_of_le hL.2]
    intro t ht
    exact congrArg (· * c t) (tail_gate ht.1)
  have sHead : (∫ t in x..(2/3), ScaleIntegrals.gate f t*c t) =
      ((3/4)*f)*(∫ t in x..(2/3), c t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo headEq
  have sTail : (∫ t in (2/3:ℝ)..1, ScaleIntegrals.gate f t*c t) =
      ∫ t in (2/3:ℝ)..1, paperTailDensity t*c t := by
    exact intervalIntegral.integral_congr_uIoo tailEq
  have hsum := (intervalIntegral.integral_add_adjacent_intervals (sub hc h0 xx) hxc).trans hm
  have hgate : ScaleIntegrals.gate f x = (3/4)*f := if_pos hx.2
  refine ⟨?_, ?_⟩
  · rw [profileRow, if_pos hx.2, Head.headA]
    ring
  · unfold profileColumn Head.headT Head.headD
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hxc.const_mul _).congr_uIoo headEq.symm) (tailInt.congr_uIoo tailEq.symm),
      sHead, sTail, hgate]
    unfold TailCoordinates.mass at hv
    linear_combination (9*f/16)*hsum + (3/8)*hv

theorem tail_coefficients {c : ℝ → ℝ} {f u x : ℝ}
    (hc : IntervalIntegrable c volume 0 1) (hm : (∫ t in (0:ℝ)..(2/3), c t) = (2/3)*u)
    (hx : x ∈ Ioc (2/3:ℝ) 1) :
    profileRow f x = 0 ∧ profileColumn c f x = (3/4)*TailCoordinates.signedGain c u x := by
  have hL : (2/3:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have xx : x ∈ Icc 0 1 := ⟨hL.1.trans hx.1.le, hx.2⟩
  have sTail : (∫ t in x..1, ScaleIntegrals.gate f t*c t) =
      ∫ t in x..1, paperTailDensity t*c t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hx.2
    intro t ht
    exact congrArg (· * c t) (tail_gate (hx.1.trans ht.1))
  refine ⟨if_neg (not_le.mpr hx.1), ?_⟩
  unfold profileColumn TailCoordinates.signedGain TailCoordinates.tailSuffix TailCoordinates.headPrefix
  rw [sTail, tail_gate hx.1, ← intervalIntegral.integral_add_adjacent_intervals
    (sub hc (left_mem_Icc.mpr zero_le_one) hL) (sub hc hL xx), hm]
  ring

theorem on_head {c : ℝ → ℝ} {f η b κ u v x : ℝ}
    (hc : IntervalIntegrable c volume 0 1) (hm : (∫ t in (0:ℝ)..(2/3), c t) = (2/3)*u)
    (hv : TailCoordinates.mass c = v) (hx : x ∈ Icc (0:ℝ) (2/3)) :
    profileSupport c f η b κ x = c x*(κ*Support.value η b (Head.headA f x)
      (Head.headT c f u v x)) := by
  obtain ⟨hr,ht⟩ := head_coefficients (f := f) hc hm hv hx
  rw [profileSupport, hr, ht]

theorem on_tail {c : ℝ → ℝ} {f η b κ u x : ℝ}
    (hc : IntervalIntegrable c volume 0 1) (hm : (∫ t in (0:ℝ)..(2/3), c t) = (2/3)*u)
    (hx : x ∈ Ioc (2/3:ℝ) 1) :
    profileSupport c f η b κ x = c x*(κ*Support.value η b 0
      ((3/4)*TailCoordinates.signedGain c u x)) := by
  obtain ⟨hr,ht⟩ := tail_coefficients (f := f) hc hm hx
  rw [profileSupport, hr, ht]

end Feedback.PhysicalCoefficients
