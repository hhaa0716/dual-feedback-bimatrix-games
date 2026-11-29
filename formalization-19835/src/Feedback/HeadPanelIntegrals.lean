import Feedback.HeadPanelSaving
import Feedback.HeadPartition

/-! Actual head integrals dominate the 32 jointly computed panel sums. -/
noncomputable section
namespace Feedback.Head
open Set MeasureTheory

def panelSum (cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (f u v e : ℝ) : ℝ :=
  (2*u/96)*∑ i : Fin 32, cost f u v ((i.val:ℝ)/32) (((i.val:ℝ)+1)/32) e

/-- Integrate a continuous coefficient cost against the original profile and
its own equal-mass cuts. The endpoint bounds are computed from this profile. -/
private theorem panel_sum_le {c : ℝ → ℝ} {f u v e : ℝ} (hf : 0 < f) (hu : 0 < u)
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ e)
    (cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hp : ∀ l h a t, a ∈ Icc (panelAlo f u l e) (panelAhi f u h e) →
      max t 0 ∈ Icc (panelD f u v l) (panelD f u v h) → cost f u v l h e ≤ F a t) :
    panelSum cost f u v e ≤ ∫ x in (0:ℝ)..(2/3), c x*F (headA f x) (headT c f u v x) := by
  let q := equalMassCuts (by norm_num : (0:ℝ) < 2/3) hc (fun y hy => (hb y hy).1)
  have hA : Continuous (headA f) := continuous_const.sub (continuous_const.mul continuous_id)
  have hT : ContinuousOn (headT c f u v) (uIcc 0 (2/3)) :=
    continuousOn_const.sub (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval'
      hc left_mem_uIcc))
  have hK : ContinuousOn (fun x => F (headA f x) (headT c f u v x)) (uIcc 0 (2/3)) :=
    hF.comp_continuousOn (hA.continuousOn.prodMk hT)
  have hi := hc.mul_continuousOn hK
  let w := fun i : Fin 32 => cost f u v ((i.val:ℝ)/32) (((i.val:ℝ)+1)/32) e
  have H := q.panel_lower_sum hc hi w (by
    intro i x hx
    let l : ℝ := (i.val:ℝ)/32
    let h : ℝ := ((i.val:ℝ)+1)/32
    have ih : (i.val:ℝ)+1 ≤ 32 := by exact_mod_cast i.isLt
    have i0 := Nat.cast_nonneg (α:=ℝ) i.val
    have hl : l ∈ Icc 0 1 := ⟨by dsimp [l]; positivity, by dsimp [l]; linarith⟩
    have hh : h ∈ Icc 0 1 := ⟨by dsimp [h]; positivity, by dsimp [h]; linarith⟩
    have hfull : x ∈ Icc 0 (2/3) := ⟨(q.mem h hh).1.trans hx.1, hx.2.trans (q.mem l hl).2⟩
    have hlaw (p : ℝ) : headD f u v - (9*f/8)*(1-p)*prefixMass c (2/3) =
        headDL f u v + p*headS f u := by unfold prefixMass; rw [hm]; unfold headD headDL headS; ring
    have ht := q.coefficient_mem (D:=headD f u v) hc (fun y hy => (hb y hy).1)
      (show 0 ≤ 9*f/8 by positivity) hl hh hx
    rw [hlaw, hlaw] at ht
    obtain ⟨ba,bt⟩ := panel_coefficients hf hu hfull hc hb hm he ht
    change w i*c x ≤ c x*F _ _
    rw [mul_comm (c x)]
    exact mul_le_mul_of_nonneg_right (hp l h _ _ ba bt) (by linarith [(hb x hfull).1]))
  have hu' : 3/2*prefixMass c (2/3) = u := by unfold prefixMass; rw [hm]; ring
  rw [hu', ← Finset.sum_mul] at H
  unfold panelSum
  simpa only [mul_comm (2*u/96),w] using H

/-- Simultaneous bounds for the absolute gap and both alternatives for the
single shared separating weight. The three sums use the same profile and bin. -/
theorem integrated_panel_costs {c : ℝ → ℝ} {f u v e : ℝ} (hf : 0 < f) (hu : 0 < u)
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ e) :
    panelSum panelN f u v e ≤ (∫ x in (0:ℝ)..(2/3),
      c x*|max (headA f x) 0-max (headT c f u v x) 0|) ∧
    panelSum panelLeft f u v e ≤ (∫ x in (0:ℝ)..(2/3),
      c x*Support.gainLeft (headA f x) (headT c f u v x)) ∧
    panelSum panelRight f u v e ≤ (∫ x in (0:ℝ)..(2/3),
      c x*Support.gainRight (headA f x) (headT c f u v x)) := by
  refine ⟨panel_sum_le hf hu hc hb hm he panelN (fun a t => |max a 0-max t 0|)
    (by fun_prop) (fun _ _ _ _ ha ht => (panel_costs_of_enclosures ha ht).1), ?_, ?_⟩
  · exact panel_sum_le hf hu hc hb hm he panelLeft Support.gainLeft
      (by unfold Support.gainLeft; fun_prop) (fun _ _ _ _ ha ht => (panel_costs_of_enclosures ha ht).2.1)
  · exact panel_sum_le hf hu hc hb hm he panelRight Support.gainRight
      (by unfold Support.gainRight Support.gainLeft; fun_prop)
      (fun _ _ _ _ ha ht => (panel_costs_of_enclosures ha ht).2.2)


/-- The joint gain deducted in Appendix B, valid for every admissible upper
variance endpoint e. One and the same separating weight applies on all panels. -/
theorem joint_head_saving {c : ℝ → ℝ} {f u v e η b κ : ℝ}
    (hf : 0 < f) (hu : 0 < u) (hv : 0 ≤ v)
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ e)
    (hη : 1/5 ≤ η) (hη' : η ≤ 4/5) (hk : κ ≤ 1) (hkb : 0 ≤ κ*b)
    (hcal : κ*(2-5*b/4)=7/4) :
    let A := headA f
    let T := headT c f u v
    let Z := |4/(9*f)*((headD f u v)^2-(max (headDL f u v) 0)^2)-f*u/4|
    (1-κ)*max (panelSum panelN f u v e) (max (Z-f*Real.sqrt (e/32)) 0) +
      κ*b*min (panelSum panelLeft f u v e) (panelSum panelRight f u v e) ≤
    ∫ x in (0:ℝ)..(2/3), c x*(Support.reference (A x) (T x)-κ*Support.value η b (A x) (T x)) := by
  intro A T Z
  let N := fun x => |max (A x) 0-max (T x) 0|
  let G := fun x => Support.reference (A x) (T x)-κ*Support.value η b (A x) (T x)
  have hL : (0:ℝ) ≤ 2/3 := by norm_num
  have hA : Continuous A := continuous_const.sub (continuous_const.mul continuous_id)
  have hT : ContinuousOn T (uIcc 0 (2/3)) :=
    continuousOn_const.sub (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval'
      hc left_mem_uIcc))
  have hAc : ContinuousOn A (uIcc 0 (2/3)) := hA.continuousOn
  have hNi : IntervalIntegrable (fun x => c x*N x) volume 0 (2/3) := hc.mul_continuousOn
    (by dsimp [N]; fun_prop)
  have hGi : IntervalIntegrable (fun x => c x*G x) volume 0 (2/3) := hc.mul_continuousOn
    (by dsimp [G,Support.reference,Support.value]; fun_prop)
  obtain ⟨hn,hl,hr⟩ := integrated_panel_costs hf hu hc hb hm he
  have hz' := headmass hf hu.le hv hc hb hm
  let I := ∫ y in (0:ℝ)..(2/3), (c y-u)^2
  change max (Z-f*Real.sqrt (I/32)) 0 ≤ (∫ x in (0:ℝ)..(2/3), c x*|A x-max (T x) 0|) at hz'
  have hz : max (Z-f*Real.sqrt (e/32)) 0 ≤ ∫ x in (0:ℝ)..(2/3), c x*N x := by
    refine (max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 32))) hf.le) _)).trans
      (hz'.trans_eq ?_)
    apply intervalIntegral.integral_congr
    intro x hx
    have ht : x ≤ 2/3 := (show x ∈ Icc 0 (2/3) by simpa [uIcc_of_le hL] using hx).2
    have hax : 0 ≤ A x := by
      change 0 ≤ 3*f/4-(9*f/8)*x
      nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr ht)]
    simp only [N,max_eq_left hax]
  have hbound := mul_le_mul_of_nonneg_left (max_le hn hz) (sub_nonneg.mpr hk)
  let JL := panelSum panelLeft f u v e
  let JR := panelSum panelRight f u v e
  have side (F : ℝ → ℝ) (hi : IntervalIntegrable (fun x => c x*F x) volume 0 (2/3))
      (hj : min JL JR ≤ ∫ x in (0:ℝ)..(2/3), c x*F x)
      (hs : ∀ x, (1-κ)*N x+κ*b*F x ≤ G x) :
      (1-κ)*max (panelSum panelN f u v e) (max (Z-f*Real.sqrt (e/32)) 0) +
        κ*b*min JL JR ≤ ∫ x in (0:ℝ)..(2/3), c x*G x := by
    have hpt := intervalIntegral.integral_mono_on hL
      ((hNi.const_mul (1-κ)).add (hi.const_mul (κ*b))) hGi (fun x hx => by
        have hh := mul_le_mul_of_nonneg_left (hs x) (show 0 ≤ c x by linarith [(hb x hx).1])
        change (1-κ)*(c x*N x)+(κ*b)*(c x*F x) ≤ c x*G x
        linarith only [hh])
    rw [intervalIntegral.integral_add (hNi.const_mul _) (hi.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hpt
    exact (add_le_add hbound (mul_le_mul_of_nonneg_left hj hkb)).trans hpt
  rcases le_total η (1/2) with hh | hh
  · exact side (fun x => Support.gainLeft (A x) (T x)) (hc.mul_continuousOn
      (by unfold Support.gainLeft; fun_prop)) ((min_le_left _ _).trans hl)
      (fun x => Support.saving_left hη hh hkb hcal _ _)
  · exact side (fun x => Support.gainRight (A x) (T x)) (hc.mul_continuousOn
      (by unfold Support.gainRight Support.gainLeft; fun_prop)) ((min_le_right _ _).trans hr)
      (fun x => Support.saving_right hh hη' hkb hcal _ _)


end Feedback.Head


