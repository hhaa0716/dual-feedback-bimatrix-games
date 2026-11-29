import Feedback.Cube.Objective
import Feedback.HeadPanelIntegrals
import Feedback.HeadEnvelope

/-! The integral saving, evaluated with the final cube's gates, coefficients
and variance intervals. The square-completion credit is displayed separately
because it is paid by a different term of the same head profile. -/
noncomputable section

namespace Feedback.Cube
open MeasureTheory Set
open scoped Interval

private def refinedPanels (z u v e : ℝ) (j : Fin 32) : Panel :=
  restrictPanel z (9/8*gate z/u*Real.sqrt (e/6)) j (panel z u v j)

private theorem panel_coordinates (z u v e : ℝ) (j : Fin 32) :
    let f := gate z
    let l : ℝ := (j.val : ℝ)/32
    let h : ℝ := ((j.val : ℝ)+1)/32
    let p := refinedPanels z u v e j
    p.lowerA = Head.panelAlo f u l e ∧ p.upperA = Head.panelAhi f u h e ∧
    p.lowerD = Head.panelD f u v l ∧ p.upperD = Head.panelD f u v h := by
  intro f l h p
  have peak : 3/4*f = 3*f/4 := by ring
  have span : 3*f/4*u = 3*f*u/4 := by ring
  have start : 3/8*(v-f*u) = 3*(v-f*u)/8 := by ring
  have rad : 9/8*f = 9*f/8 := by ring
  dsimp only [f] at peak span start rad
  dsimp only [p, f, l, h, refinedPanels, restrictPanel, panel, Head.panelAlo, Head.panelAhi,
    Head.panelD, Head.headDL, Head.headS, posPart]
  simp only [peak, span, start, rad, max_assoc, min_assoc]
  exact ⟨True.intro, True.intro, max_comm _ _, max_comm _ _⟩

private theorem panel_costs (z u v e : ℝ) (j : Fin 32) :
    let f := gate z
    let l : ℝ := (j.val : ℝ)/32
    let h : ℝ := ((j.val : ℝ)+1)/32
    let p := refinedPanels z u v e j
    max p.excessRow p.excessCol = Head.panelN f u v l h e ∧
    min (3/4*p.lowerD) (5/4*p.excessRow) = Head.panelLeft f u v l h e ∧
    min (3/4*p.lowerA) (5/4*p.excessCol) = Head.panelRight f u v l h e := by
  intro f l h p
  obtain ⟨ha,hb,hd,he⟩ := panel_coordinates z u v e j
  have hrow : p.excessRow = Head.panelE f u v l h e := by
    change max 0 (p.lowerA-p.upperD) = max _ 0
    rw [show p.lowerA = _ from ha, show p.upperD = _ from he, max_comm]
  have hcol : p.excessCol = Head.panelQ f u v l h e := by
    change max 0 (p.lowerD-p.upperA) = max _ 0
    rw [show p.lowerD = _ from hd, show p.upperA = _ from hb, max_comm]
  have h3 (x : ℝ) : 3/4*x = 3*x/4 := by ring
  have h5 (x : ℝ) : 5/4*x = 5*x/4 := by ring
  simp only [hrow,hcol,show p.lowerA = _ from ha,show p.lowerD = _ from hd,h3,h5]
  exact ⟨rfl,rfl,rfl⟩

private theorem panel_sums (z u v e : ℝ) :
    let p := refinedPanels z u v e
    u/48*sumNormal p = Head.panelSum Head.panelN (gate z) u v e ∧
    u/48*sumLow p = Head.panelSum Head.panelLeft (gate z) u v e ∧
    u/48*sumHigh p = Head.panelSum Head.panelRight (gate z) u v e := by
  intro p
  have factor : u/48 = 2*u/96 := by ring
  rw [factor]
  refine ⟨congrArg (fun t => (2*u/96)*t) ?_, congrArg (fun t => (2*u/96)*t) ?_,
    congrArg (fun t => (2*u/96)*t) ?_⟩
  · apply Finset.sum_congr rfl
    exact fun j _ => (panel_costs z u v e j).1
  · apply Finset.sum_congr rfl
    exact fun j _ => (panel_costs z u v e j).2.1
  · apply Finset.sum_congr rfl
    exact fun j _ => (panel_costs z u v e j).2.2

private theorem signedMass_eq (z u v : ℝ) :
    let f := gate z
    signedPanelMass z u v =
      |4/(9*f)*((Head.headD f u v)^2-(max (Head.headDL f u v) 0)^2)-f*u/4| := by
  intro f
  unfold signedPanelMass Head.headD Head.headDL
  dsimp only
  have h : 3/8*(v-f*u)+3/4*f*u = 3*(v+f*u)/8 := by ring
  have h' : 3/8*(v-f*u) = 3*(v-f*u)/8 := by ring
  dsimp only [f] at h h' ⊢
  rw [h,h',posPart,max_comm]
  congr 1
  have hf : gate z ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (gate_bounds z).1)
  field_simp [hf]

/-- For the variance of this actual head profile, any bin with sufficient
    upper endpoint gives the integrated support saving, apart from its separate
    variance credit. No shared-weight or panel estimate is assumed here. -/
theorem binGain_sub_credit_le {c : ℝ → ℝ} {z u v η : ℝ} (i : Fin 6)
    (hu : 0 < u) (hv : 0 ≤ v)
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ binEnd u i)
    (hη : 1/5 ≤ η) (hη' : η ≤ 4/5) :
    binGain z u v i -
      HeadEnvelope.binDeduction (3*gate z/4*(1/5-ErrorLedger.B .long)) (binStart i.val)
        (headVariance z u v/(1-5*ErrorLedger.B .long)) ≤
    ∫ x in (0:ℝ)..(2/3), c x * (Support.reference (Head.headA (gate z) x)
      (Head.headT c (gate z) u v x) - weightFactor * Support.value η lossFactor
      (Head.headA (gate z) x) (Head.headT c (gate z) u v x)) := by
  let f := gate z
  let e := binEnd u i
  let p := refinedPanels z u v e
  have hf : 0 < f := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (gate_bounds z).1
  obtain ⟨hn,hl,hh⟩ := panel_sums z u v e
  have sj := Head.joint_head_saving (f:=f) (κ:=weightFactor) (b:=lossFactor)
    hf hu hv hc hb hm he hη hη' (by norm_num [weightFactor])
    (by norm_num [weightFactor,lossFactor]) (by norm_num [weightFactor,lossFactor])
  dsimp only at sj
  have hhalf : u/48*min (sumLow p) (sumHigh p) =
      min (Head.panelSum Head.panelLeft f u v e) (Head.panelSum Head.panelRight f u v e) := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ u/48), hl, hh]
  have hpeak : 3/4*f = 3*f/4 := by ring
  have hcredit : (posPart (Real.sqrt (3/4*f*(1/5-ErrorLedger.B .long)*binStart i.val) -
      Real.sqrt (headVariance z u v/(1-5*ErrorLedger.B .long))))^2 =
      HeadEnvelope.binDeduction (3*f/4*(1/5-ErrorLedger.B .long)) (binStart i.val)
        (headVariance z u v/(1-5*ErrorLedger.B .long)) := by
    rw [hpeak, HeadEnvelope.binDeduction, posPart, max_comm]
  unfold binGain
  dsimp only
  change (1-weightFactor)*max (u/48*sumNormal p)
      (posPart (signedPanelMass z u v - f*Real.sqrt (e/32))) +
    weightFactor*lossFactor*(u/48)*min (sumLow p) (sumHigh p) + _ - _ ≤ _
  rw [hcredit, add_sub_cancel_right, mul_assoc (weightFactor*lossFactor), hhalf, hn,
    signedMass_eq, posPart, max_comm 0]
  exact sj

end Feedback.Cube
