import HostCost.HostRepairMix

/-! Metered choice of the row repair, column repair, or original strategy pair. -/
namespace Feedback.HostCandidateCost
open HostEndpointCost ApproximateMeter ApproximatePrimitives
variable {m n : ℕ}

def chooseRepair (u v w : ℤ) (x : Strategy m) (y : Strategy n) (i : Fin m) (j : Fin n) :
    Charged (Strategy m × Strategy n) :=
  let rowTest := op .lt u v
  if rowTest.value = 1 then
    let a := mixPure u v x i
    ⟨(a.value,y),rowTest.ticks+a.ticks⟩
  else
    let colTest := op .lt u w
    if colTest.value = 1 then
      let b := mixPure u w y j
      ⟨(x,b.value),rowTest.ticks+colTest.ticks+b.ticks⟩
    else
      ⟨(x,y),rowTest.ticks+colTest.ticks⟩

theorem chooseRepair_value (u v w : ℤ) (x : Strategy m) (y : Strategy n) (i : Fin m) (j : Fin n) :
    (chooseRepair u v w x y i j).value =
      if u < v then ((mixPure u v x i).value,y)
      else if u < w then (x,(mixPure u w y j).value) else (x,y) := by
  by_cases hr : u < v
  · simp [chooseRepair, eval, hr]
  · by_cases hc : u < w <;> simp [chooseRepair, eval, hr, hc]

def choiceCost (m n W B : ℕ) : ℕ :=
  2*(W+2)^2 + mixPureCost m W B + mixPureCost n W B

theorem chooseRepair_resources (u v w : ℤ) (x : Strategy m) (y : Strategy n)
    (i : Fin m) (j : Fin n) (W B : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : Valid x) (hy : Valid y)
    (bu : u ≤ (2:ℤ)^W) (bv : v ≤ (2:ℤ)^W) (bw : w ≤ (2:ℤ)^W)
    (bx : x.den ≤ (2:ℤ)^B) (by' : y.den ≤ (2:ℤ)^B) :
    (chooseRepair u v w x y i j).ticks ≤ choiceCost m n W B ∧
    Valid (chooseRepair u v w x y i j).value.1 ∧ Valid (chooseRepair u v w x y i j).value.2 ∧
    (chooseRepair u v w x y i j).value.1.den ≤ (2:ℤ)^(W+B) ∧
    (chooseRepair u v w x y i j).value.2.den ≤ (2:ℤ)^(W+B) := by
  have cu : |u| ≤ (2:ℤ)^W := (abs_of_nonneg hu).le.trans bu
  have cv : |v| ≤ (2:ℤ)^W := (abs_of_nonneg hv).le.trans bv
  have cw : |w| ≤ (2:ℤ)^W := (abs_of_nonneg hw).le.trans bw
  have rCost := costBound_of_abs .lt u v W cu cv
  have cCost := costBound_of_abs .lt u w W cu cw
  have widen : (2:ℤ)^B ≤ 2^(W+B) := pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hr : u < v
  · have vpos := hu.trans_lt hr
    have hcost := mixPure_ticks u v x i W B hu hr.le vpos hx bv bx
    have hvalid := mixPure_valid u v x i hu hr.le vpos hx
    have hwidth := (mixPure_width u v x i W B hu hr.le vpos hx bv bx).1
    simp [chooseRepair, eval, hr]
    exact ⟨by unfold choiceCost; omega, hvalid, hy, hwidth, by'.trans widen⟩
  · by_cases hc : u < w
    · have wpos := hu.trans_lt hc
      have hcost := mixPure_ticks u w y j W B hu hc.le wpos hy bw by'
      have hvalid := mixPure_valid u w y j hu hc.le wpos hy
      have hwidth := (mixPure_width u w y j W B hu hc.le wpos hy bw by').1
      simp [chooseRepair, eval, hr, hc]
      exact ⟨by unfold choiceCost; omega, hx, hvalid, bx.trans widen, hwidth⟩
    · simp [chooseRepair, eval, hr, hc]
      exact ⟨by unfold choiceCost; omega, hx, hy, bx.trans widen, by'.trans widen⟩

#print axioms chooseRepair_value
#print axioms chooseRepair_resources

end Feedback.HostCandidateCost
