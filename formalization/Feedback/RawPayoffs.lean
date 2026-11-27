import Feedback.RawVolterra
import Feedback.RawConvolutionBridge

/-! The per-column expression that enters the two-time test, expanded on
the actual game. The row anchor cancels at this stage; both nonpositive
initial-transient contributions may be dropped. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.MatrixRun
variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def scaledMaximum (t : ℝ) : ℝ :=
  payoffScale s * WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t))

/-- X, M₂, Y and the linear and quadratic right-hand side of (4.9), before
freezing the future gate. Both inputs to causalPayoff are the column actually
selected by the future observation. -/
def expandedRaw (t : ℝ) (j : Fin n) : ℝ :=
  let Rj := fun i => z.R i j
  let Cj := fun i => z.C i j
  let a := heldSlope c z t
  payoffScale s * (heldRowSignal c z Rj t - causalPayoff c z Rj t) +
    a * scaledMaximum c z t -
    a * payoffScale s * (rowPay z.anchor Cj / 4 + causalPayoff c z Cj t) -
    1/4 - a/5

theorem rawColumnScore_expand (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t : ℝ)
    (ht : t ∈ Icc 0 c.S) (j : Fin n) :
    rawColumnScore c z t j = expandedRaw c z t j -
      payoffScale s * initialTransient c z (fun i => z.R i j) t -
      heldSlope c z t * payoffScale s * initialTransient c z (fun i => z.C i j) t := by
  let Rj := fun i => z.R i j
  let Cj := fun i => z.C i j
  have hr := physicalCenter_expanded c z (by linarith) (by linarith) Rj (fun i => z.Runit i j) t ht
  have hc := physicalCenter_expanded c z (by linarith) (by linarith) Cj (fun i => z.Cunit i j) t ht
  unfold rawColumnScore physicalScore continuousSeparationScore
  dsimp only
  change payoffScale s * (heldRowSignal c z Rj t - rowPay (physicalCenter c z t) Rj +
      heldSlope c z t * (WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) -
      rowPay (physicalCenter c z t) Cj)) - _ - _ + _ = _
  rw [hr,hc]
  unfold expandedRaw scaledMaximum
  dsimp only [Rj,Cj]
  ring

theorem rawColumnScore_le_expanded (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t : ℝ)
    (ht : t ∈ Icc 0 c.S) (j : Fin n) : rawColumnScore c z t j ≤ expandedRaw c z t j := by
  rw [rawColumnScore_expand c z hs hs' t ht j]
  have hi (A : Fin m → Fin n → ℝ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
      0 ≤ initialTransient c z (fun i => A i j) t := by
    unfold initialTransient
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.exp_pos _).le (rowPay_bounds _ _ (z.branchMix k.val k.isLt 0) (fun i => hA i j)).1)
  have hκ := (payoffScale_bounds hs hs').1.le
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (heldSlope_range c z hs hs' t).1 hκ)
    (hi z.C z.Cunit))).trans (sub_le_self _ (mul_nonneg hκ (hi z.R z.Runit)))

end Feedback.MatrixRun
