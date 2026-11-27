import Feedback.RawBankNesting
import Feedback.PaperMoments
import Feedback.DecouplingRowPhysical
import Feedback.DecouplingColumnE2

/-! Identification of both reordered payoff contributions with the signed
row and column kernels. The statement spells out the pre-swap terms and
the observer's score, so both sides reduce to the paper definitions. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun
open Decoupling DecouplingColumn

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- The same column at observation t and the same held row at source v
occur in both terms. No measurability of a column selector is needed until
one subsequently integrates over observations. -/
theorem raw_payoffs_eq_observed (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (t : ℝ) (ht : t ∈ Icc 0 c.S) :
    let g := momentGate c z
    let a := heldSlope c z
    let κ := payoffScale s
    let Rj := fun i => z.R i (pick t)
    let Cj := fun i => z.C i (pick t)
    let π := fun f : ℝ → ℝ => ∫ v in Ioc 0 t, runKernel c z g t v * f v
    κ*(π (heldRowSignal c z Rj) - π (causalPayoff c z Rj)) +
        κ*(a t*paperFirstMoment c z t * causalPayoff c z Cj t -
          π (fun v => a v*causalPayoff c z Cj v)) =
      ∫ v in (0:ℝ)..t, rawRowKernel c z t v * (κ*heldRowSignal c z Rj v) +
        rawKernel c.K (timeMean c.S a) a g t v * (κ*heldRowSignal c z Cj v) := by
  intro g a κ Rj Cj π
  let μ := timeMean c.S a
  let Rx := rawRowKernel c z t
  let Cy := rawKernel c.K μ a g t
  let X := heldRowSignal c z Rj
  let Y := heldRowSignal c z Cj
  have hg (k v) : |g k v| ≤ 3 :=
    (abs_of_nonneg (momentGate_range c z k v).1).trans_le (momentGate_range c z k v).2
  have hr : π X - π (causalPayoff c z Rj) = ∫ v in Ioc 0 t, X v*Rx v :=
    physical_row_raw c z (by linarith) (by linarith) g hg t ht.1 Rj
      (fun i => z.Runit i (pick t))
  have hfc : forwardAt c.K μ a t = fun i : Fin c.K => paperBranch c z i.val t :=
    funext fun i => filterConvolution_eq_expFilter (paperRate i.val) μ a t
  have hc : a t*paperFirstMoment c z t * causalPayoff c z Cj t -
      π (fun v => a v*causalPayoff c z Cj v) = ∫ v in Ioc 0 t, Y v*Cy v := by
    dsimp only [Cy,rawKernel]
    rw [hfc]
    exact physical_column_raw c z hs hs' g hg t ht.1 (fun i => paperBranch c z i.val t)
      Cj (fun i => z.Cunit i (pick t))
  have hq (P : Fin m → ℝ) (hu : ∀ i, 0 ≤ P i ∧ P i ≤ 1) :
      IntervalIntegrable (heldRowSignal c z P) volume 0 t := by
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top (heldRowSignal_measurable c z P).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun v => (abs_of_nonneg (heldRowSignal_mem c z (by linarith)
      (by linarith) P hu v).1).trans_le (heldRowSignal_mem c z (by linarith) (by linarith) P hu v).2
  have hR : Continuous Rx := by
    let w := gateAt c z t
    have e : Rx = fun v => a t * (densityBank (rowCoeff w) (t-v) +
        (3/4)*weightedRowResidual w (t-v)) :=
      funext fun v => congrArg (a t * ·) (rowKernel_eq c.K_pos w (t-v))
    rw [e]
    exact (((bank_continuous (rowCoeff w)).comp (continuous_const.sub continuous_id)).add
      (((weightedRowResidual_continuous w).comp (continuous_const.sub continuous_id)).const_mul _)).const_mul _
  have hC : Continuous Cy := by
    let I (i j : Fin c.K) := cross (paperRate i.val) (paperRate j.val) a t
    have hI (i j : Fin c.K) : Continuous (I i j) :=
      cross_continuous_source _ _ _ _ (heldSlope_measurable c z) fun v =>
        (abs_of_nonneg (heldSlope_range c z hs hs' v).1).trans_le (heldSlope_range c z hs hs' v).2
    have hd (i : Fin c.K) : Continuous (fun v => pastDensity c.K t v i) := by
      unfold pastDensity impulse
      fun_prop
    unfold Cy rawKernel ColumnDecoupling.raw
    exact (((((continuous_finsetSum _ (fun i _ => hd i)).div_const _).const_mul _).sub
      ((continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        (hI i j).const_mul (g i t)))).div_const _)).const_mul _)
  have hRi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    ((hq Rj (fun i => z.Runit i (pick t))).mul_continuousOn hR.continuousOn)
  have hCi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    ((hq Cj (fun i => z.Cunit i (pick t))).mul_continuousOn hC.continuousOn)
  change κ*(π X-π (causalPayoff c z Rj)) +
    κ*(a t*paperFirstMoment c z t*causalPayoff c z Cj t-π (fun v => a v*causalPayoff c z Cj v)) =
    ∫ v in (0:ℝ)..t, Rx v*(κ*X v)+Cy v*(κ*Y v)
  rw [hr,hc, ← mul_add, ← integral_add hRi hCi, ← integral_const_mul, intervalIntegral.integral_of_le ht.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by ring

end Feedback.MatrixRun
