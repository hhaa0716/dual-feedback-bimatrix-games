import Feedback.RawPaper
import Feedback.RawObservedKernels
import Feedback.RawTimeRegular
import Feedback.ObservedRawScore
import Feedback.RawMeanLinear
import Feedback.PaperMomentLowerSum

/-! From the payoff separation of the matrix run to the signed, undecoupled
kernels of Proposition 4.1. All estimates use the same active column and
the same forward filters. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun
variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Step 3 before estimating the two negative source moments. The 78H₀
comprises 48H₀ from backward tracking, 12H₀ from the column anchor and
18H₀ from initial column payoffs. -/
theorem raw_to_observed_kernel (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hp : Measurable pick)
    (hbest : ∀ t, WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
      WeightedTest.base z.C (physicalCenter c z t) (pick t)) :
    timeMean c.S (rawVolterraIntegrand c z (momentGate c z) pick) ≤
      timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) -
      (1/4)*timeMean c.S (paperSourceMass c z) -
      (1/5)*timeMean c.S (paperSourceSlopeMass c z) +
      78*ErrorLedger.h₀ c + 48*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c := by
  obtain ⟨ip,ir,ib,ie,iv,iF,iq,ix,iy⟩ := raw_time_regular c z hs hs' pick hp
  have hmax := paper_max_transfer_to_firstMoment c z hs hs'
  let E := 48*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c + 48*ErrorLedger.h₀ c
  have hm : timeMean c.S (sourceProjection c z (momentGate c z) (maxSourceWeight c z)) ≤
      timeMean c.S (fun t => rawAnchorCoefficient c z t*scaledMaximum c z t) + E := by
    change timeMean c.S (sourceProjection c z (momentGate c z) (maxSourceWeight c z)) ≤
      timeMean c.S (fun t => rawAnchorCoefficient c z t*scaledMaximum c z t) + _ + _ + _ at hmax
    dsimp only [E]
    linarith only [hmax]
  have h := raw_mean_bookkeeping (K := fun t => ∫ u in (0:ℝ)..t, observedRawKernelScore c z pick t u)
    (M := E) (A := 12*ErrorLedger.h₀ c) (I := 18*ErrorLedger.h₀ c)
    c.S_pos.le ip ir ib ie iv iF iq ix iy
    (fun t ht => raw_observation_bound c z hs hs' pick t ht (hbest t))
    (fun t ht => raw_payoffs_eq_observed c z hs hs' pick t ht) hm
    (mean_rawAnchor_remainder_le c z hs hs' pick)
    (mean_rawAnchor_initialTransient_le c z hs hs' pick)
  change timeMean c.S (rawVolterraIntegrand c z (momentGate c z) pick) ≤
      timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) -
      (1/4)*timeMean c.S (paperSourceMass c z) - (1/5)*timeMean c.S (paperSourceSlopeMass c z) +
      E + 12*ErrorLedger.h₀ c + 18*ErrorLedger.h₀ c at h
  dsimp only [E] at h
  linarith only [h]

/-- Insert the true linear and quadratic source masses. This is the
pre-decoupling inequality, including the complete raw tracking charge. -/
theorem raw_to_observed_moments (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hp : Measurable pick)
    (hbest : ∀ t, WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
      WeightedTest.base z.C (physicalCenter c z t) (pick t)) :
    timeMean c.S (rawVolterraIntegrand c z (momentGate c z) pick) ≤
      timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) -
      (1/4)*timeMean c.S (paperFirstMoment c z) -
      (1/5)*timeMean c.S (paperSecondMoment c z) +
      99*ErrorLedger.h₀ c + 56*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c := by
  have h := raw_to_observed_kernel c z hs hs' pick hp hbest
  obtain ⟨h₁,h₂⟩ := paper_source_lower_bounds c z hs hs'
  linarith only [h,h₁,h₂]

end Feedback.MatrixRun
