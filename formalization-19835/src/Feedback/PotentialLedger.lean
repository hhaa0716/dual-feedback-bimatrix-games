import Feedback.Failure
import Feedback.ErrorLedger

/-! The six signed time corrections in the support-to-profile comparison. -/
open MeasureTheory Set
open scoped Interval
namespace Feedback.PotentialLedger
noncomputable section

def baseline (c : Clock) : ℝ := 104*ErrorLedger.h₀ c + 257*ErrorLedger.h₁ + 774*20/c.K
def additional (c : Clock) : ℝ :=
  (16*0.560487025+12*ErrorLedger.MQ c)*ErrorLedger.h₀ c +
  (48*0.1430163+16*0.0162354)*ErrorLedger.h₁ +
  (180*0.1318106+48*ErrorLedger.MQ c)*20/c.K

private theorem mean_add {S : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S) :
    timeMean S (f+g) = timeMean S f + timeMean S g := by
  simp only [timeMean, Pi.add_apply, intervalIntegral.integral_add hf hg, add_div]

private theorem mean_sub {S : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S) :
    timeMean S (f-g) = timeMean S f - timeMean S g := by
  simp only [timeMean, Pi.sub_apply, intervalIntegral.integral_sub hf hg, sub_div]

theorem correction_estimate (c : Clock) {g₁ g₂ lamb psi p q : ℝ → ℝ}
    (i₁ : IntervalIntegrable g₁ volume 0 c.S) (i₂ : IntervalIntegrable g₂ volume 0 c.S)
    (il : IntervalIntegrable lamb volume 0 c.S) (ips : IntervalIntegrable psi volume 0 c.S)
    (ip : IntervalIntegrable p volume 0 c.S) (iq : IntervalIntegrable q volume 0 c.S)
    (b₁ : |timeMean c.S g₁| ≤ 11*ErrorLedger.h₀ c+32*ErrorLedger.h₁)
    (b₂ : |timeMean c.S g₂| ≤ 11*ErrorLedger.h₀ c+32*ErrorLedger.h₁)
    (bl : |timeMean c.S lamb| ≤ 80*ErrorLedger.h₀ c+192*ErrorLedger.h₁+768*20/(c.K:ℝ))
    (bs : |timeMean c.S psi| ≤ 2*ErrorLedger.h₀ c+ErrorLedger.h₁+6*20/(c.K:ℝ))
    (bp : |timeMean c.S p| ≤ 16*0.560487025*ErrorLedger.h₀ c + 48*0.1430163*ErrorLedger.h₁ +
      180*0.1318106*20/(c.K:ℝ))
    (bq : |timeMean c.S q| ≤ 12*ErrorLedger.MQ c*ErrorLedger.h₀ c +
      16*0.0162354*ErrorLedger.h₁ + 48*ErrorLedger.MQ c*20/(c.K:ℝ)) :
    timeMean c.S (g₁-g₂+lamb+psi+p+q) ≤ baseline c + additional c := by
  have i12 : IntervalIntegrable (g₁-g₂) volume 0 c.S := i₁.sub i₂
  have i3 : IntervalIntegrable (g₁-g₂+lamb) volume 0 c.S := i12.add il
  have i4 : IntervalIntegrable (g₁-g₂+lamb+psi) volume 0 c.S := i3.add ips
  have i5 : IntervalIntegrable (g₁-g₂+lamb+psi+p) volume 0 c.S := i4.add ip
  rw [mean_add i5 iq,mean_add i4 ip,mean_add i3 ips,mean_add i12 il,mean_sub i₁ i₂]
  have hb := sub_le_sub (abs_le.mp b₁).2 (abs_le.mp b₂).1
  apply (add_le_add (add_le_add (add_le_add (add_le_add hb (abs_le.mp bl).2)
    (abs_le.mp bs).2) (abs_le.mp bp).2) (abs_le.mp bq).2).trans_eq
  unfold baseline additional
  simp only [div_eq_mul_inv]
  ring

/-- Transfer the signed pointwise reduction to the two time averages. -/
theorem transfer {S : ℝ} (hS : 0 < S) {physical profile corrections : ℝ → ℝ} {E : ℝ}
    (hi : IntervalIntegrable physical volume 0 S) (hp : IntervalIntegrable profile volume 0 S)
    (hc : IntervalIntegrable corrections volume 0 S)
    (localBound : ∀ t ∈ Icc 0 S, physical t ≤ profile t + corrections t)
    (budget : timeMean S corrections ≤ E) :
    timeMean S physical ≤ timeMean S profile + E := by
  have h := intervalIntegral.integral_mono_on hS.le hi (hp.add hc) localBound
  have h' : timeMean S physical ≤ timeMean S (profile+corrections) :=
    div_le_div_of_nonneg_right h hS.le
  exact h'.trans ((mean_add hp hc).le.trans (add_le_add (le_refl _) budget))

end
end Feedback.PotentialLedger
