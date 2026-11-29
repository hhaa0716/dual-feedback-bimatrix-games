import Feedback.ErrorLedger
import Feedback.Clip

/-! Add the errors from genuine source separation, the signed kernel
comparison, scale discretization, and the six potential corrections. -/
noncomputable section
namespace Feedback.LongLedger
open ErrorLedger

theorem coefficients :
    clipA (3967/20000) = A .long ∧ clipB (3967/20000) = B .long :=
  by norm_num [clipA, clipB, clipAmplitude, payoffScale, anchorLoss,
    reducedCap, rawCap, A, B]

def raw (c : Clock) := (12*A c+24*B c)*(h₀ c+h₁) + 6*c.mu +
  99*h₀ c + 56*h₁ + 264*rootTerm c + 1/10^20
def kernels (c : Clock) := 60/(c.K:ℝ) + 84*h₁ + 198*rootTerm c + 36*h₀ c
def support (c : Clock) := 132*rootTerm c + 24*h₀ c + 297/(c.K:ℝ)
def potentials (c : Clock) := (104*h₀ c + 257*h₁ + 774*20/c.K) +
  ((16*0.560487025+12*MQ c)*h₀ c + (48*0.1430163+16*0.0162354)*h₁ +
    (180*0.1318106+48*MQ c)*20/c.K)

theorem budget (c : Clock) :
    raw c + kernels c + support c + potentials c ≤ total c (rootTerm c) + 1/10^20 := by
  have ht : 0 ≤ h₀ c := by cases c <;> norm_num [h₀,Clock.timeScale]
  have hh : 0 ≤ h₁ := by norm_num [h₁]
  have hk : 0 ≤ 1/(c.K:ℝ) := by positivity
  have hr : 0 ≤ rootTerm c := Real.sqrt_nonneg _
  unfold raw kernels support potentials total
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [ht,hh,hk,hr]

theorem long_margin :
    raw .long + kernels .long + support .long + potentials .long < 5.464/10^8 := by
  linarith only [budget .long, ErrorLedger.long_time]

end Feedback.LongLedger

