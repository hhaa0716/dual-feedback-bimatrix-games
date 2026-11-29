import Feedback.Clocks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Arithmetic of the finite-time ledger
The hypotheses connecting the individual tracking estimates and the analytic
potential bounds to a run of the algorithm belong to the reduction.  This
module checks the evaluation of their displayed sum, including the logarithm,
the square root and the allowance for the omitted initial rounds.
-/

namespace Feedback
namespace ErrorLedger
open Clock
noncomputable section

def A : Clock → ℝ
  | .short => 682393773789 / 257615340160000
  | .long => 287793251559 / 96782487180800

def B : Clock → ℝ
  | .short => 515628573789 / 322019175200000
  | .long => 135415157559 / 75611318110000

def MQ : Clock → ℝ
  | .short => 0.14585975
  | .long => 0.14585975

def h₀ (c : Clock) : ℝ := 1/c.timeScale
def h₁ : ℝ := 1/64^20

def rootTerm (c : Clock) : ℝ := Real.sqrt ((1+Real.log c.K)/c.K)

def rootBound : Clock → ℝ
  | .short => 15/2^30
  | .long => 5/2^36

theorem root_lt (c : Clock) : rootTerm c < rootBound c := by
  have logK (j : ℕ) : Real.log (3 * (2:ℝ)^j) < 1.1 + j*0.7 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log 3 < 1.1 := by linarith [Real.log_three_lt_d9]
    exact add_lt_add_of_lt_of_le h3 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  cases c with
  | short =>
    change Real.sqrt ((1+Real.log ((3*2^56:ℕ):ℝ))/((3*2^56:ℕ):ℝ)) < 15/2^30
    push_cast
    apply (Real.sqrt_lt' (by norm_num)).mpr
    apply (div_lt_iff₀ (by norm_num)).mpr
    linarith [logK 56]
  | long =>
    change Real.sqrt ((1+Real.log ((3*2^72:ℕ):ℝ))/((3*2^72:ℕ):ℝ)) < 5/2^36
    push_cast
    apply (Real.sqrt_lt' (by norm_num)).mpr
    apply (div_lt_iff₀ (by norm_num)).mpr
    linarith [logK 72]

/-- The exact arithmetic expression with its square-root term as a parameter.
    The long schedule uses the head and tail potentials for the 3967/20000
    restricted-domain certificate. -/
def total (c : Clock) (root : ℝ) : ℝ :=
  6*c.mu + 360*h₀ c + 450*h₁ + 16600/c.K + 600*root +
  (12*A c+24*B c)*(h₀ c+h₁) + (16*0.560487025+12*MQ c)*h₀ c +
  (48*0.1430163+16*0.0162354)*h₁ + (180*0.1318106+48*MQ c)*20/c.K

theorem actual_lt_rational (c : Clock) : total c (rootTerm c) < total c (rootBound c) := by
  unfold total
  linarith [root_lt c]

theorem short_rational : total .short (rootBound .short) < 9.086 / 10^6 := by
  norm_num [total, A, B, MQ, h₀, h₁, rootBound, K, mu, timeScale]

theorem long_rational : total .long (rootBound .long) < 5.46395 / 10^8 := by
  norm_num [total, A, B, MQ, h₀, h₁, rootBound, K, mu, timeScale]

theorem short_time : total .short (rootTerm .short) < 9.086 / 10^6 :=
  (actual_lt_rational .short).trans short_rational

theorem long_time : total .long (rootTerm .long) < 5.46395 / 10^8 :=
  (actual_lt_rational .long).trans long_rational

/-- The rounded-up ledger, with the actual warm-up loss at the final target,
    fits into the enclosure verifier's stated budget. -/
theorem long_with_warm {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/5) :
    total .long (rootBound .long) +
      12*((7/4)/(2-s/(1-s)))*(1-s)*(3/20)*
        (window Clock.long.h (Clock.long.H-1):ℝ)/Clock.long.T < 5.464/10^8 := by
  linarith [long_rational, Clock.long.warm_penalty hs hs']

end
end ErrorLedger
end Feedback
