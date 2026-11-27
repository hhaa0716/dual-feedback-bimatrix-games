import HostCost.HostExplicitInput
import HostCost.HostComparison
import HostCost.HostOutput
import OracleCost.ApproximateEncodedCorrect

/-! The two security games use the input's canonical rational entries.
Crossed strategies and high-side anchors are taken directly from the
unreduced integer outputs of the same two runs. -/
namespace Feedback.HostSecurity
open ApproximateMeter ApproximateEncodedOracle HostEndpointCost
open HostExplicitInput HostCandidateCost
variable {m n : ℕ} [NeZero m] [NeZero n]

def row (a : Output m n) : Strategy m := ⟨a.rowNumerators,a.rowDen⟩
def col (a : Output m n) : Strategy n := ⟨a.colNumerators,a.colDen⟩

def high (a : Output m n) : Charged Bool :=
  let χ := HostComparison.le a.upper (HostComparison.fixed ApproximateGates.s)
  ⟨!χ.value,χ.ticks+1⟩

omit [NeZero m] [NeZero n] in
private theorem rep_valid {d : ℕ} (u : Strategy d) (x : Fin d → ℚ)
    (he : ∀ i, decode u i = x i) (hd : 0 < u.den)
    (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) : Valid u := by
  have hdq : (0:ℚ) < u.den := by exact_mod_cast hd
  have hh (i : Fin d) : (u.nums[i]:ℚ)/u.den = x i := he i
  refine ⟨hd,fun i => ?_,?_⟩
  · have h := (le_div_iff₀ hdq).mp ((hh i) ▸ hn i)
    simp only [zero_mul] at h
    exact_mod_cast h
  · have hsum : (∑ i : Fin d, (u.nums[i]:ℚ))/u.den = 1 := by
      simp only [Finset.sum_div,hh,hs]
    have ht := (div_eq_iff hdq.ne').mp hsum
    simp only [one_mul,← Int.cast_sum] at ht
    exact_mod_cast ht

omit [NeZero m] [NeZero n] in
theorem row_valid {M : Fin m → Fin n → ℚ} {ε : ℚ} {a : Output m n}
    {z : ApproximateLP.Certificate M ε} (h : Represents a z) :
    Valid (row a) := rep_valid _ _ h.row h.rowDen_pos z.x_nonneg z.x_sum

omit [NeZero m] [NeZero n] in
theorem col_valid {M : Fin m → Fin n → ℚ} {ε : ℚ} {a : Output m n}
    {z : ApproximateLP.Certificate M ε} (h : Represents a z) :
    Valid (col a) := rep_valid _ _ h.col h.colDen_pos z.y_nonneg z.y_sum

omit [NeZero m] [NeZero n] in
theorem high_correct {M : Fin m → Fin n → ℚ} {ε : ℚ} {a : Output m n}
    {z : ApproximateLP.Certificate M ε} (h : Represents a z) :
    (high a).value = decide (ApproximateGates.s < z.upper) := by
  have hd : 0 < (HostComparison.fixed ApproximateGates.s).2 := by
    change 0 < (ApproximateGates.s.den:ℤ)
    exact_mod_cast ApproximateGates.s.den_pos
  have he := HostComparison.le_value a.upper _ h.upperDen_pos hd
  rw [HostComparison.fixed_value] at he
  rw [← h.upper]
  unfold high
  dsimp only
  rw [he]
  change (!decide ((a.upper.1:ℚ)/a.upper.2 ≤ ApproximateGates.s)) = decide (ApproximateGates.s < (a.upper.1:ℚ)/a.upper.2)
  by_cases hle : (a.upper.1:ℚ)/a.upper.2 ≤ ApproximateGates.s
  · simp [hle,not_lt.mpr hle]
  · simp [hle,lt_of_not_ge hle]

def security (M : Fin m → Fin n → ℚ) := solve M ApproximateRun.resolution

theorem security_rep (M : Fin m → Fin n → ℚ) (hu : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    Represents (security M).value (ApproximateRun.security M hu) :=
  solve_correct M _ (by norm_num [ApproximateRun.resolution]) _

end Feedback.HostSecurity

