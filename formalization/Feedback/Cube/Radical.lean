import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Exact outward rounding of a square root on the verifier's fixed-point grid. -/
namespace Feedback.Cube.Radical

/-- Greatest nonnegative integer whose square does not exceed the clipped
radicand at the doubled fixed-point scale. -/
def rootDown (a : ℤ) : ℤ := ((a * 2 ^ 40).toNat.sqrt : ℕ)

/-- Upper endpoint; the increment is taken exactly for positive non-squares. -/
def rootUp (a : ℤ) : ℤ :=
  if rootDown a ^ 2 < a * 2 ^ 40 then rootDown a + 1 else rootDown a

private theorem down_nonneg (a : ℤ) : 0 ≤ rootDown a := by
  unfold rootDown
  positivity

private theorem up_nonneg (a : ℤ) : 0 ≤ rootUp a := by
  obtain h := down_nonneg a
  unfold rootUp
  split <;> omega

private theorem down_sq {a : ℤ} (ha : 0 ≤ a) : rootDown a ^ 2 ≤ a * 2 ^ 40 := by
  let v := a * 2 ^ 40
  have hv : 0 ≤ v := mul_nonneg ha (by norm_num)
  have h : ((v.toNat.sqrt : ℕ) : ℤ) ^ 2 ≤ v.toNat := by
    exact_mod_cast Nat.sqrt_le' v.toNat
  change (v.toNat.sqrt : ℤ) ^ 2 ≤ v
  rwa [Int.toNat_of_nonneg hv] at h

private theorem up_sq (a : ℤ) : a * 2 ^ 40 ≤ rootUp a ^ 2 := by
  unfold rootUp
  split
  next h =>
    have hv : 0 ≤ a * 2 ^ 40 := le_trans (sq_nonneg _) h.le
    let v := a * 2 ^ 40
    have h' : (v.toNat : ℤ) < ((v.toNat.sqrt : ℤ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' v.toNat
    change v ≤ (↑v.toNat.sqrt + 1) ^ 2
    have hv' : 0 ≤ v := hv
    rw [Int.toNat_of_nonneg hv'] at h'
    exact h'.le
  next h => exact le_of_not_gt h

theorem rootDown_le (a : ℤ) :
    (rootDown a : ℝ) / 2 ^ 40 ≤ Real.sqrt ((a : ℝ) / 2 ^ 40) := by
  by_cases ha : 0 ≤ a
  · have h : (rootDown a : ℝ) ^ 2 ≤ (a : ℝ) * 2 ^ 40 := by
      exact_mod_cast down_sq ha
    apply Real.le_sqrt_of_sq_le
    norm_num at h ⊢
    linarith
  · have hv : a * 2 ^ 40 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by norm_num)
    have hz : (a * 2 ^ 40).toNat = 0 := by omega
    simp only [rootDown, hz, Nat.sqrt_zero, Nat.cast_zero, Int.cast_zero, zero_div]
    exact Real.sqrt_nonneg _

theorem le_rootUp (a : ℤ) :
    Real.sqrt ((a : ℝ) / 2 ^ 40) ≤ (rootUp a : ℝ) / 2 ^ 40 := by
  have hu : (0 : ℝ) ≤ rootUp a := by exact_mod_cast up_nonneg a
  have h : (a : ℝ) * 2 ^ 40 ≤ (rootUp a : ℝ) ^ 2 := by
    exact_mod_cast up_sq a
  apply (Real.sqrt_le_left (by positivity)).mpr
  norm_num at h ⊢
  linarith

end Feedback.Cube.Radical

