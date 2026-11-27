import HostCost.HostCandidateSide
import HostCost.HostGridBridge

/-! Decoding common-denominator mixed strategies at the outer controller. -/
namespace Feedback.HostRoundGrid
open HostCandidateCost HostEndpointCost HostGridBridge ApproximateRun
open scoped BigOperators

def BankOK {m : ℕ} (c : Clock) (u : Counts c m) : Prop :=
  ∃ b : Bank m, Represents c u b

def mixedRow {m : ℕ} (x : Strategy m) (hx : Valid x) : Row m :=
  ⟨decode x, by
    constructor
    · intro i
      exact div_nonneg (by exact_mod_cast hx.nonneg i) (by exact_mod_cast hx.den_pos.le)
    · simp only [decode,rat,← Finset.sum_div,← Int.cast_sum,hx.mass]
      exact div_self (by exact_mod_cast hx.den_pos.ne')⟩

theorem natural_rep {m : ℕ} (x : Strategy m) (hx : Valid x) :
    RepresentsRow x.den.toNat (x.nums.map Int.toNat) (mixedRow x hx) := by
  intro i
  simp only [Fin.getElem_fin,Vector.getElem_map,mixedRow,decode,rat,← Int.cast_natCast (R:=ℚ),
    Int.toNat_of_nonneg hx.den_pos.le]
  rw [Int.toNat_of_nonneg (show 0 ≤ x.nums[i.val] from hx.nonneg i)]

theorem feedback_valid {m : ℕ} (p d D : ℤ) (lo hi : Vector ℤ m)
    (hp : 0 < p) (hc : p < d) (hD : 0 < D)
    (hl : ∀ i : Fin m, 0 ≤ lo[i]) (hh : ∀ i : Fin m, 0 ≤ hi[i])
    (hm : (∑ i : Fin m, (lo[i]+hi[i])) = D) :
    Valid (HostEndpointCost.feedback p d lo hi).value := by
  obtain ⟨hden, _, _⟩ := feedback_grid p d D lo hi hp hc hD hl hh hm
  refine ⟨by omega, fun i => ?_, ?_⟩
  · rw [feedback_num]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) (hl i)) (mul_nonneg hp.le (hh i))
  · simp only [feedback_num,feedback_den]

end Feedback.HostRoundGrid
