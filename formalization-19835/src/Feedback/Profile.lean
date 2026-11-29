import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Feedback

/-- Lower envelope for a past row feedback at relative scale coordinate x. -/
noncomputable def profile (x : ℝ) : ℝ :=
  max 0 (5/4 + min ((99/401 : ℝ)*(1-(250/33 : ℝ)*x))
    (((500 : ℝ)/99-5/4)*(1-(250/33 : ℝ)*x)))

theorem profile_nonneg (x : ℝ) : 0 ≤ profile x := le_max_left _ _

theorem profile_antitone : Antitone profile := by
  intro x y h
  unfold profile
  apply max_le_max_left
  apply add_le_add le_rfl
  apply min_le_min <;> linarith

/-- The right-endpoint rectangles rounded down after a uniform shift.  This
finite rational calculation does not depend on the number of filter branches. -/
private def endValue (j : ℕ) : ℚ :=
  let x : ℚ := ((j : ℚ) + 1)/256 + 1/65536
  max 0 (5/4 + min ((99/401 : ℚ)*(1-(250/33 : ℚ)*x))
    (((500 : ℚ)/99-5/4)*(1-(250/33 : ℚ)*x)))

private theorem endValue_cast (j : ℕ) :
    (endValue j : ℝ) = profile (((j : ℝ) + 1)/256 + 1/65536) := by
  simp [endValue, profile, Rat.cast_max, Rat.cast_min]

private def total : ℕ → ℚ
  | 0 => 0
  | j+1 => total j + endValue j

private theorem total_bound : (202/1000 : ℚ)*256 ≤ total 48 := by
  decide +kernel

private theorem block_lower (m : ℕ) (hm : 0 < m) (β : ℝ) (hβ : β ≤ 1/65536) (b : ℕ) :
    (m : ℝ) * (total b : ℝ) ≤
    ∑ i ∈ Finset.range (b*m), profile (((i:ℝ)+1)/(256*m)+β) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, total, Rat.cast_add, mul_add]
    apply add_le_add ih
    calc
      (m : ℝ) * (endValue b : ℝ) =
          ∑ _i ∈ Finset.range m, (endValue b : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [endValue_cast]
        apply profile_antitone
        apply add_le_add _ hβ
        have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast
        nlinarith

/-- A certified rectangle lower bound for the average of the first 3K/16
profiles, normalized by all K branches. Both published schedules have 256 ∣ K. -/
theorem profile_sum_lower {K : ℕ} (hK : 0 < K) (hdiv : 256 ∣ K)
    {β : ℝ} (hβ : β ≤ 1/65536) :
    (202/1000 : ℝ) * K ≤
      ∑ i ∈ Finset.range (3*K/16), profile (((i:ℝ)+1)/K+β) := by
  obtain ⟨m, rfl⟩ := hdiv
  have hm : 0 < m := by omega
  have hsize : 3*(256*m)/16 = 48*m := by omega
  rw [hsize, Nat.cast_mul]
  simp only [Nat.cast_ofNat]
  have hq : (202/1000 : ℝ)*256 ≤ (total 48 : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr total_bound
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hh
  calc
    (202/1000 : ℝ)*(256*m) = (m:ℝ)*((202/1000)*256) := by ring
    _ ≤ (m:ℝ)*(total 48 : ℝ) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ _ := block_lower m hm β hβ 48

end Feedback
