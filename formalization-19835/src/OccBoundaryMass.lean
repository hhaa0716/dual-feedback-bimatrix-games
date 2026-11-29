import OccDensityWeights
import Feedback35.SlowWarmup

/-! The last 32 scales carry at most 192/K of the slow-tail measure.
On all other scales, an elapsed time of P or more makes the tail of a
single geometric delay smaller than 10⁻¹⁶. -/
noncomputable section
open scoped BigOperators
namespace Feedback.OccBoundary

def invalid (t d : ℕ) : ℝ := if d ≤ t then 0 else 1

theorem invalid_eq_lt (t d : ℕ) : invalid t d = (if t < d then 1 else 0) := by
  by_cases h : d ≤ t
  · simp [invalid, h, Nat.not_lt.mpr h]
  · simp [invalid, h, Nat.lt_of_not_ge h]

theorem invalid_range (t d : ℕ) : 0 ≤ invalid t d ∧ invalid t d ≤ 1 := by
  unfold invalid
  split <;> norm_num

def lastKept (c : Clock) : Fin c.K :=
  ⟨SlowWarmup.slowIndex c, by unfold SlowWarmup.slowIndex; have := c.K_large; omega⟩

theorem last_card (c : Clock) : (Finset.Ioi (lastKept c)).card = 32 := by
  rw [Fin.card_Ioi]
  change c.K - 1 - (c.K - 33) = 32
  have := c.K_large
  omega

theorem discarded_mass (c : Clock) :
    ∑ i ∈ Finset.Ioi (lastKept c), Occ35.tailMass c i ≤ 192 / (c.K:ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Finset.Ioi (lastKept c), 6 / (c.K:ℝ) :=
      Finset.sum_le_sum fun i _ => Occ35.tailMass_le c i
    _ = _ := by rw [Finset.sum_const, last_card, nsmul_eq_mul]; norm_num; ring

theorem retained_time {c : Clock} {t : ℕ} (ht : SlowWarmup.P c ≤ t)
    (i : Fin c.K) (hi : i ≤ lastKept c) :
    (10:ℝ)^16 ≤ t * rate c.h i.val := by
  have hr := rate_antitone c.h_pos (show i.val ≤ SlowWarmup.slowIndex c from hi)
  exact (SlowWarmup.mass_le_P_mul c).trans
    (mul_le_mul (by exact_mod_cast ht) hr (rate_pos c.h_pos _).le (Nat.cast_nonneg _))

theorem weight_profile (c : Clock) (f : Fin c.K → ℝ)
    (hsmall : ∀ i, i ≤ lastKept c → f i ≤ 1/(10:ℝ)^16)
    (hunit : ∀ i, f i ≤ 1) :
    ∑ i, Occ35.tailMass c i * f i ≤ 1/(10:ℝ)^16 + 192/(c.K:ℝ) := by
  classical
  let w := Occ35.tailMass c
  have hsplit : (∑ i, w i * f i) ≤
      ∑ i, (w i * (1/(10:ℝ)^16) + if lastKept c < i then w i else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have hw : 0 ≤ w i := Occ35.tailMass_nonneg c i
    by_cases hi : lastKept c < i
    · rw [if_pos hi]
      calc
        _ ≤ w i * 1 := mul_le_mul_of_nonneg_left (hunit i) hw
        _ ≤ _ := by nlinarith
    · rw [if_neg hi, add_zero]
      exact mul_le_mul_of_nonneg_left (hsmall i (le_of_not_gt hi)) hw
  have ht : (∑ i, if lastKept c < i then w i else 0) =
      ∑ i ∈ Finset.Ioi (lastKept c), w i := by
    have heq : Finset.Ioi (lastKept c) = Finset.univ.filter (fun i => lastKept c < i) := by
      ext i
      simp
    rw [heq, Finset.sum_filter]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ht,
    show (∑ i, w i) = 1 from Occ35.tailMass_sum c, one_mul] at hsplit
  exact hsplit.trans (add_le_add_right (discarded_mass c) _)

end Feedback.OccBoundary
