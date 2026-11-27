import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Center drift for geometrically spaced branch updates
The paper numbers scales from one. Here the fastest branch has index zero.
-/
namespace Feedback

open scoped BigOperators

noncomputable def rate (h : ℝ) (k : ℕ) : ℝ := h * (1 / 64 : ℝ) ^ k

noncomputable def window (h : ℝ) (k : ℕ) : ℕ := ⌈8 / rate h k⌉₊

theorem rate_pos {h : ℝ} (hh : 0 < h) (k : ℕ) : 0 < rate h k := by
  unfold rate
  positivity

theorem rate_antitone {h : ℝ} (hh : 0 < h) : Antitone (rate h) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) hij) hh.le

theorem rate_le_one {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (k : ℕ) : rate h k ≤ 1 := by
  have hcmp := rate_antitone hh (Nat.zero_le k)
  simpa [rate] using hcmp.trans (show rate h 0 ≤ 1 by simpa [rate] using h1)

theorem window_mono {h : ℝ} (hh : 0 < h) : Monotone (window h) := by
  intro i j hij
  apply Nat.ceil_le_ceil
  exact div_le_div_of_nonneg_left (by norm_num) (rate_pos hh j) (rate_antitone hh hij)

theorem eight_le_window_mul {h : ℝ} (hh : 0 < h) (k : ℕ) :
    8 ≤ (window h k : ℝ) * rate h k := by
  exact (div_le_iff₀ (rate_pos hh k)).mp (Nat.le_ceil _)

theorem window_mul_le_nine {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (k : ℕ) :
    (window h k : ℝ) * rate h k ≤ 9 := by
  have hp := rate_pos hh k
  have hp1 := rate_le_one hh h1 k
  have hc : (window h k : ℝ) < 8 / rate h k + 1 := by
    apply Nat.ceil_lt_add_one
    positivity
  have he := mul_lt_mul_of_pos_right hc hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at he
  linarith

theorem scale_drift_sum {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {K i d : ℕ}
    (hi : i < K) (hd : d ≤ window h i) :
    ∑ k ∈ Finset.range K, min 1 ((d : ℝ) * rate h k) ≤ ((i+1 : ℕ) : ℝ) + 1/7 := by
  have hdp : (d : ℝ) * rate h i ≤ 9 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (rate_pos hh i).le).trans
      (window_mul_le_nine hh h1 i)
  set n := K - (i + 1)
  have hK : K = i + 1 + n := by dsimp [n]; omega
  rw [hK, Finset.sum_range_add]
  apply add_le_add
  · calc
      ∑ k ∈ Finset.range (i+1), min 1 ((d : ℝ) * rate h k)
          ≤ ∑ _k ∈ Finset.range (i+1), (1:ℝ) :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  · have hone (k : ℕ) :
        min 1 ((d : ℝ) * rate h (i+1+k)) ≤ (9/64:ℝ) * (1/64:ℝ)^k := by
      apply le_trans (min_le_right _ _)
      calc
        (d : ℝ) * rate h (i+1+k) = ((d : ℝ) * rate h i) * ((1/64:ℝ) * (1/64:ℝ)^k) := by
          simp only [rate, pow_add, pow_one]
          ring
        _ ≤ 9 * ((1/64:ℝ) * (1/64:ℝ)^k) := by
          apply mul_le_mul_of_nonneg_right hdp
          positivity
        _ = _ := by ring
    calc
      ∑ k ∈ Finset.range n, min 1 ((d : ℝ) * rate h (i+1+k))
          ≤ ∑ k ∈ Finset.range n, (9/64:ℝ) * (1/64:ℝ)^k :=
        Finset.sum_le_sum fun k _ => hone k
      _ = (9/64:ℝ) * ∑ k ∈ Finset.range n, (1/64:ℝ)^k := (Finset.mul_sum ..).symm
      _ ≤ 1/7 := by
        have hg := geom_sum_mul_neg (1/64 : ℝ) n
        have hp : (0:ℝ) ≤ (1/64:ℝ)^n := by positivity
        linarith

/-- A common anchor cancels in the difference between two average centers.
    The inputs are the per-branch changes of the payoff to a single pure column. -/
theorem anchored_drift {h ε : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {K i d : ℕ}
    (hi : i < K) (hd : d ≤ window h i) (δ : ℕ → ℝ)
    (hδ : ∀ k < K, |δ k| ≤ min 1 ((d : ℝ) * rate h k) + (d : ℝ) * ε) :
    |(3/4:ℝ) * ((∑ k ∈ Finset.range K, δ k) / K)|
      ≤ (3/4:ℝ) * (((i+1 : ℕ) : ℝ) / K + 1/(7*K) + (d : ℝ)*ε) := by
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hs : |∑ k ∈ Finset.range K, δ k| ≤
      ((i+1:ℕ):ℝ) + 1/7 + K * ((d:ℝ)*ε) := calc
    |∑ k ∈ Finset.range K, δ k| ≤ ∑ k ∈ Finset.range K, |δ k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, (min 1 ((d : ℝ) * rate h k) + (d : ℝ) * ε) :=
      Finset.sum_le_sum fun k hk => hδ k (Finset.mem_range.mp hk)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add (scale_drift_sum hh h1 hi hd) le_rfl
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3/4), abs_div, abs_of_pos hK]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_iff₀ hK).mpr
  have he : (((i+1 : ℕ) : ℝ) / K + 1/(7*K) + (d : ℝ)*ε) * K =
      ((i+1:ℕ):ℝ) + 1/7 + K * ((d:ℝ)*ε) := by
    field_simp
  rwa [he]

end Feedback
