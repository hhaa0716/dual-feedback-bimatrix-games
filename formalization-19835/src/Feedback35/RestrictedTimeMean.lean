import Feedback.UniformAverage
import Feedback.Cube.Cover
import Feedback35.SlowWarmup

/-! A restricted cube bound applies only after warm-up. The global early
score bound and the late restricted bound are integrated on adjacent
intervals. Their common boundary has zero measure. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.RestrictedTimeMean

/-- Average an integrable score with separate upper estimates on the two
pieces of an actual finite horizon. -/
theorem two_intervals {S a early late : ℝ} {score : ℝ → ℝ}
    (hS : 0 < S) (ha : 0 ≤ a) (haS : a ≤ S)
    (hi : IntervalIntegrable score volume 0 S)
    (h₁ : ∀ t ∈ Icc 0 a, score t ≤ early)
    (h₂ : ∀ t ∈ Icc a S, score t ≤ late) :
    timeMean S score ≤ late + (early - late) * (a / S) := by
  have hleft : IntervalIntegrable score volume 0 a := hi.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hS.le]
    exact Icc_subset_Icc_right haS)
  have hright : IntervalIntegrable score volume a S := hi.mono_set (by
    rw [uIcc_of_le haS, uIcc_of_le hS.le]
    exact Icc_subset_Icc_left ha)
  have hl := intervalIntegral.integral_mono_on ha hleft
    (intervalIntegrable_const (a := 0) (b := a) (c := early)) h₁
  have hr := intervalIntegral.integral_mono_on haS hright
    (intervalIntegrable_const (a := a) (b := S) (c := late)) h₂
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hl hr
  unfold timeMean
  apply (div_le_iff₀ hS).mpr
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  calc
    _ ≤ a * early + (S - a) * late := add_le_add hl hr
    _ = _ := by field_simp; ring

/-- Sufficient form of the restricted cube criterion at 3967/20000.
The profile, the objective, and the actual score are explicit inputs. -/
theorem exclude {S a e floor early : ℝ} {score : ℝ → ℝ}
    (profile : ℝ → CubeCover.Point) (objective : CubeCover.Point → ℝ)
    (hS : 0 < S) (ha : 0 ≤ a) (haS : a ≤ S)
    (hburn : a/S ≤ 2/10^52)
    (hi : IntervalIntegrable score volume 0 S)
    (necessary : 0 ≤ timeMean S score + e) (ledger : e ≤ 55/10^9)
    (hbox : ∀ t ∈ Icc 0 S, CubeCover.InsideCube (profile t))
    (majorant : ∀ t ∈ Icc 0 S, score t ≤ objective (profile t))
    (global_cap : ∀ p, CubeCover.InsideCube p → objective p ≤ early)
    (occupancy : ∀ t ∈ Icc a S, floor ≤ (profile t).v)
    (restricted_cap : ∀ p, CubeCover.InsideCube p → floor ≤ p.v →
      objective p ≤ -(8/10^8))
    (early_upper : early ≤ 1000) : False := by
  have full₁ : Icc (0:ℝ) a ⊆ Icc 0 S := Icc_subset_Icc_right haS
  have full₂ : Icc a S ⊆ Icc (0:ℝ) S := Icc_subset_Icc_left ha
  have cap := two_intervals hS ha haS hi
    (fun t ht => (majorant t (full₁ ht)).trans ((global_cap _ (hbox t (full₁ ht))).trans early_upper))
    (fun t ht => (majorant t (full₂ ht)).trans
      (restricted_cap _ (hbox t (full₂ ht)) (occupancy t ht)))
  have hbudget := mul_le_mul_of_nonneg_left hburn
    (by norm_num : (0:ℝ) ≤ 1000-(-(8/10^8)))
  linarith only [cap, hbudget, necessary, ledger]


/-- The same exclusion for the original long clock. The warm-up fraction
is now a conclusion of the clock arithmetic, not an extra hypothesis. -/
theorem exclude_long_le {e floor early : ℝ} {score : ℝ → ℝ}
    (profile : ℝ → CubeCover.Point) (objective : CubeCover.Point → ℝ)
    (hi : IntervalIntegrable score volume 0 Clock.long.S)
    (necessary : 0 ≤ timeMean Clock.long.S score + e) (ledger : e ≤ 55/10^9)
    (hbox : ∀ t ∈ Icc 0 Clock.long.S, CubeCover.InsideCube (profile t))
    (majorant : ∀ t ∈ Icc 0 Clock.long.S, score t ≤ objective (profile t))
    (global_cap : ∀ p, CubeCover.InsideCube p → objective p ≤ early)
    (occupancy : ∀ t ∈ Icc (SlowWarmup.split Clock.long) Clock.long.S,
      floor ≤ (profile t).v)
    (restricted_cap : ∀ p, CubeCover.InsideCube p → floor ≤ p.v →
      objective p ≤ -(8/10^8))
    (early_upper : early ≤ 1000) : False :=
  exclude profile objective Clock.long.S_pos SlowWarmup.long_split_range.1
    SlowWarmup.long_split_range.2.le SlowWarmup.long_split_fraction.le hi necessary ledger
    hbox majorant global_cap occupancy restricted_cap early_upper

/-- Fixed early allowance used in the game theorem. -/
theorem exclude_long {e floor : ℝ} {score : ℝ → ℝ}
    (profile : ℝ → CubeCover.Point) (objective : CubeCover.Point → ℝ)
    (hi : IntervalIntegrable score volume 0 Clock.long.S)
    (necessary : 0 ≤ timeMean Clock.long.S score + e) (ledger : e ≤ 55/10^9)
    (hbox : ∀ t ∈ Icc 0 Clock.long.S, CubeCover.InsideCube (profile t))
    (majorant : ∀ t ∈ Icc 0 Clock.long.S, score t ≤ objective (profile t))
    (global_cap : ∀ p, CubeCover.InsideCube p → objective p ≤ 100)
    (occupancy : ∀ t ∈ Icc (SlowWarmup.split Clock.long) Clock.long.S,
      floor ≤ (profile t).v)
    (restricted_cap : ∀ p, CubeCover.InsideCube p → floor ≤ p.v →
      objective p ≤ -(8/10^8)) : False :=
  exclude_long_le profile objective hi necessary ledger hbox majorant global_cap occupancy
    restricted_cap (by norm_num)

#print axioms exclude_long
#print axioms two_intervals
#print axioms exclude
end Feedback.RestrictedTimeMean
