import Feedback.PotentialBuffer
import Feedback.RawSignal
import Mathlib.Algebra.BigOperators.Intervals

/-! A bound on clipping for the actual first dual certificate, valid from the
initial round of a failed run. Its multiplicative loss is charged only to
the positive part of the raw slope above the lower clipping threshold. -/

open scoped BigOperators
noncomputable section
namespace Feedback.OccFilter

abbrev accuracy : ℝ := 3967/20000

def geomExcess (p : ℝ) (i : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.range i, p*(1-p)^d * max 0 (q (i-1-d)-1/4)

theorem retain_excess {x : ℝ} (hx : x ≤ rawCap accuracy) :
    191/200 * max 0 (x-1/4) ≤ clipSlope accuracy x-1/4 := by
  unfold clipSlope reducedCap rawCap accuracy at *
  rcases le_total x (1/4) with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    norm_num
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h), le_sub_iff_add_le]
    apply le_min <;> norm_num at * <;> linarith

theorem rate_le_small (c : Clock) (k : ℕ) : 15/2 * rate c.h k ≤ 1/50000000 := by
  have hk := rate_antitone c.h_pos (Nat.zero_le k)
  have hbase : rate c.h k ≤ c.h := by simpa [rate] using hk
  have hTpos : 0 < (c.T:ℝ) := Nat.cast_pos.mpr c.T_pos
  have hT : 40*c.S/c.mu ≤ (c.T:ℝ) := by
    unfold Clock.T
    push_cast
    linarith [Nat.le_ceil (40*c.S/c.mu)]
  have hscale := (div_le_iff₀ c.mu_pos).mp hT
  have hstep : c.h ≤ c.mu/40 := by
    unfold Clock.h
    apply (div_le_iff₀ hTpos).mpr
    linarith
  have hμ := c.mu_small
  norm_num at hμ
  linarith

variable {m n : ℕ} {value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h accuracy value)

def gridSlope (j : ℕ) : ℝ := clipSlope accuracy (z.rawSlope (min j (c.T-1)))

theorem gridSlope_mem (j : ℕ) : gridSlope c z j ∈ Set.Icc (1/4) 4 := by
  have h := clipSlope_mem (c := z.rawSlope (min j (c.T-1)))
    (s := accuracy) (by norm_num [accuracy]) (by norm_num [accuracy])
  exact ⟨h.1,h.2.trans (clip_parameters (by norm_num [accuracy] : 99/500 ≤ accuracy)
    (by norm_num [accuracy])).2.2.2⟩

theorem actual_retain (hm : 0<m) (hv : accuracy < value) (j : ℕ) (hj : j<c.T) :
    191/200 * max 0 (z.rawSlope j-1/4) ≤ gridSlope c z j-1/4 := by
  let tr := z.history (by norm_num [accuracy]) (by norm_num [accuracy])
    c.h_pos c.h_le_one (c.D_pos hm)
  have bound : z.rawSlope j ≤ rawCap accuracy :=
    tr.raw_slope_bound (by norm_num [accuracy]) hv j hj
  simpa [gridSlope, Nat.min_eq_left (by omega : j ≤ c.T-1)] using retain_excess bound

theorem geom_retained (hm : 0<m) (hv : accuracy < value) {i : ℕ} (hi : i ≤ c.T)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    191/200 * geomExcess p i z.rawSlope ≤
      ∑ d ∈ Finset.range i, p*(1-p)^d*(gridSlope c z (i-1-d)-1/4) := by
  rw [geomExcess, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd' := Finset.mem_range.mp hd
  have hx := actual_retain c z hm hv (i-1-d) (by omega)
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left hx (mul_nonneg hp.1 (pow_nonneg hp' d))

end Feedback.OccFilter
