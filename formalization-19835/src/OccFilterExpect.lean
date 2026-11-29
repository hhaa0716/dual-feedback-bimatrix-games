import OccFilterMass
import OccDensityWeights

/-! From the positive raw excess in a causal, discrete outer observation to
the actual continuous tail of the paper.  The initialization can only add
mass above the clipping floor.  The exact endpoint of the horizon uses the
penultimate grid boundary and cell fraction one, as in the original run. -/

noncomputable section
open scoped BigOperators
namespace Feedback.OccFilter

def pastExcess (x : ℕ → ℝ) (i lag : ℕ) : ℝ :=
  if lag ≤ i then max 0 (x (i-lag) - 1/4) else 0

theorem geomExcess_eq_tsum (p : ℝ) (i : ℕ) (q : ℕ → ℝ) :
    (∑' d : ℕ, p * (1-p)^d * pastExcess q i (0+(d+1))) =
      geomExcess p i q := by
  rw [tsum_eq_sum (s := Finset.range i)]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_range.mp hd
    simp only [pastExcess, zero_add, if_pos (show d+1 ≤ i by omega),
      show i-(d+1)=i-1-d by omega]
  · intro d hd
    have h : ¬ d < i := fun h => hd (Finset.mem_range.mpr h)
    simp [pastExcess, show ¬ d+1 ≤ i by omega]

variable {m n : ℕ} {value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h accuracy value)

theorem tailMass_apply (v : Fin c.K → ℝ) :
    ∑ k, Occ35.tailMass c k * v k =
      (2/(c.K:ℝ)) * ∑ k ∈ paperTailScales c, paperTailGate c k * v k := by
  classical
  rw [Finset.mul_sum]
  simp only [paperTailScales, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k.val < 2*c.K/3
  · simp [Occ35.tailMass, h, not_le.mpr h]
  · simp [Occ35.tailMass, h, le_of_not_gt h, mul_assoc]

def outerExcess (i : ℕ) :=
  ∑ k : Fin c.K, Occ35.tailMass c k * geomExcess (rate c.h k.val) i z.rawSlope

/-- Propagate one common affine inequality on the supported scales to the
entire observed tail. Scales below the paper's tail carry zero mass. -/
theorem transport (t : ℝ) (i : ℕ) (a b : ℝ)
    (branches : ∀ k : Fin c.K, k ∈ paperTailScales c →
      a*geomExcess (rate c.h k.val) i z.rawSlope + b ≤ MatrixRun.paperBranch c z k.val t) :
    a * outerExcess c z i + b ≤ MatrixRun.paperFullTail c z t := by
  let X := fun k : Fin c.K => geomExcess (rate c.h k.val) i z.rawSlope
  let w := Occ35.tailMass c
  have mass : ∑ k, w k = 1 := Occ35.tailMass_sum c
  have hl : ∑ k, w k * (a*X k+b) = a*outerExcess c z i+b := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]
    unfold outerExcess
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by dsimp [X,w]; ring
  rw [←hl]
  change _ ≤ (2/(c.K:ℝ)) * ∑ k ∈ paperTailScales c, paperTailGate c k * _
  rw [← tailMass_apply c]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : k ∈ paperTailScales c
  · exact mul_le_mul_of_nonneg_left (branches k h) (Occ35.tailMass_nonneg c k)
  · have hs : k.val < 2*c.K/3 := by simpa [paperTailScales] using h
    simp [w,Occ35.tailMass,hs]

end Feedback.OccFilter
