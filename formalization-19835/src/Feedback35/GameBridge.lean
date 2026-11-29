import Feedback.PaperAlgorithm
import Feedback.ActualReference
import Feedback.PhysicalShared

/-! Transfer a contradiction for a failed physical trajectory to the return
value of the rational LP algorithm. Both of the security inequalities hold
at the same value in the selected orientation. All branches start at the
same pure row. -/
noncomputable section
open scoped BigOperators
namespace Feedback.Update35Game
open FilterAlgorithm WeightedTest RationalStage RationalGateOutput PaperAlgorithm

variable {m n K T D : ℕ} {h s value : ℝ}

/-- The minimizer in the actual security saddle bounds every pure row. -/
def HasSecurityOpponent (z : MatrixRun m n K T D h s value) : Prop :=
  ∃ y : Fin n → ℝ, isRowMix y ∧ ∀ i, rowPay y (z.R i) ≤ value

def CommonInitial (z : MatrixRun m n K T D h s value) : Prop :=
  ∀ k < K, z.branch k 0 = z.branch 0 0

/-- At each discrete source time, failure of the reference LP already gives
the payoff-sum inequality used by the ancestry argument, on every column. -/
theorem reference_payoff_sum [Nonempty (Fin m)] [Nonempty (Fin n)] (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 0 < s) (hh : s ≤ 1/2) (second : MatrixRun.ReferenceOutputs c z)
    (failed : MatrixRun.ReferenceFails c z second) (t : ℕ) (ht : t < c.T) (j : Fin n) :
    let q := feedbackRow s (z.firstDual t)
    base z.R q j + base z.C q j < 2-s/(1-s) := by
  let i : Fin c.T := ⟨t,ht⟩
  let q := feedbackRow s (z.firstDual t)
  have hq : isRowMix q := feedbackRow_mix s _ hs hh
  have hf := actual_dual_of_failed_output (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
    z.R z.C q (TimeSupport.threshold s) (second i) (failed i)
  obtain ⟨j₀,hj₀⟩ := top_attained (base z.C q)
  have hcert := dual_halfplane (1/5) (TimeSupport.threshold s) (second i).π q z.R z.C j₀
    (by norm_num) (by norm_num) hq z.Runit z.Cunit
    (fun k => by simpa only [gap,hj₀,base] using hf k)
  obtain ⟨hlo,hhi⟩ := dualWeight_bounds (1/5) (second i).π (by norm_num)
  apply sum_of_reference hlo hhi (rowPay_bounds q _ hq (fun k => z.Runit k j)).2
    (rowPay_bounds q _ hq (fun k => z.Cunit k j)).2
  simpa only [TimeSupport.threshold,show (1-1/5 : ℝ) = 4/5 by norm_num] using hcert j

/-- A mixed opponent with the upper security inequality attains exactly
the anchor value. The lower inequality is part of the physical trajectory. -/
theorem anchor_value (z : MatrixRun m n K T D h s value)
    (y : Fin n → ℝ) (hy : isRowMix y) (upper : ∀ i, rowPay y (z.R i) ≤ value) :
    rowPay y (base z.R z.anchor) = value := by
  have swap : rowPay y (base z.R z.anchor) =
      rowPay z.anchor (fun i => rowPay y (z.R i)) := by
    simp only [base,rowPay,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  apply le_antisymm
  · rw [swap]
    calc
      _ ≤ ∑ i, z.anchor i * value :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (upper i) (z.anchorMix.1 i))
      _ = _ := by rw [← Finset.sum_mul, z.anchorMix.2,one_mul]
  · calc
      value = ∑ j, y j * value := by rw [← Finset.sum_mul,hy.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (z.security_cert j) (hy.1 j))

def ExcludeRunAt (s : ℝ) : Prop :=
  ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (z : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h s value)
    (second : MatrixRun.ReferenceOutputs Clock.long z),
    s < value → MatrixRun.ReferenceFails Clock.long z second →
      HasSecurityOpponent z → CommonInitial z → False

private theorem oriented {s : ℚ} (exclude : ExcludeRunAt (s : ℝ))
    (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (row : Saddle R) (hv : s < row.v) : HasPass R C Clock.long s row.x := by
  by_contra hn
  let R' := castMatrix R
  let C' := castMatrix C
  let solve := selector R C
  let a := lit row.x
  have hm : 0 < m := (Fin.pos_iff_nonempty).mpr inferInstance
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hh : (s : ℝ) ≤ 1/2 := by linarith
  have br (i j) : 0 ≤ R' i j ∧ R' i j ≤ 1 := by
    change 0 ≤ (R i j : ℝ) ∧ (R i j : ℝ) ≤ 1
    exact_mod_cast hR i j
  have bc (i j) : 0 ≤ C' i j ∧ C' i j ≤ 1 := by
    change 0 ≤ (C i j : ℝ) ∧ (C i j : ℝ) ≤ 1
    exact_mod_cast hC i j
  have failure (t : ℕ) (ht : t < Clock.long.T) : ¬ Pass R' C' solve Clock.long s a t :=
    fun hp => hn ⟨t,ht,hp⟩
  let sec := row.toSecurity
  let z := failedRun R' C' solve Clock.long s a hm hsr hh row.v br bc sec.maxMix sec.maxBound failure
  let second : MatrixRun.ReferenceOutputs Clock.long z := referenceAt R' C' solve Clock.long s a
  apply exclude m n row.v z second (by exact_mod_cast hv)
  · exact failedRun_referenceOutputs R' C' solve Clock.long s a hm hsr hh row.v
      br bc sec.maxMix sec.maxBound failure
  · exact ⟨sec.minStrategy, sec.minMix, sec.minBound⟩
  · intro k _
    rfl

/-- The actual return value, including the low-security and transposed
branches. The formal LP selector chooses exact rational witnesses. -/
theorem all_rational_of_exclusion {s : ℚ} (exclude : ExcludeRunAt (s : ℝ))
    (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    Certified R C s (paperOutput R C Clock.long s) :=
  paperOutput_of_high_termination R C _ s hs hs' hR hC
    (fun row _ _ hv => oriented exclude hs hs' R C hR hC row hv)
    (fun _ col _ hv => oriented exclude hs hs' (AlgorithmExit.swap C) (AlgorithmExit.swap R)
      (fun i j => hC j i) (fun i j => hR j i) col hv)

#print axioms all_rational_of_exclusion
end Feedback.Update35Game
