import Feedback.ObservedRawScore
import Feedback.PhysicalSharedObservation
import Feedback.RawRowRegularity
import Feedback.RawColumnRegularity
import Feedback.SignedTriangle

/-! Signed, observer-first comparison for the two physical Step 3 kernels.
Both payoffs use exactly the same future column and the same realized row
feedback at the source time. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.MatrixRun
open Decoupling DecouplingColumn

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem observedPayoff_measurable (pick : ℝ → Fin n) (hpick : Measurable pick)
    (P : Fin m → Fin n → ℝ) :
    Measurable (fun p : ℝ × ℝ =>
      payoffScale s * heldRowSignal c z (fun i => P i (pick p.1)) p.2) := by
  let f (j : ℕ × Fin n) := rowPay (feedbackRow s (z.firstDual j.1)) (fun i => P i j.2)
  have hf : Measurable f := measurable_of_countable f
  exact (hf.comp (((physicalIndex_measurable c).comp measurable_snd).prodMk
    (hpick.comp measurable_fst))).const_mul _

private theorem unitTest_bound {k p C : ℝ} (hk : |k| ≤ C) (hp : |p| ≤ 1) :
    |k*p| ≤ C := (abs_mul k p).trans_le ((mul_le_of_le_one_right (abs_nonneg k) hp).trans hk)

theorem observedRawKernelScore_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    SignedTriangle.Regular c.S (observedRawKernelScore c z pick) := by
  obtain ⟨hX,BX,hBX,hx⟩ := rawRow_regular c z hs hs'
  obtain ⟨hY,BY,hBY,hy⟩ := rawColumn_regular c z hs hs'
  refine ⟨(hX.mul (observedPayoff_measurable c z pick hpick z.R)).add
    (hY.mul (observedPayoff_measurable c z pick hpick z.C)),
    BX+BY,add_nonneg hBX hBY,?_⟩
  intro t ht u hu
  have hb : (t,u) ∈ Icc 0 c.S ×ˢ Icc 0 c.S := ⟨Ioc_subset_Icc_self ht,⟨hu.1.le,hu.2.trans ht.2⟩⟩
  have hk := payoffScale_bounds hs hs'
  have hunit (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) :
      |payoffScale s * heldRowSignal c z (fun i => P i (pick t)) u| ≤ 1 := by
    have h := heldRowSignal_mem c z (by linarith) (by linarith) _ (fun i => hP i (pick t)) u
    rw [abs_of_nonneg (mul_nonneg hk.1.le h.1)]
    exact (mul_le_of_le_one_right hk.1.le h.2).trans hk.2
  have hrow := unitTest_bound (hx (t,u) hb) (hunit z.R z.Runit)
  have hcol := unitTest_bound (hy (t,u) hb) (hunit z.C z.Cunit)
  dsimp only [observedRawKernelScore]
  exact (abs_add_le ..).trans (add_le_add hrow hcol)

theorem observedSourceScore_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    SignedTriangle.Regular c.S (observedSourceScore c z pick) := by
  have heq : observedSourceScore c z pick =
      fun t τ => (∑ i : Fin c.K, physicalSignedSource c z pick i t τ)/c.K := by
    funext t τ
    exact observedSourceScore_eq_bank c z pick t τ
  rw [heq]
  choose B hB hb using physicalSignedSource_bound c z hs hs' pick
  refine ⟨(Finset.measurable_sum _ (fun i _ => physicalSignedSource_measurable c z hs hs' pick hpick i)).div_const _,
    (∑ i, B i)/(c.K:ℝ), div_nonneg (Finset.sum_nonneg fun i _ => hB i) (Nat.cast_nonneg _), ?_⟩
  intro t ht u hu
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg c.K : (0:ℝ) ≤ c.K)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hb i t ht u hu)) (Nat.cast_nonneg _)

/-- The two signed observer-first means with the same measurable future
selector differ by at most the explicit physical E₁ and E₃ charges. -/
theorem paper_kernel_signed_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) ≤
      timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedSourceScore c z pick t v) +
        (60/(c.K:ℝ) + 84*ErrorLedger.h₁ + 198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c) := by
  have h := SignedTriangle.mean_le_add_excess c.S_pos.le
    (observedRawKernelScore_regular c z hs hs' pick hpick)
    (observedSourceScore_regular c z hs hs' pick hpick)
  exact h.trans (add_le_add_right (paper_kernel_loss_mean c z hs hs' pick) _)

/-- The genuine second-LP shared weight controls the same signed physical
raw score, with the finite discretization and tracking costs added once. -/
theorem paper_kernel_shared_mean [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (second : ReferenceOutputs c z)
    (failed : ReferenceFails c z second) (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) ≤
      timeMean c.S (physicalContinuum c z second) +
        (357/(c.K:ℝ) + 84*ErrorLedger.h₁ + 330*ErrorLedger.rootTerm c + 60*ErrorLedger.h₀ c) := by
  refine (paper_kernel_signed_mean c z hs hs' pick hpick).trans ?_
  calc
    _ ≤ (timeMean c.S (physicalContinuum c z second) +
          132*ErrorLedger.rootTerm c + 24*ErrorLedger.h₀ c + 297/(c.K:ℝ)) +
          (60/(c.K:ℝ) + 84*ErrorLedger.h₁ + 198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c) :=
      add_le_add (observed_shared_mean c z hs hs' second failed pick hpick) le_rfl
    _ = _ := by ring

end Feedback.MatrixRun
