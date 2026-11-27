import Feedback.ScaleIntegrals
import Feedback.PaperMomentFilter

/-! The signed scale coefficients evaluated on the filtered slope trajectory
of the original matrix run, after moving the observation coefficients to the
source time. No separating weight is used to define either coefficient. -/
open Set
open scoped BigOperators Interval
noncomputable section
namespace Feedback.MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def physicalU (i : Fin c.K) (t : ℝ) : ℝ :=
  ScaleCoefficients.row c.K (2*c.K/3) i.val
    (paperGateFactor (paperBranch c z (paperBuffer c) t))

def physicalV (i : Fin c.K) (t : ℝ) : ℝ :=
  ScaleCoefficients.column (fun j => paperGate c (paperBranch c z (paperBuffer c)) j t)
    (fun j => paperBranch c z j.val t) i

theorem physical_gate_eq_cellGate (i : Fin c.K) (t : ℝ) :
    paperGate c (paperBranch c z (paperBuffer c)) i t =
      ScaleCoefficients.cellGate c.K (2*c.K/3) (paperGateFactor (paperBranch c z (paperBuffer c) t)) i :=
  ScaleIntegrals.paperGate_eq_cellGate c (paperBranch c z (paperBuffer c)) i t

theorem physicalU_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (i : Fin c.K) :
    Continuous (physicalU c z i) := by
  have hf := paperGateFactor_lipschitz.continuous.comp (paperBranch_continuous c z hs hs' (paperBuffer c))
  unfold physicalU ScaleCoefficients.row
  split_ifs
  · exact (continuous_const.mul hf).mul continuous_const
  · exact continuous_const

theorem physicalV_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (i : Fin c.K) :
    Continuous (physicalV c z i) := by
  have hf := paperGateFactor_lipschitz.continuous.comp (paperBranch_continuous c z hs hs' (paperBuffer c))
  have hg (j : Fin c.K) : Continuous (paperGate c (paperBranch c z (paperBuffer c)) j) := by
    unfold paperGate
    split_ifs
    · exact continuous_const.mul hf
    · exact continuous_const
  unfold physicalV ScaleCoefficients.column
  exact continuous_const.mul ((continuous_finsetSum _ (fun j _ => (hg j).mul
    (paperBranch_continuous c z hs hs' j.val))).sub ((hg i).mul (continuous_finsetSum _
      (fun j _ => paperBranch_continuous c z hs hs' j.val))))

theorem physical_reference_le_six (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin c.K) :
    Support.reference (physicalU c z i t) (physicalV c z i t) ≤ 6 := by
  let f := paperGateFactor (paperBranch c z (paperBuffer c) t)
  have fh : f ∈ Icc 1 (43/25) := paperGateFactor_range _
  have hf : f ∈ Icc 0 2 := ⟨by linarith [fh.1], by linarith [fh.2]⟩
  unfold physicalU physicalV
  simp_rw [physical_gate_eq_cellGate c z]
  apply ScaleCoefficients.reference_le_six c.K_pos _ _ _ _ hf
    (ScaleCoefficients.cellGate_nonneg _ hf.1)
  · intro j
    have a := paperBranch_range c z hs hs' j.val ht
    exact ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans a.1, a.2⟩
  · rw [ScaleCoefficients.cellGate_mass c.K_pos (by cases c <;> decide)]
    exact mul_le_mul_of_nonneg_right (by linarith [hf.2]) (Nat.cast_nonneg _)

theorem physical_discrete_support (t η b κ : ℝ) (i : Fin c.K) :
    paperBranch c z i.val t * (κ*Support.value η b (physicalU c z i t) (physicalV c z i t)) =
      ScaleIntegrals.discreteSupport (2*c.K/3) (fun j : Fin c.K => paperBranch c z j.val t)
        (paperGateFactor (paperBranch c z (paperBuffer c) t)) η b κ i := by
  unfold physicalU physicalV ScaleIntegrals.discreteSupport
  simp_rw [physical_gate_eq_cellGate c z]

/-- Replace the actual finite-scale signed support sum of the failed run
by the continuous-scale support. The same source-time weight appears on the
two sides. The only analytic loss here is the published 297/K. -/
theorem physical_scale_replacement (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (t : ℝ) (ht : 0 ≤ t) (η : ℝ) (hη : η ∈ Icc (1/5) (4/5)) :
    let f := paperGateFactor (paperBranch c z (paperBuffer c) t)
    let b := s*(4/5)/(1-s)
    let κ := payoffScale s
    |(∑ i : Fin c.K, paperBranch c z i.val t *
      (κ*Support.value η b (physicalU c z i t) (physicalV c z i t)))/(c.K:ℝ) -
      ∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport (fun j : Fin c.K => paperBranch c z j.val t)
        f η b κ x| ≤ 297/(c.K:ℝ) := by
  intro f b κ
  have hden : 0 < 1-s := by linarith
  have hb : b ≤ 1/5 := (div_le_iff₀ hden).mpr (by linarith)
  obtain ⟨hb₀,hκ₀,hκ₁,_⟩ := Support.paper_parameters (by linarith : 0 < s) hs'
  have hf : f ∈ Icc 0 2 := by
    obtain ⟨lo,hi⟩ := paperGateFactor_range (paperBranch c z (paperBuffer c) t)
    exact ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩
  simp_rw [physical_discrete_support c z]
  apply ScaleIntegrals.support_average_error c.K_pos (by cases c <;> decide) _ _ hf
    (by linarith [hη.1]) (by linarith [hη.2]) hb₀ (hb.trans hη.1) (by linarith [hη.2])
    ⟨hκ₀.le,hκ₁⟩
  intro j
  obtain ⟨lo,hi⟩ := paperBranch_range c z hs hs' j.val ht
  exact ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans lo, hi⟩

end Feedback.MatrixRun
