import Feedback.DecouplingRowPhysical

/-! Joint regularity of the raw row kernel on the complete observation square,
including its noncausal half. The held slope is measurable. The remaining
factor is continuous, because the finite bank convolution admits an exact
decomposition into continuous densities and pair residuals. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Feedback.Decoupling

theorem rawRow_regular {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Measurable (Function.uncurry (rawRowKernel c z)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Icc 0 c.S ×ˢ Icc 0 c.S, |rawRowKernel c z p.1 p.2| ≤ B := by
  let w (i : Fin c.K) (t : ℝ) := gateAt c z t i
  have hw (i : Fin c.K) : Continuous (w i) := by
    unfold w gateAt paperGate
    split
    · exact continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
        (z.paperBranch_continuous c hs hs' _))
    · exact continuous_const
  let F (p : ℝ × ℝ) := densityBank (rowCoeff (fun i => w i p.1)) (p.1-p.2) +
    (3/4)*weightedRowResidual (fun i => w i p.1) (p.1-p.2)
  have hcoeff (i : Fin c.K) : Continuous (fun t : ℝ => rowCoeff (fun j => w j t) i) :=
    (hw i).sub (continuous_const.mul ((continuous_finsetSum _ (fun j _ => hw j)).add
      (continuous_const.mul (hw i))))
  have hF : Continuous F :=
    ((continuous_finsetSum _ (fun i _ => ((hcoeff i).comp continuous_fst).mul
      ((continuous_density _).comp (continuous_fst.sub continuous_snd)))).div_const _).add
      (continuous_const.mul (weightedRowResidual_continuous_joint w hw))
  have heq (p : ℝ × ℝ) : rawRowKernel c z p.1 p.2 = z.heldSlope c p.1 * F p := by
    rw [rawRowKernel, rowKernel_eq c.K_pos]
  have hm : Measurable (Function.uncurry (rawRowKernel c z)) := by
    change Measurable (fun p : ℝ × ℝ => rawRowKernel c z p.1 p.2)
    simp_rw [heq]
    exact ((z.heldSlope_measurable c).comp measurable_fst).mul hF.measurable
  let Q := Icc (0:ℝ) c.S ×ˢ Icc (0:ℝ) c.S
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hnQ : Q.Nonempty := ⟨(0,0), ⟨le_rfl,c.S_pos.le⟩, ⟨le_rfl,c.S_pos.le⟩⟩
  obtain ⟨p, _, hmax⟩ := hQ.exists_isMaxOn hnQ hF.abs.continuousOn
  refine ⟨hm, 4*|F p|, mul_nonneg (by norm_num) (abs_nonneg _), ?_⟩
  intro r hr
  rw [heq, abs_mul, abs_of_nonneg (z.heldSlope_range c hs hs' r.1).1]
  exact mul_le_mul (z.heldSlope_range c hs hs' r.1).2 (hmax hr) (abs_nonneg _) (by norm_num)

end Feedback.Decoupling
