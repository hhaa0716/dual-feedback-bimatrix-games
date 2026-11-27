import Feedback.DecouplingColumnE2

/-! Joint regularity of the signed raw column kernel on the physical time
square. Factoring the two exponentials leaves the increment of the same
continuous primitive, even if the input changes discontinuously at a cell. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback.DecouplingColumn

theorem cross_continuous (α β : ℝ) {a : ℝ → ℝ}
    (hi : ∀ x y, IntervalIntegrable a volume x y) :
    Continuous (Function.uncurry (cross α β a)) := by
  let w (u : ℝ) := Real.exp ((α-β)*u) * a u
  let P (x : ℝ) := ∫ u in (0:ℝ)..x, w u
  have iw (x y : ℝ) : IntervalIntegrable w volume x y :=
    (hi x y).continuousOn_mul (by fun_prop)
  have hP : Continuous P := intervalIntegral.continuous_primitive iw 0
  have he : Function.uncurry (cross α β a) = fun p : ℝ × ℝ =>
      (α*β*Real.exp (-α*p.1 + β*p.2)) * (P p.1 - P p.2) := by
    funext p
    obtain ⟨t,v⟩ := p
    change (∫ u in v..t, (impulse α u t * a u) * impulse β v u) = _
    have hs : (∫ u in v..t, w u) = P t - P v := by
      dsimp only [P]
      linarith only [intervalIntegral.integral_add_adjacent_intervals (iw 0 v) (iw v t)]
    rw [← hs, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [impulse,w]
    have hexp : Real.exp (-α*(t-u))*Real.exp (-β*(u-v)) =
        Real.exp (-α*t + β*v)*Real.exp ((α-β)*u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination α * β * a u * hexp
  rw [he]
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => α*β*Real.exp (-α*p.1 + β*p.2))).mul
    ((hP.comp continuous_fst).sub (hP.comp continuous_snd))

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem rawColumn_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    let a := MatrixRun.heldSlope c z
    let g := paperGate c (MatrixRun.paperBranch c z (paperBuffer c))
    let μ := timeMean c.S a
    Measurable (Function.uncurry (rawKernel c.K μ a g)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Icc 0 c.S ×ˢ Icc 0 c.S, |rawKernel c.K μ a g p.1 p.2| ≤ B := by
  intro a g μ
  let F (p : ℝ × ℝ) := ColumnDecoupling.raw 1 (fun i => g i p.1)
    (forwardAt c.K μ a p.1) (pastDensity c.K p.1 p.2)
    (fun i j => cross (paperRate i.val) (paperRate j.val) a p.1 p.2)
  have hg (i : Fin c.K) : Continuous (g i) := by
    change Continuous (fun t => if i.val < 2*c.K/3 then
      (3/4)*paperGateFactor (MatrixRun.paperBranch c z (paperBuffer c) t) else paperTailGate c i)
    split_ifs
    · exact continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
        (MatrixRun.paperBranch_continuous c z hs hs' (paperBuffer c)))
    · exact continuous_const
  have hga (i : Fin c.K) : Continuous (fun p : ℝ × ℝ => g i p.1 * forwardAt c.K μ a p.1 i) := by
    dsimp only [μ,a]
    simp_rw [MatrixRun.column_forward_eq_paper]
    exact ((hg i).comp continuous_fst).mul ((MatrixRun.paperBranch_continuous c z hs hs' i.val).comp continuous_fst)
  have hd (i : Fin c.K) : Continuous (fun p : ℝ × ℝ => pastDensity c.K p.1 p.2 i) := by
    unfold pastDensity impulse
    fun_prop
  have hj (i j : Fin c.K) : Continuous (fun p : ℝ × ℝ =>
      g i p.1 * cross (paperRate i.val) (paperRate j.val) a p.1 p.2) :=
    ((hg i).comp continuous_fst).mul (cross_continuous _ _
      (MatrixRun.heldSlope_intervalIntegrable c z hs hs'))
  have hF : Continuous F := by
    unfold F ColumnDecoupling.raw
    exact continuous_const.mul ((((continuous_finsetSum _ fun i _ => hga i).div_const _).mul
      ((continuous_finsetSum _ fun j _ => hd j).div_const _)).sub
      ((continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => hj i j)).div_const _))
  have he (p : ℝ × ℝ) : rawKernel c.K μ a g p.1 p.2 = a p.1 * F p := by
    unfold F rawKernel ColumnDecoupling.raw
    ring
  have heq : Function.uncurry (rawKernel c.K μ a g) = fun p => a p.1 * F p := funext he
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (K := Icc 0 c.S ×ˢ Icc 0 c.S) (f := fun p => |F p|) hF.abs.continuousOn
  refine ⟨heq ▸ ((MatrixRun.heldSlope_measurable c z).comp measurable_fst).mul hF.measurable,
    4*max 0 M, by positivity, ?_⟩
  intro p hp
  rw [he, abs_mul]
  have ha := MatrixRun.heldSlope_range c z hs hs' p.1
  exact mul_le_mul ((abs_of_nonneg ha.1).trans_le ha.2)
    ((hM (mem_image_of_mem _ hp)).trans (le_max_right _ _)) (abs_nonneg _) (by norm_num)

end Feedback.DecouplingColumn
