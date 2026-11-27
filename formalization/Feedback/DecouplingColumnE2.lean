import Feedback.DecouplingColumn
import Feedback.DecouplingColumnSum
import Feedback.DecouplingColumnTail
import Feedback.PaperGate

/-! The physical column kernel, its mixed-time slow/fast coefficient
and the explicit nonnegative E₂ with normalized causal mass at most 38/K. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback.DecouplingColumn
noncomputable section

def forwardAt (K : ℕ) (μ : ℝ) (a : ℝ → ℝ) (s : ℝ) (i : Fin K) : ℝ :=
  filterConvolution (paperRate i.val) μ a s

def pastDensity (K : ℕ) (s v : ℝ) (i : Fin K) : ℝ := impulse (paperRate i.val) v s

/-- Column kernel before off-diagonal cancellation. -/
def rawKernel (K : ℕ) (μ : ℝ) (a : ℝ → ℝ) (g : Fin K → ℝ → ℝ) (s v : ℝ) : ℝ :=
  ColumnDecoupling.raw (a s) (fun i => g i s) (forwardAt K μ a s) (pastDensity K s v)
    (fun i j => cross (paperRate i.val) (paperRate j.val) a s v)

/-- The Appendix's B-tilde, evaluated with its physical forward and backward filters. -/
def mixedCoefficient (K : ℕ) (μ S : ℝ) (a : ℝ → ℝ) (g : Fin K → ℝ → ℝ) (s v : ℝ) :
    Fin K → ℝ :=
  ColumnDecoupling.coefficient (fun i => g i s) (forwardAt K μ a s)
    (fun i => future (paperRate i.val) S a v)

def mixedKernel (K : ℕ) (μ S : ℝ) (a : ℝ → ℝ) (g : Fin K → ℝ → ℝ) (s v : ℝ) : ℝ :=
  (3/4)*a s*((∑ i, pastDensity K s v i * mixedCoefficient K μ S a g s v i)/(K:ℝ))

theorem rawKernel_le_mixed (K : ℕ) {μ S s v : ℝ} (hμ : μ ∈ Icc 0 4)
    (hv : 0 ≤ v) (hvs : v ≤ s) (hs : s ≤ S) {a : ℝ → ℝ} (ha : Measurable a)
    (har : ∀ t, a t ∈ Icc 0 4) (g : Fin K → ℝ → ℝ) (hg : ∀ i t, g i t ∈ Icc 0 3) :
    rawKernel K μ a g s v ≤ mixedKernel K μ S a g s v + DecouplingColumnTail.error K s v := by
  let A := forwardAt K μ a s
  let B (i : Fin K) := future (paperRate i.val) S a v
  let d := pastDensity K s v
  let e (i : Fin K) := Real.exp (-paperRate i.val*(s-v))
  let I (i j : Fin K) := cross (paperRate i.val) (paperRate j.val) a s v
  have hd (i : Fin K) : 0 ≤ d i := mul_nonneg (paperRate_pos i.val).le (Real.exp_pos _).le
  have he (i : Fin K) : 0 ≤ e i := (Real.exp_pos _).le
  have hA (i : Fin K) : A i ∈ Icc 0 4 := by
    refine ⟨?_, forward_le_four (paperRate_pos i.val).le hμ.2 (hv.trans hvs) ha har⟩
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hμ.1)
      (intervalIntegral.integral_nonneg (hv.trans hvs) fun τ _ =>
        mul_nonneg (mul_nonneg (paperRate_pos i.val).le (Real.exp_pos _).le) (har τ).1)
  have h := ColumnDecoupling.split (har s).1 (fun i => g i s) A B d (fun i => 4*e i) I
    (fun i => (hg i s).1)
    (fun i => cross_nonneg (paperRate_pos i.val).le (paperRate_pos i.val).le hvs (fun t => (har t).1))
    (fun i j _ => cross_forward_lower (paperRate_pos i.val).le (paperRate_pos j.val).le
      hμ.2 hv hvs ha har)
    (fun i j _ => cross_backward_lower (paperRate_pos i.val).le (paperRate_pos j.val).le
      hvs hs ha har)
  have charge := ColumnDecoupling.error_le_charges (har s) (fun i => g i s) A d e
    (fun i => hg i s) hA hd he
  rw [ColumnDecoupling.charge_sum d e] at charge
  apply h.trans
  apply add_le_add le_rfl
  refine charge.trans_eq ?_
  unfold DecouplingColumnTail.error DecouplingColumnTail.diagonal DecouplingColumnTail.crossTail
  dsimp only [DecouplingColumnTail.pairTail, d, e, pastDensity]
  ring

/-- Uniform pointwise comparison and the actual normalized L¹ norm of E₂. -/
theorem physical_E2 (K : ℕ) (hK : 0 < K) {μ S : ℝ} (hμ : μ ∈ Icc 0 4) (hS : 0 < S)
    {a : ℝ → ℝ} (ha : Measurable a) (har : ∀ t, a t ∈ Icc 0 4)
    (g : Fin K → ℝ → ℝ) (hg : ∀ i t, g i t ∈ Icc 0 3) :
    (∀ s v : ℝ, 0 ≤ v → v ≤ s → s ≤ S →
      rawKernel K μ a g s v ≤ mixedKernel K μ S a g s v + DecouplingColumnTail.error K s v) ∧
    (∫ s in (0:ℝ)..S, ∫ v in (0:ℝ)..s, |DecouplingColumnTail.error K s v|)/S ≤ 38/(K:ℝ) :=
  ⟨fun _ _ hv hvs hs => rawKernel_le_mixed K hμ hv hvs hs ha har g hg,
   DecouplingColumnTail.error_mean K hK hS⟩

end
end Feedback.DecouplingColumn

namespace Feedback.MatrixRun
noncomputable section
open DecouplingColumn
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem column_forward_eq_paper (u : ℝ) (k : Fin c.K) :
    forwardAt c.K (timeMean c.S (heldSlope c z)) (heldSlope c z) u k =
      paperBranch c z k.val u := filterConvolution_eq_expFilter .. 

/-- No independent input signal or gate data enter the applied column-kernel
estimate on either of the two concrete matrix-run schedules. -/
theorem paper_column_kernel_E2 (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    let a := heldSlope c z
    let g := paperGate c (paperBranch c z (paperBuffer c))
    let μ := timeMean c.S a
    (∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ c.S →
      rawKernel c.K μ a g u v ≤ mixedKernel c.K μ c.S a g u v + DecouplingColumnTail.error c.K u v) ∧
    (∫ u in (0:ℝ)..c.S, ∫ v in (0:ℝ)..u, |DecouplingColumnTail.error c.K u v|)/c.S ≤ 38/(c.K:ℝ) := by
  have hμ := heldSlope_mean_range c z hs hs'
  apply physical_E2 c.K c.K_pos ⟨le_trans (by norm_num) hμ.1, hμ.2⟩ c.S_pos
    (heldSlope_measurable c z) (heldSlope_range c z hs hs')
  exact paperGate_range c _

end
end Feedback.MatrixRun
