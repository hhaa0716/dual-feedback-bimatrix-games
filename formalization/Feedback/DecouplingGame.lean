import Feedback.DecouplingRowPhysical
import Feedback.DecouplingColumnE3
import Feedback.RawConvolutionBridge
import Feedback.PhysicalCoefficients

/-! Step 3 kernel comparison with the same physical feedback row, the same
selected pure column, both physical kernels and both finite-horizon charges. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.MatrixRun
open Decoupling DecouplingColumn

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Both source-time kernels are exactly the signed per-scale bank entering
the shared-weight support optimization. X and Y may already include κ. -/
theorem sourceKernel_score_eq (t v X Y : ℝ) :
    sourceRowKernel c z t v*X + paperYSourceKernel c z t v*Y =
      (∑ i : Fin c.K, impulse (paperRate i.val) v t * heldSlope c z t *
        (physicalU c z i v*X + physicalV c z i v*Y))/(c.K:ℝ) := by
  let g := fun i : Fin c.K => paperGate c (paperBranch c z (paperBuffer c)) i v
  let A := fun i : Fin c.K => paperBranch c z i.val v
  let U := fun i : Fin c.K => physicalU c z i v
  let B := ColumnDecoupling.coefficient g A A
  let d := fun i : Fin c.K => impulse (paperRate i.val) v t
  let a := heldSlope c z t
  have hcol (i : Fin c.K) : physicalV c z i v = (3/4)*B i := by
    unfold physicalV ScaleCoefficients.column B ColumnDecoupling.coefficient
    dsimp only [g,A]
    ring
  simp_rw [hcol]
  change a*((∑ i, U i*d i)/(c.K:ℝ))*X +
      ((3/4)*a*((∑ i, d i*B i)/(c.K:ℝ)))*Y =
      (∑ i, d i*a*(U i*X + 3/4*B i*Y))/(c.K:ℝ)
  calc
    _ = ((∑ i, U i*d i)*(a*X) + (∑ i, d i*B i)*((3/4)*a*Y))/(c.K:ℝ) := by ring
    _ = _ := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply congrArg (fun u : ℝ => u/(c.K:ℝ))
      exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem charge_unit {raw ref e x : ℝ} (hh : raw ≤ ref+e) (hx : x ∈ Icc 0 1) :
    raw*x ≤ ref*x+|e| := by
  have h := mul_le_mul_of_nonneg_right hh hx.1
  have h1 : e*x ≤ |e| := calc
    _ ≤ |e*x| := le_abs_self _
    _ = |e| * x := by rw [abs_mul,abs_of_nonneg hx.1]
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hx.2
  linarith only [h,h1]

/-- The pointwise comparison is simultaneous for every pure column, so a
column may be selected using the later observation time t. The two displayed
mean charges are on the exact causal integration domain of (4.9). -/
theorem paper_kernel_decoupling (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    let g := paperGate c (paperBranch c z (paperBuffer c))
    let a := heldSlope c z
    (∀ t ∈ Icc 0 c.S, ∀ v ∈ Icc 0 t, ∀ j : Fin n,
      let X := payoffScale s * heldRowSignal c z (fun i => z.R i j) v
      let Y := payoffScale s * heldRowSignal c z (fun i => z.C i j) v
      rawRowKernel c z t v * X + rawKernel c.K (timeMean c.S a) a g t v * Y ≤
        sourceRowKernel c z t v * X + paperYSourceKernel c z t v * Y +
        |rowError c z t v| + |paperYE3 c z t v|) ∧
    (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |rowError c z t v|)/c.S +
      (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |paperYE3 c z t v|)/c.S ≤
        60/(c.K:ℝ) + 84*ErrorLedger.h₁ + 198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c := by
  have hX := paper_row_kernel_E1 c z hs hs'
  have hY := paper_column_kernel_E3 c z hs hs'
  have hκ := payoffScale_bounds hs hs'
  have hu (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (v : ℝ) :
      payoffScale s*heldRowSignal c z p v ∈ Icc 0 1 := by
    have h := heldRowSignal_mem c z (by linarith) (by linarith) p hp v
    exact ⟨mul_nonneg hκ.1.le h.1, (mul_le_of_le_one_right hκ.1.le h.2).trans hκ.2⟩
  refine ⟨?_, (add_le_add hX.2 hY.2).trans_eq (by ring)⟩
  intro t ht v hv j
  have hr := charge_unit (hX.1 t ht v hv) (hu _ (fun i => z.Runit i j) v)
  have hc := charge_unit (hY.1 t v hv.1 hv.2 ht.2) (hu _ (fun i => z.Cunit i j) v)
  dsimp only
  linarith only [hr,hc]

private theorem interval_le_dom {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (hf : ∀ v ∈ Icc 0 t, 0 ≤ f v) (hg : IntervalIntegrable g volume 0 t)
    (hle : ∀ v ∈ Icc 0 t, f v ≤ g v) : (∫ v in (0:ℝ)..t, f v) ≤ ∫ v in (0:ℝ)..t, g v := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  apply integral_mono_of_nonneg _ hg.1 _ <;>
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) t) measurableSet_Ioc] with v hv
  · exact hf v ⟨hv.1.le,hv.2⟩
  · exact hle v ⟨hv.1.le,hv.2⟩

/-- Integrating the positive one-sided loss directly allows a future column
to vary freely with observation time. -/
theorem paper_kernel_loss_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (pick : ℝ → Fin n) :
    let a := heldSlope c z
    let g := paperGate c (paperBranch c z (paperBuffer c))
    let excess := fun t v =>
      let X := payoffScale s*heldRowSignal c z (fun i => z.R i (pick t)) v
      let Y := payoffScale s*heldRowSignal c z (fun i => z.C i (pick t)) v
      max (rawRowKernel c z t v*X + rawKernel c.K (timeMean c.S a) a g t v*Y -
        (sourceRowKernel c z t v*X + paperYSourceKernel c z t v*Y)) 0
    (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, excess t v)/c.S ≤
      60/(c.K:ℝ) + 84*ErrorLedger.h₁ + 198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c := by
  intro a g excess
  let r := fun t v => |rowError c z t v|
  let y := fun t v => |paperYE3 c z t v|
  let R := fun t : ℝ => ∫ v in (0:ℝ)..t, r t v
  let Y := fun t : ℝ => ∫ v in (0:ℝ)..t, y t v
  have hc := (rowError_continuous c z hs hs').abs
  have hiR (t : ℝ) : IntervalIntegrable (r t) volume 0 t :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hR : IntervalIntegrable R volume 0 c.S :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := r) hc continuous_id).intervalIntegrable _ _
  have hiY := paper_column_E3_integrable c z hs hs'
  have hh := paper_kernel_decoupling c z hs hs'
  have hslice (t : ℝ) (ht : t ∈ Icc 0 c.S) :
      (∫ v in (0:ℝ)..t, excess t v) ≤ R t + Y t := by
    have h := interval_le_dom ht.1 (f := excess t) (g := fun v => r t v+y t v)
      (fun _ _ => le_max_right _ _) ((hiR t).add (hiY.1 t)) (fun v hv => by
        have hp := hh.1 t ht v hv (pick t)
        dsimp only at hp
        exact max_le (by dsimp only [r,y,a,g]; linarith only [hp])
          (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [intervalIntegral.integral_add (f := r t) (g := y t) (hiR t) (hiY.1 t)] at h
    exact h
  have h := interval_le_dom c.S_pos.le (f := fun t => ∫ v in (0:ℝ)..t, excess t v)
    (g := fun t => R t+Y t) (fun t ht => intervalIntegral.integral_nonneg ht.1 (fun _ _ => le_max_right _ _))
    (hR.add hiY.2) hslice
  rw [intervalIntegral.integral_add (f := R) (g := Y) hR hiY.2] at h
  apply (div_le_div_of_nonneg_right h c.S_pos.le).trans
  rw [add_div]
  exact hh.2

end Feedback.MatrixRun
