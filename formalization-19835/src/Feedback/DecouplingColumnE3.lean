import Feedback.DecouplingColumnE2
import Feedback.DecouplingColumnFubini
import Feedback.DecouplingShift
import Feedback.PhysicalTracking

/-! The column kernel with every coefficient sampled at the source time. Its
single nonnegative error is charged on the true causal triangle, including
the time reversal used to estimate the forward/backward mismatch. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback.MatrixRun
open DecouplingColumn ColumnDecoupling

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def paperYBackward (i : Fin c.K) : ℝ → ℝ := Bidirectional.backward (paperRate i.val) c.S (heldSlope c z)

def paperYSourceKernel (t v : ℝ) : ℝ :=
  let A := fun k : Fin c.K => paperBranch c z k.val v
  let g := fun k => paperGate c (paperBranch c z (paperBuffer c)) k v
  (3/4) * heldSlope c z t * ((∑ i, pastDensity c.K t v i * coefficient g A A i)/(c.K:ℝ))

def paperYShiftCore (i : Fin c.K) (p : ℝ × ℝ) : ℝ :=
  (3/4)*impulse (paperRate i.val) p.2 p.1 * |paperShift c z (paperYBackward c z) i p.2 p.1|

def paperYShiftDensity (t v : ℝ) : ℝ :=
  (∑ i, heldSlope c z t * paperYShiftCore c z i (t,v))/(c.K:ℝ)

def paperYE3 (t v : ℝ) : ℝ := DecouplingColumnTail.error c.K t v + paperYShiftDensity c z t v

private theorem coefficient_cont {K : ℕ} {g A B : Fin K → ℝ × ℝ → ℝ}
    (hg : ∀ i, Continuous (g i)) (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (r : Fin K) : Continuous (fun p => coefficient (fun i => g i p) (fun i => A i p)
      (fun i => B i p) r) := by
  unfold coefficient
  exact ((continuous_finsetSum _ fun i _ => (hg i).mul (hA i)).sub
    ((hg r).mul (continuous_finsetSum _ fun i _ => hB i))).div_const _

private theorem paperYShiftCore_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (i : Fin c.K) :
    Continuous (paperYShiftCore c z i) := by
  have hA (k : Fin c.K) := paperBranch_continuous c z hs hs' k.val
  have hg (k : Fin c.K) : Continuous (paperGate c (paperBranch c z (paperBuffer c)) k) := by
    change Continuous (fun t => if k.val < 2*c.K/3 then
      (3/4)*paperGateFactor (paperBranch c z (paperBuffer c) t) else paperTailGate c k)
    split_ifs
    · exact continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
        (paperBranch_continuous c z hs hs' (paperBuffer c)))
    · exact continuous_const
  have hB (k : Fin c.K) : Continuous (paperYBackward c z k) :=
    Bidirectional.backward_continuous _ _ (heldSlope_intervalIntegrable c z hs hs')
  have mixed := coefficient_cont (fun k => (hg k).comp continuous_fst)
    (fun k => (hA k).comp continuous_fst) (fun k => (hB k).comp continuous_snd) i
  have src := coefficient_cont (fun k => (hg k).comp continuous_snd)
    (fun k => (hA k).comp continuous_snd) (fun k => (hA k).comp continuous_snd) i
  exact (by unfold impulse; fun_prop :
    Continuous (fun p : ℝ × ℝ => (3/4:ℝ)*impulse (paperRate i.val) p.2 p.1)).mul (mixed.sub src).abs

private theorem shift_nonnegative (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t v : ℝ) :
    0 ≤ paperYShiftDensity c z t v := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (heldSlope_range c z hs hs' t).1
  exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (paperRate_pos i.val).le
    (Real.exp_pos _).le)) (abs_nonneg _)

theorem paper_column_E3_nonneg (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t v : ℝ) :
    0 ≤ paperYE3 c z t v :=
  add_nonneg (DecouplingColumnTail.error_nonneg c.K t v) (shift_nonnegative c z hs hs' t v)

private theorem shift_algebra {K : ℕ} {a : ℝ} (ha : 0 ≤ a) (d F G : Fin K → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    (3/4)*a*((∑ i, d i*F i)/(K:ℝ)) ≤
      (3/4)*a*((∑ i, d i*G i)/(K:ℝ)) + (∑ i, a*((3/4)*d i*|F i-G i|))/(K:ℝ) := by
  have h (i : Fin K) : ((3/4)*a)*(d i*F i) ≤ ((3/4)*a)*(d i*G i) + a*((3/4)*d i*|F i-G i|) := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (F i-G i))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) ha) (hd i))
    linarith only [hh]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg K)
  simpa only [add_div, mul_div_assoc] using hdiv

theorem paper_column_kernel_pointwise (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {t v : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t) (ht : t ≤ c.S) :
    rawKernel c.K (timeMean c.S (heldSlope c z)) (heldSlope c z)
      (paperGate c (paperBranch c z (paperBuffer c))) t v ≤
      paperYSourceKernel c z t v + paperYE3 c z t v := by
  let A (u : ℝ) (k : Fin c.K) := paperBranch c z k.val u
  let g (u : ℝ) (k : Fin c.K) := paperGate c (paperBranch c z (paperBuffer c)) k u
  let B (i : Fin c.K) := paperYBackward c z i v
  have he := (paper_column_kernel_E2 c z hs hs').1 t v hv hvt ht
  have hx := shift_algebra (heldSlope_range c z hs hs' t).1 (pastDensity c.K t v)
    (coefficient (g t) (A t) B) (coefficient (g v) (A v) (A v))
    (fun i => mul_nonneg (paperRate_pos i.val).le (Real.exp_pos _).le)
  change _ ≤ paperYSourceKernel c z t v + paperYShiftDensity c z t v at hx
  unfold mixedKernel mixedCoefficient at he
  have hAt : forwardAt c.K (timeMean c.S (heldSlope c z)) (heldSlope c z) t = A t :=
    funext fun k => column_forward_eq_paper c z t k
  rw [hAt] at he
  change _ ≤ (3/4)*heldSlope c z t *((∑ i, pastDensity c.K t v i *
    coefficient (g t) (A t) B i)/(c.K:ℝ)) + DecouplingColumnTail.error c.K t v at he
  unfold paperYE3
  linarith only [he,hx]

private theorem shift_source_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t : ℝ) :
    Continuous (paperYShiftDensity c z t) := by
  exact (continuous_finsetSum _ (fun k _ => continuous_const.mul
    ((paperYShiftCore_continuous c z hs hs' k).comp
      (continuous_const.prodMk continuous_id)))).div_const _

private theorem e3_inner_eq (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t : ℝ) :
    (∫ v in (0:ℝ)..t, |paperYE3 c z t v|) = (∫ v in (0:ℝ)..t, DecouplingColumnTail.error c.K t v) +
      ∫ v in (0:ℝ)..t, paperYShiftDensity c z t v := by
  have hE (v : ℝ) := add_nonneg (DecouplingColumnTail.error_nonneg c.K t v)
    (shift_nonnegative c z hs hs' t v)
  simp only [paperYE3, abs_of_nonneg (hE _)]
  have h1 : Continuous (fun v : ℝ => DecouplingColumnTail.error c.K t v) :=
    (DecouplingColumnTail.error_continuous c.K).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add (h1.intervalIntegrable 0 t)
    ((shift_source_continuous c z hs hs' t).intervalIntegrable 0 t)

/-- Integrability on both levels of the causal time triangle, for use when
integrating the comparison of the signed physical kernels. -/
theorem paper_column_E3_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (∀ t : ℝ, IntervalIntegrable (fun v => |paperYE3 c z t v|) volume 0 t) ∧
    IntervalIntegrable (fun t => ∫ v in (0:ℝ)..t, |paperYE3 c z t v|) volume 0 c.S := by
  constructor
  · intro t
    have h1 : Continuous (fun v : ℝ => DecouplingColumnTail.error c.K t v) :=
      (DecouplingColumnTail.error_continuous c.K).comp (continuous_const.prodMk continuous_id)
    exact ((h1.add (shift_source_continuous c z hs hs' t)).abs).intervalIntegrable 0 t
  · simp only [e3_inner_eq c z hs hs']
    apply ((DecouplingColumnTail.error_inner_continuous c.K).intervalIntegrable 0 c.S).add
    exact outer_intervalIntegrable c.S_pos.le (heldSlope c z) (heldSlope_measurable c z)
      (fun t => (abs_of_nonneg (heldSlope_range c z hs hs' t).1).trans_le (heldSlope_range c z hs hs' t).2)
      (paperYShiftCore c z) (paperYShiftCore_continuous c z hs hs')

private theorem e3_split_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |paperYE3 c z t v|)/c.S =
      (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |DecouplingColumnTail.error c.K t v|)/c.S +
      (∫ v in (0:ℝ)..c.S, (∑ i, paperShiftError c z (paperYBackward c z) i v)/(c.K:ℝ))/c.S := by
  let a := heldSlope c z
  let H := paperYShiftCore c z
  have hH := paperYShiftCore_continuous c z hs hs'
  have ha (u : ℝ) : |a u| ≤ 4 := by
    have hh := heldSlope_range c z hs hs' u
    exact (abs_of_nonneg hh.1).trans_le hh.2
  simp only [e3_inner_eq c z hs hs', abs_of_nonneg (DecouplingColumnTail.error_nonneg ..)]
  have hSI : IntervalIntegrable (fun t => ∫ v in (0:ℝ)..t, paperYShiftDensity c z t v) volume 0 c.S :=
    outer_intervalIntegrable c.S_pos.le a (heldSlope_measurable c z) ha H hH
  rw [intervalIntegral.integral_add
    ((DecouplingColumnTail.error_inner_continuous c.K).intervalIntegrable 0 c.S) hSI, add_div]
  congr 1
  refine (triangle_mean_swap c.S_pos.le a (heldSlope_measurable c z) ha H hH).trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  apply congrArg (· / (c.K:ℝ))
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [paperShiftError,H,paperYShiftCore,a]
  ring

/-- On the two actual schedules the source-time kernel has one positive
majorant, whose mean absolute mass is charged at the paper constants. -/
theorem paper_column_kernel_E3 (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (∀ t v : ℝ, 0 ≤ v → v ≤ t → t ≤ c.S →
      rawKernel c.K (timeMean c.S (heldSlope c z)) (heldSlope c z)
        (paperGate c (paperBranch c z (paperBuffer c))) t v ≤
        paperYSourceKernel c z t v + paperYE3 c z t v) ∧
    (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |paperYE3 c z t v|)/c.S ≤
      39/(c.K:ℝ) + 72*ErrorLedger.h₁ + 198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c := by
  refine ⟨fun _ _ hv hvt ht => paper_column_kernel_pointwise c z hs hs' hv hvt ht, ?_⟩
  let D (j : Fin c.K) (v : ℝ) := |paperYBackward c z j v - paperBranch c z j.val v|
  have hc (j : Fin c.K) : Continuous (D j) :=
    ((Bidirectional.backward_continuous _ _ (heldSlope_intervalIntegrable c z hs hs')).sub
      (paperBranch_continuous c z hs hs' j.val)).abs
  have hI := (continuous_finsetSum Finset.univ fun j _ => hc j).intervalIntegrable (μ := volume) 0 c.S
  have hshift := paper_shift_mean c z hs hs' (paperYBackward c z) hI
  have htrack := paper_backward_tracking c z hs hs'
  have hmean :
      ((∫ v in (0:ℝ)..c.S, ∑ j, D j v)/c.S)/(c.K:ℝ) ≤
        22*ErrorLedger.rootTerm c + 4*ErrorLedger.h₀ c := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable 0 c.S), Finset.sum_div]
    exact htrack
  have hcharge : 9/(c.K:ℝ)*((∫ v in (0:ℝ)..c.S, ∑ j, D j v)/c.S) ≤
      198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c := by
    let Q := (∫ v in (0:ℝ)..c.S, ∑ j, D j v)/c.S
    change 9/(c.K:ℝ)*Q ≤ _
    calc
      _ = 9*(Q/(c.K:ℝ)) := by ring
      _ ≤ 9*(22*ErrorLedger.rootTerm c + 4*ErrorLedger.h₀ c) :=
        mul_le_mul_of_nonneg_left hmean (by norm_num)
      _ = _ := by ring
  rw [e3_split_mean c z hs hs']
  have h2 := DecouplingColumnTail.error_mean c.K c.K_pos c.S_pos
  dsimp only [D] at hcharge
  calc
    _ ≤ _ := add_le_add h2 hshift
    _ ≤ 38/(c.K:ℝ) + ((1/(c.K:ℝ) + 72*ErrorLedger.h₁) +
        (198*ErrorLedger.rootTerm c + 36*ErrorLedger.h₀ c)) :=
      add_le_add le_rfl (add_le_add le_rfl hcharge)
    _ = _ := by ring

end Feedback.MatrixRun
