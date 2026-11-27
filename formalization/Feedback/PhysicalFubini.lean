import Feedback.PhysicalCoefficients
import Feedback.TimeSupport
import Feedback.RawFubini

/-! Reorder the signed contribution on the time triangle. The feedback row
and branch coefficients are fixed at the source time. The responding
column is chosen at the observation time. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.MatrixRun
open TimeSupport WeightedTest
variable {m n : ℕ} {s v : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s v)

def physicalSignedSource (pick : ℝ → Fin n) (i : Fin c.K) (t τ : ℝ) : ℝ :=
  (impulse (paperRate i.val) τ t * heldSlope c z t) *
    (physicalU c z i τ * (payoffScale s * base z.R (z.sourceRow c τ) (pick t)) +
     physicalV c z i τ * (payoffScale s * base z.C (z.sourceRow c τ) (pick t)))

private theorem measurable_lookup {N n : ℕ} (table : Fin N → Fin n → ℝ)
    (idx : ℝ → Fin N) (pick : ℝ → Fin n) (hi : Measurable idx) (hp : Measurable pick) :
    Measurable (fun p : ℝ × ℝ => table (idx p.2) (pick p.1)) := by
  let f (j : Fin N × Fin n) := table j.1 j.2
  have h : Measurable f := measurable_of_finite f
  exact h.comp ((hi.comp measurable_snd).prodMk (hp.comp measurable_fst))

theorem physicalSignedSource_measurable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) (i : Fin c.K) :
    Measurable (Function.uncurry (physicalSignedSource c z pick i)) := by
  have ht (P : Fin m → Fin n → ℝ) : Measurable (fun p : ℝ × ℝ =>
      base P (z.sourceRow c p.2) (pick p.1)) := by
    exact measurable_lookup (fun j : Fin c.T => base P (feedbackRow s (z.firstDual j.val)))
      (cell c) pick (cell_measurable c) hpick
  have hi : Measurable (fun p : ℝ × ℝ => impulse (paperRate i.val) p.2 p.1) := by
    unfold impulse; fun_prop
  exact (hi.mul ((heldSlope_measurable c z).comp measurable_fst)).mul
    ((((physicalU_continuous c z hs hs' i).measurable.comp measurable_snd).mul
      ((ht z.R).const_mul (payoffScale s))).add
    (((physicalV_continuous c z hs hs' i).measurable.comp measurable_snd).mul
      ((ht z.C).const_mul (payoffScale s))))

theorem physicalSignedSource_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (i : Fin c.K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 c.S, ∀ τ ∈ Ioc 0 t, |physicalSignedSource c z pick i t τ| ≤ M := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr c.S_pos.le)
    (((physicalU_continuous c z hs hs' i).abs.add
      (physicalV_continuous c z hs hs' i).abs).continuousOn)
  let M := |physicalU c z i x|+|physicalV c z i x|
  have hm : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr := paperRate_pos i.val
  refine ⟨(paperRate i.val * 4)*M, by positivity, ?_⟩
  intro t ht τ hτ
  let q := z.sourceRow c τ
  have hq : isRowMix q := feedbackRow_mix s _ (by linarith) (by linarith)
  have hk := payoffScale_bounds hs hs'
  have unit (P : Fin m → Fin n → ℝ) (hP : ∀ j k, 0 ≤ P j k ∧ P j k ≤ 1)
      (u : ℝ) : |u*(payoffScale s * base P q (pick t))| ≤ |u| := by
    have h := rowPay_bounds _ _ hq (fun j => hP j (pick t))
    change 0 ≤ base P q (pick t) ∧ base P q (pick t) ≤ 1 at h
    rw [abs_mul, abs_of_nonneg (mul_nonneg hk.1.le h.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right hk.1.le h.2).trans hk.2)
  have hp := (abs_add_le _ _).trans (add_le_add (unit z.R z.Runit (physicalU c z i τ))
    (unit z.C z.Cunit (physicalV c z i τ)))
  have hh := hx (show τ ∈ Icc 0 c.S from ⟨hτ.1.le,hτ.2.trans ht.2⟩)
  have hk₀ : 0 ≤ impulse (paperRate i.val) τ t := mul_nonneg hr.le (Real.exp_pos _).le
  have hk₁ : impulse (paperRate i.val) τ t ≤ paperRate i.val :=
    mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sub_nonneg.mpr hτ.2)))
  have ha := heldSlope_range c z hs hs' t
  unfold physicalSignedSource
  rw [abs_mul, abs_of_nonneg (mul_nonneg hk₀ ha.1)]
  exact mul_le_mul (mul_le_mul hk₁ ha.2 ha.1 hr.le) (hp.trans hh) (abs_nonneg _) (by positivity)

/-- Observer-first integration of the finite signed bank equals the mean of
the source-first column integrals, even when one signed coefficient is negative. -/
theorem physical_raw_swap (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ τ in (0:ℝ)..t,
      (∑ i : Fin c.K, physicalSignedSource c z pick i t τ)/c.K) =
    timeMean c.S (fun τ => (∑ i : Fin c.K, columnIntegral (payoffScale s) (paperRate i.val) τ c.S
      (physicalU c z i τ) (physicalV c z i τ) (heldSlope c z) pick
      (base z.R (z.sourceRow c τ)) (base z.C (z.sourceRow c τ)))/c.K) := by
  let F := physicalSignedSource c z pick
  have hm (i : Fin c.K) : Measurable (Function.uncurry (F i)) :=
    physicalSignedSource_measurable c z hs hs' pick hpick i
  choose B hB hbound using physicalSignedSource_bound c z hs hs' pick
  let G (t τ : ℝ) := (∑ i, F i t τ)/(c.K:ℝ)
  have hG : Measurable (Function.uncurry G) := (Finset.measurable_sum _ (fun i _ => hm i)).div_const _
  have hb (t : ℝ) (ht : t ∈ Ioc 0 c.S) (τ : ℝ) (hτ : τ ∈ Ioc 0 t) :
      |G t τ| ≤ (∑ i, B i)/(c.K:ℝ) := by
    unfold G
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg c.K : (0:ℝ) ≤ c.K)]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hbound i t ht τ hτ)) (Nat.cast_nonneg _)
  have hswap := causal_triangle_swap (div_nonneg (Finset.sum_nonneg fun i _ => hB i)
    (Nat.cast_nonneg _)) G hG hb
  unfold timeMean
  congr 1
  rw [intervalIntegral.integral_of_le c.S_pos.le, intervalIntegral.integral_of_le c.S_pos.le]
  calc
    _ = ∫ t in Ioc 0 c.S, ∫ τ in Ioc 0 t, G t τ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun t ht => intervalIntegral.integral_of_le ht.1.le
    _ = _ := hswap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro τ hτ
      have hi (i : Fin c.K) : IntegrableOn (fun t => F i t τ) (Ioc τ c.S) := by
        apply IntegrableOn.of_bound measure_Ioc_lt_top
          (((hm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (B i)
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
        exact hbound i t ⟨hτ.1.trans ht.1,ht.2⟩ τ ⟨hτ.1,ht.1.le⟩
      dsimp only [G]
      rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
      apply congrArg (·/(c.K:ℝ))
      apply Finset.sum_congr rfl
      intro i _
      exact (intervalIntegral.integral_of_le hτ.2).symm

end Feedback.MatrixRun
