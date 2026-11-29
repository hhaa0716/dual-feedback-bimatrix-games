import Feedback.RawConvolutionBridge
import Feedback.RawWindow

/-! Bounded measurable payoff tests on the physical observation window. -/
noncomputable section
open MeasureTheory Set
namespace Feedback

/-- Regularity used when finite sums of measured payoff terms are integrated.
Only positive clock times enter the uniform bound. -/
structure WindowBound (S : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, |f t| ≤ C

namespace WindowBound
variable {S : ℝ} {f g : ℝ → ℝ}

theorem regular (hf : WindowBound S f) {t : ℝ} (ht : t ∈ Icc 0 S) :
    IntegrableOn f (Ioc 0 t) := by
  obtain ⟨C,_,hC⟩ := hf.bounded
  apply IntegrableOn.of_bound measure_Ioc_lt_top hf.measurable.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with u hu
  exact hC u ⟨hu.1.le,hu.2.trans ht.2⟩

theorem const (b : ℝ) : WindowBound S (fun _ => b) :=
  ⟨measurable_const,⟨|b|,abs_nonneg _,fun _ _ => le_rfl⟩⟩

theorem add (hf : WindowBound S f) (hg : WindowBound S g) :
    WindowBound S (fun t => f t + g t) := by
  obtain ⟨F,hF,hf'⟩ := hf.bounded
  obtain ⟨G,hG,hg'⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable,⟨F+G,add_nonneg hF hG,fun t ht =>
    (abs_add_le ..).trans (add_le_add (hf' t ht) (hg' t ht))⟩⟩

theorem sub (hf : WindowBound S f) (hg : WindowBound S g) :
    WindowBound S (fun t => f t - g t) := by
  obtain ⟨F,hF,hf'⟩ := hf.bounded
  obtain ⟨G,hG,hg'⟩ := hg.bounded
  refine ⟨hf.measurable.sub hg.measurable,⟨F+G,add_nonneg hF hG,fun t ht => ?_⟩⟩
  simpa only [sub_eq_add_neg,abs_neg] using
    (abs_add_le (f t) (-g t)).trans (add_le_add (hf' t ht) ((abs_neg (g t)).le.trans (hg' t ht)))

theorem mul (hf : WindowBound S f) (hg : WindowBound S g) :
    WindowBound S (fun t => f t * g t) := by
  obtain ⟨F,hF,hf'⟩ := hf.bounded
  obtain ⟨G,hG,hg'⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable,⟨F*G,mul_nonneg hF hG,fun t ht => ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul (hf' t ht) (hg' t ht) (abs_nonneg _) hF

end WindowBound

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem held_payoff_regular (hs : 0 < s) (hs' : s ≤ 1/2)
    (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    WindowBound c.S (heldRowSignal c z q) := by
  refine ⟨heldRowSignal_measurable c z q,⟨1,zero_le_one,fun t _ => ?_⟩⟩
  exact (abs_of_nonneg (heldRowSignal_mem c z hs hs' q hq t).1).le.trans
    (heldRowSignal_mem c z hs hs' q hq t).2

theorem causal_payoff_regular (hs : 0 < s) (hs' : s ≤ 1/2)
    (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    WindowBound c.S (causalPayoff c z q) := by
  let X := heldRowSignal c z q
  have hm (k : Fin c.K) : Measurable (fun t => ∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t * X v) := by
    let F (t v : ℝ) := if 0 < v ∧ v ≤ t then impulse ((1/64:ℝ)^k.val) v t * X v else 0
    have hi : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry impulse
      apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)) _ measurable_const
      exact (by fun_prop : Measurable (fun p : ℝ × ℝ =>
        ((1/64:ℝ)^k.val)*Real.exp (-((1/64:ℝ)^k.val)*(p.1-p.2)))).mul
          ((heldRowSignal_measurable c z q).comp measurable_snd)
    have heq (t : ℝ) : (∫ v, F t v) = ∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t * X v := by
      simpa only [F,Set.indicator_apply,Set.mem_Ioc] using
        (integral_indicator (μ := volume) (f := fun v => impulse ((1/64:ℝ)^k.val) v t * X v)
          (s := Ioc 0 t) measurableSet_Ioc)
    simpa only [← heq] using hi.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨measurable_const.mul (Finset.measurable_sum _ fun k _ => hm k),⟨1,zero_le_one,?_⟩⟩
  intro t ht
  have hnon : 0 ≤ causalPayoff c z q t := by
    unfold causalPayoff
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      integral_nonneg fun v => mul_nonneg (by unfold impulse; positivity)
        (heldRowSignal_mem c z hs hs' q hq v).1)
  rw [abs_of_nonneg hnon]
  have heq := physicalCenter_expanded c z hs hs' q hq t ht
  have hx : isRowMix (physicalCenter c z t) := rowMix_anchor c.K_pos z.anchorMix
    (fun k => z.continuousBranch_mix c hs hs' k.val k.isLt _ (cellFraction_mem c ht).1)
  have htr := (initialTransient_bounds c z q hq t ht.1).1
  linarith only [heq,(rowPay_bounds _ _ hx hq).2,(rowPay_bounds _ _ z.anchorMix hq).1,htr]

end MatrixRun
end Feedback
