import Feedback.RawProjection
import Feedback.RawPayoffs
import Feedback.RawAnchorCancel
import Feedback.RawMaxPaper

/-! Separation of the source maximum from the per-observation row and
column kernel terms. All projections use the same future test column. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.MatrixRun
variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem shift_measurable (f a : ℝ → ℝ) (b : ℝ) (hf : Measurable f) (ha : Measurable a) :
    Measurable (fun t => f t-1/5*(1+a t)+b) :=
  (hf.sub (measurable_const.mul (measurable_const.add ha))).add measurable_const

theorem raw_score_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (j : Fin n) :
    WindowBound c.S (fun u => rawColumnScore c z u j) := by
  refine ⟨?_,⟨25,by norm_num,fun u hu => rawColumnScore_bound c z hs hs' u hu j⟩⟩
  exact shift_measurable (fun t => physicalScore c z t j) (heldSlope c z)
    ((max (1/5) (payoffScale s*rowPay z.anchor (fun i => z.R i j))-1/5)/4)
    (physicalScore_measurable c z j) (heldSlope_measurable c z)

/-- The first term in the raw row kernel, less the nested row-history term. -/
def rawRowBeforeSwap (t : ℝ) (j : Fin n) : ℝ :=
  let Rj := fun i => z.R i j
  payoffScale s * (sourceProjection c z (momentGate c z) (heldRowSignal c z Rj) t -
    sourceProjection c z (momentGate c z) (causalPayoff c z Rj) t)

/-- The positive causal column payoff times the forward moment, less the
nested column-history term with the actual source slope. -/
def rawColBeforeSwap (t : ℝ) (j : Fin n) : ℝ :=
  let Cj := fun i => z.C i j
  payoffScale s * (rawAnchorCoefficient c z t * causalPayoff c z Cj t -
    sourceProjection c z (momentGate c z) (fun u => heldSlope c z u * causalPayoff c z Cj u) t)

private theorem project_parts {t : ℝ} {W X Y Z M a : ℝ → ℝ}
    (hX : IntegrableOn (fun u => W u*X u) (Ioc 0 t))
    (hY : IntegrableOn (fun u => W u*Y u) (Ioc 0 t))
    (hZ : IntegrableOn (fun u => W u*(a u*Z u)) (Ioc 0 t))
    (hM : IntegrableOn (fun u => W u*M u) (Ioc 0 t))
    (ha : IntegrableOn (fun u => W u*a u) (Ioc 0 t))
    (hW : IntegrableOn W (Ioc 0 t)) (κ d : ℝ) :
    (∫ u in Ioc 0 t, W u*(κ*(X u-Y u)+M u - d*a u - κ*(a u*Z u) - 1/4 - (1/5)*a u)) =
      κ*((∫ u in Ioc 0 t, W u*X u)-(∫ u in Ioc 0 t, W u*Y u)) +
      (∫ u in Ioc 0 t, W u*M u) - d*(∫ u in Ioc 0 t, W u*a u) -
      κ*(∫ u in Ioc 0 t, W u*(a u*Z u)) - (1/4)*(∫ u in Ioc 0 t, W u) -
      (1/5)*(∫ u in Ioc 0 t, W u*a u) := by
  have eq (u : ℝ) : W u*(κ*(X u-Y u)+M u - d*a u - κ*(a u*Z u) - 1/4 - (1/5)*a u) =
      κ*(W u*X u-W u*Y u) + W u*M u - d*(W u*a u) -
      κ*(W u*(a u*Z u)) - (1/4)*W u - (1/5)*(W u*a u) := by ring
  simp_rw [eq]
  have e₁ := ((hX.sub hY).const_mul κ).add hM
  have e₂ := e₁.sub (ha.const_mul d)
  have e₃ := e₂.sub (hZ.const_mul κ)
  have s₁ := integral_add ((hX.sub hY).const_mul κ) hM
  have s₂ := integral_sub e₁ (ha.const_mul d)
  have s₃ := integral_sub e₂ (hZ.const_mul κ)
  have s₄ := integral_sub e₃ (hW.const_mul (1/4))
  have s₅ := integral_sub (e₃.sub (hW.const_mul (1/4))) (ha.const_mul (1/5))
  simp only [Pi.add_apply, Pi.sub_apply] at s₁ s₂ s₃ s₄ s₅
  rw [s₅,s₄,s₃,s₂,s₁]
  simp only [integral_const_mul,integral_sub hX hY]

theorem raw_parts_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (t : ℝ) (ht : t ∈ Icc 0 c.S) (j : Fin n) :
    let π := sourceProjection c z (momentGate c z)
    let a := heldSlope c z
    let Cj := fun i => z.C i j
    π (fun u => rawColumnScore c z u j) t ≤
      rawRowBeforeSwap c z t j + π (maxSourceWeight c z) t -
      (payoffScale s * rowPay z.anchor Cj / 4) * paperSourceSlopeMass c z t -
      payoffScale s * π (fun u => a u*causalPayoff c z Cj u) t -
      (1/4)*paperSourceMass c z t - (1/5)*paperSourceSlopeMass c z t := by
  let a := heldSlope c z
  let X := heldRowSignal c z (fun i => z.R i j)
  let Y := causalPayoff c z (fun i => z.R i j)
  let Z := causalPayoff c z (fun i => z.C i j)
  let M := maxSourceWeight c z
  let κ := payoffScale s
  let d := κ*rowPay z.anchor (fun i => z.C i j)/4
  let W := runKernel c z (momentGate c z) t
  let f (u : ℝ) := κ*(X u-Y u) + M u - d*a u - κ*(a u*Z u) - 1/4 - (1/5)*a u
  have qa := heldSlope_range c z hs hs'
  have ha : WindowBound c.S a :=
    ⟨heldSlope_measurable c z,⟨4,by norm_num,fun u _ => (abs_of_nonneg (qa u).1).le.trans (qa u).2⟩⟩
  have hX := held_payoff_regular c z (by linarith) (by linarith) _ (fun i => z.Runit i j)
  have hY := causal_payoff_regular c z (by linarith) (by linarith) _ (fun i => z.Runit i j)
  have hZ := causal_payoff_regular c z (by linarith) (by linarith) _ (fun i => z.Cunit i j)
  have hm := maxSourceWeight_regular c z hs hs'
  have hM : WindowBound c.S M := ⟨hm.1,⟨4,by norm_num,fun u hu =>
    (abs_of_nonneg (hm.2.1 u hu).1).le.trans (hm.2.1 u hu).2⟩⟩
  have hf : WindowBound c.S f :=
    ((((((WindowBound.const κ).mul (hX.sub hY)).add hM).sub ((WindowBound.const d).mul ha)).sub
      ((WindowBound.const κ).mul (ha.mul hZ))).sub (WindowBound.const (1/4))).sub
      ((WindowBound.const (1/5)).mul ha)
  have hi (p : ℝ → ℝ) (hp : WindowBound c.S p) :
      IntegrableOn (fun u => W u*p u) (Ioc 0 t) :=
    sourceWeighted_integrable c z hs hs' _ (momentGate_measurable c z hs hs') (momentGate_range c z)
      hp t ht
  have hsCmp : (∫ u in Ioc 0 t, W u * rawColumnScore c z u j) ≤
      ∫ u in Ioc 0 t, W u * f u := by
    apply integral_mono_ae (hi _ (raw_score_regular c z hs hs' j)) (hi f hf)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with u hu
    apply mul_le_mul_of_nonneg_left _ (runKernel_nonneg c z hs hs' _ (fun k v => (momentGate_range c z k v).1) t u)
    apply (rawColumnScore_le_expanded c z hs hs' u ⟨hu.1.le,hu.2.trans ht.2⟩ j).trans_eq
    unfold expandedRaw f X Y Z a M κ d
    dsimp only [maxSourceWeight,scaledMaximum]
    ring
  have hW : IntegrableOn W (Ioc 0 t) := by simpa using hi _ (WindowBound.const 1)
  have e := project_parts (hi X hX) (hi Y hY) (hi _ (ha.mul hZ)) (hi M hM) (hi a ha) hW κ d
  exact hsCmp.trans_eq e

def rawAnchorRemainder (t : ℝ) (j : Fin n) : ℝ :=
  (rawAnchorCoefficient c z t-paperSourceSlopeMass c z t) *
    (payoffScale s*rowPay z.anchor (fun i => z.C i j)/4)

def rawInitialRemainder (t : ℝ) (j : Fin n) : ℝ :=
  rawAnchorCoefficient c z t * payoffScale s *
    initialTransient c z (fun i => z.C i j) t

/-- At a genuine active column at observation t, the anchor cancels except
for the decaying initial slope. The other remaining initial contribution
comes from that same column's initial row-filter payoff. -/
theorem raw_observation_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (t : ℝ) (ht : t ∈ Icc 0 c.S)
    (hp : WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
      WeightedTest.base z.C (physicalCenter c z t) (pick t)) :
    rawVolterraIntegrand c z (momentGate c z) pick t +
      rawAnchorCoefficient c z t*scaledMaximum c z t -
      sourceProjection c z (momentGate c z) (maxSourceWeight c z) t ≤
      rawRowBeforeSwap c z t (pick t) + rawColBeforeSwap c z t (pick t) +
      rawAnchorRemainder c z t (pick t) + rawInitialRemainder c z t (pick t) -
      (1/4)*paperSourceMass c z t - (1/5)*paperSourceSlopeMass c z t := by
  let j := pick t
  let q := fun i => z.C i j
  have hbase : WeightedTest.base z.C (physicalCenter c z t) j =
      rowPay z.anchor q/4 + initialTransient c z q t + causalPayoff c z q t :=
    physicalCenter_expanded c z (by linarith) (by linarith) q (fun i => z.Cunit i j) t ht
  have h := raw_parts_bound c z hs hs' t ht j
  change rawVolterraIntegrand c z (momentGate c z) pick t ≤ _ at h
  unfold scaledMaximum rawColBeforeSwap rawAnchorRemainder rawInitialRemainder
  rw [hp]
  dsimp only at h ⊢
  change WeightedTest.base z.C (physicalCenter c z t) (pick t) = _ at hbase
  rw [hbase]
  dsimp only [q,j] at *
  linarith only [h]

end Feedback.MatrixRun
