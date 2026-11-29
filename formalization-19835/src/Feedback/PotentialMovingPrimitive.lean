import Feedback.PotentialPrimitive

/-! The primitive for a general, jointly Lipschitz head potential. Freezing
the slow variable at each interior time bounds the derivative of its moving
contribution without requiring either partial derivative of the potential. -/
open MeasureTheory Set Filter
open scoped Interval Topology NNReal
noncomputable section
namespace Feedback

private abbrev stateInterval := Icc (1/4:ℝ) 4

private def clipState (x : ℝ) := max (1/4) (min 4 x)

private theorem clipState_mem (x : ℝ) : clipState x ∈ stateInterval :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clipState_fixed {x : ℝ} (hx : x ∈ stateInterval) : clipState x = x := by
  rw [clipState, min_eq_right hx.2, max_eq_right hx.1]

/-- The gate estimate before division by its rate and the horizon.
The first state may have any finite speed bound, which cancels from the
result. Only the speed of the slow parameter enters the error. -/
theorem moving_filter_primitive_bound {a Z V : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {α S M L : ℝ} {DZ DV : ℝ≥0} (hS : 0 < S) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hZ : LipschitzOnWith DZ Z (uIcc 0 S)) (hV : LipschitzOnWith DV V (uIcc 0 S))
    (hode : AEFollows a Z α 0 S)
    (rZ : ∀ t ∈ uIcc 0 S, Z t ∈ Icc (1/4) 4)
    (rV : ∀ t ∈ uIcc 0 S, V t ∈ Icc (1/4) 4)
    (hmax : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ v ∈ Icc (1/4:ℝ) 4, |H x v| ≤ M)
    (hlip : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ y ∈ Icc (1/4:ℝ) 4,
      ∀ v ∈ Icc (1/4:ℝ) 4, ∀ w ∈ Icc (1/4:ℝ) 4,
        |H x v - H y w| ≤ L * (|x-y| + |v-w|)) :
    |α * (∫ t in (0:ℝ)..S, H (Z t) (V t) * (a t-Z t))| ≤
      8*M + 4*L*DV*S := by
  let E (x v : ℝ) := H (clipState x) v
  have cont (v : ℝ) (hv : v ∈ stateInterval) : Continuous (fun x => E x v) := by
    let C : ℝ≥0 := ⟨L,hL⟩
    have hl : LipschitzOnWith C (fun x => H x v) stateInterval := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      change |H x v - H y v| ≤ L * |x-y|
      simpa only [sub_self, abs_zero, add_zero] using hlip x hx y hy v hv v hv
    exact hl.continuousOn.comp_continuous (by unfold clipState; fun_prop) clipState_mem
  let P (x v : ℝ) := ∫ u in (1/4:ℝ)..x, E u v
  have pleft {x y v : ℝ} (hv : v ∈ stateInterval) :
      |P x v - P y v| ≤ M * |x-y| := by
    dsimp only [P]
    rw [intervalIntegral.integral_interval_sub_left ((cont v hv).intervalIntegrable _ _)
      ((cont v hv).intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => E u v)
      (a := y) (b := x) (C := M) (fun u _ => (Real.norm_eq_abs _).symm ▸
        hmax _ (clipState_mem u) v hv)
    simpa only [Real.norm_eq_abs] using this
  have pright {x v w : ℝ} (hx : x ∈ stateInterval) (hv : v ∈ stateInterval)
      (hw : w ∈ stateInterval) : |P x v - P x w| ≤ 4*L*|v-w| := by
    dsimp only [P]
    rw [← intervalIntegral.integral_sub ((cont v hv).intervalIntegrable _ _)
      ((cont w hw).intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => E u v - E u w) (a := 1/4) (b := x) (C := L*|v-w|) (by
        intro u _
        simpa only [E,Real.norm_eq_abs,sub_self,abs_zero,zero_add] using
          hlip _ (clipState_mem u) _ (clipState_mem u) v hv w hw)
    have leng : |x-1/4| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left leng (mul_nonneg hL (abs_nonneg (v-w)))])
  let G (t : ℝ) := P (Z t) (V t)
  let W (t : ℝ) := H (Z t) (V t)
  have speedZ {x y : ℝ} (hx : x ∈ uIcc 0 S) (hy : y ∈ uIcc 0 S) :
      |Z x-Z y| ≤ DZ*|x-y| := by simpa only [Real.dist_eq] using hZ.dist_le_mul x hx y hy
  have speedV {x y : ℝ} (hx : x ∈ uIcc 0 S) (hy : y ∈ uIcc 0 S) :
      |V x-V y| ≤ DV*|x-y| := by simpa only [Real.dist_eq] using hV.dist_le_mul x hx y hy
  let B : ℝ≥0 := ⟨M*DZ+4*L*DV,by positivity⟩
  have lipG : LipschitzOnWith B G (uIcc 0 S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |P (Z x) (V x) - P (Z y) (V y)| ≤ (M*DZ+4*L*DV)*|x-y|
    have a1 := (pleft (x := Z x) (y := Z y) (rV x hx)).trans
      (mul_le_mul_of_nonneg_left (speedZ hx hy) hM)
    have a2 := (pright (rZ y hy) (rV x hx) (rV y hy)).trans
      (mul_le_mul_of_nonneg_left (speedV hx hy) (by positivity))
    linarith only [a1,a2,abs_sub_le (P (Z x) (V x)) (P (Z y) (V x)) (P (Z y) (V y))]
  let B' : ℝ≥0 := ⟨L*(DZ+DV),by positivity⟩
  have lipW : LipschitzOnWith B' W (uIcc 0 S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |H (Z x) (V x) - H (Z y) (V y)| ≤ L*(DZ+DV)*|x-y|
    have h1 := hlip _ (rZ x hx) _ (rZ y hy) _ (rV x hx) _ (rV y hy)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (speedZ hx hy) (speedV hx hy)) hL
    linarith only [h1,h2]
  have acG := lipG.absolutelyContinuousOnInterval
  have acZ := hZ.absolutelyContinuousOnInterval
  have boundDer : ∀ᵐ t : ℝ, t ∈ uIcc 0 S →
      |deriv G t - W t * deriv Z t| ≤ 4*L*DV := by
    filter_upwards [acG.ae_differentiableAt,acZ.ae_differentiableAt,volume.ae_ne (0:ℝ),
      volume.ae_ne S] with t dg dz ht0 htS ht
    have hmem := uIcc_of_le hS.le ▸ ht
    have hn : uIcc 0 S ∈ 𝓝 t := by
      rw [uIcc_of_le hS.le]
      exact Icc_mem_nhds (lt_of_le_of_ne hmem.1 ht0.symm) (lt_of_le_of_ne hmem.2 htS)
    have dP : HasDerivAt (fun u => P u (V t)) (W t) (Z t) := by
      have hf := cont (V t) (rV t ht)
      have d := intervalIntegral.integral_hasDerivAt_right
        (a := (1/4:ℝ)) (b := Z t) (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
      simpa only [W,E,clipState_fixed (rZ t ht)] using d
    have dd := (dg ht).hasDerivAt.sub (dP.comp t (dz ht).hasDerivAt)
    have loc : ∀ᶠ y in 𝓝 t, ‖(G - (fun u => P u (V t)) ∘ Z) y -
        (G - (fun u => P u (V t)) ∘ Z) t‖ ≤ (4*L*DV) * ‖y-t‖ := by
      filter_upwards [hn] with y hy
      simp only [Pi.sub_apply,Function.comp_apply,G,sub_self,sub_zero,Real.norm_eq_abs]
      have h := (pright (rZ y hy) (rV y hy) (rV t ht)).trans
        (mul_le_mul_of_nonneg_left (speedV hy ht) (by positivity))
      linarith only [h]
    simpa only [Real.norm_eq_abs] using dd.le_of_lip' (by positivity) loc
  have err := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := (0:ℝ)) (b := S)
    (f := fun t => deriv G t - W t*deriv Z t) (C := 4*L*DV) (by
      filter_upwards [boundDer] with t h ht
      simpa only [Real.norm_eq_abs] using h (uIoc_subset_uIcc ht))
  have integ := acZ.intervalIntegrable_deriv.continuousOn_mul lipW.continuousOn
  rw [intervalIntegral.integral_sub acG.intervalIntegrable_deriv integ, acG.integral_deriv_eq_sub,
    Real.norm_eq_abs, sub_zero, abs_of_nonneg hS.le] at err
  have ept (t : ℝ) (ht : t ∈ uIcc 0 S) : |G t| ≤ 4*M := by
    have h := pleft (x := Z t) (y := (1/4:ℝ)) (rV t ht)
    have h' : P (1/4) (V t) = 0 := intervalIntegral.integral_same
    rw [h',sub_zero] at h
    have hl : |Z t-1/4| ≤ 4 := abs_le.mpr ⟨by linarith [(rZ t ht).1],by linarith [(rZ t ht).2]⟩
    exact h.trans (by simpa only [mul_comm 4 M] using mul_le_mul_of_nonneg_left hl hM)
  have near : |G S-G 0| ≤ 8*M := by
    linarith only [abs_sub (G S) (G 0),ept S right_mem_uIcc,ept 0 left_mem_uIcc]
  have eq : α * (∫ t in (0:ℝ)..S, H (Z t) (V t)*(a t-Z t)) =
      ∫ t in (0:ℝ)..S, W t * deriv Z t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hode] with t h ht
    rw [h (uIoc_subset_uIcc ht)]
    dsimp [W]; ring
  rw [eq]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp err).2,(abs_le.mp near).1],
    by linarith only [(abs_le.mp err).1,(abs_le.mp near).2]⟩

end Feedback
