import Feedback.Kernel

/-! Fubini on the realized time triangle. The test column can be fixed at
an arbitrary later observation before this lemma is applied to the two inner
integration variables. The diagonal convention does not affect the result. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback

/-- Reorder integration on the causal triangle. Only the restriction of the
integrand to this triangle is required to be bounded. -/
theorem causal_triangle_swap {T C : ℝ} (hC : 0 ≤ C) (F : ℝ → ℝ → ℝ)
    (hF : Measurable (Function.uncurry F))
    (hbound : ∀ t ∈ Ioc 0 T, ∀ u ∈ Ioc 0 t, |F t u| ≤ C) :
    (∫ t in Ioc 0 T, ∫ u in Ioc 0 t, F t u) =
      ∫ u in Ioc 0 T, ∫ t in Ioc u T, F t u := by
  let W (t u : ℝ) := if u ≤ t then F t u else 0
  let D := Ioc (0:ℝ) T
  have hi : Integrable (Function.uncurry W) ((volume.restrict D).prod (volume.restrict D)) := by
    have hm : Measurable (Function.uncurry W) :=
      hF.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable C
    have hrect : ∀ᵐ p ∂((volume.restrict D).prod (volume.restrict D)), p ∈ D ×ˢ D := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hrect] with p hp
    dsimp only [Function.uncurry,W]
    split_ifs with h
    · exact hbound p.1 hp.1 p.2 ⟨hp.2.1,h⟩
    · simpa using hC
  have lhs (t : ℝ) (ht : t ∈ D) : (∫ u in D, W t u) = ∫ u in Ioc 0 t, F t u := by
    change (∫ u in Ioc 0 T, (Iic t).indicator (F t) u) = _
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr ht.2]
  have rhs (u : ℝ) (hu : u ∈ D) : (∫ t in D, W t u) = ∫ t in Ioc u T, F t u := by
    calc
      _ = ∫ t in D, (Ioi u).indicator (fun t => F t u) t := by
        apply integral_congr_ae
        have hn : ∀ᵐ t ∂volume.restrict D, t ≠ u := ae_restrict_of_ae (volume.ae_ne u)
        filter_upwards [hn] with t ht
        simp only [W, Set.indicator_apply, mem_Ioi, le_iff_lt_or_eq, Ne.symm ht, or_false]
      _ = _ := by rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hu.1.le]
  calc
    _ = ∫ t in D, ∫ u in D, W t u := setIntegral_congr_fun measurableSet_Ioc
      fun t ht => (lhs t ht).symm
    _ = ∫ u in D, ∫ t in D, W t u := integral_integral_swap hi
    _ = _ := setIntegral_congr_fun measurableSet_Ioc rhs

private theorem impulse_le_rate {α u t : ℝ} (hα : 0 ≤ α) (hut : u ≤ t) :
    |impulse α u t| ≤ α := by
  unfold impulse
  rw [abs_of_nonneg (mul_nonneg hα (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hα (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sub_nonneg.mpr hut)))

/-- Substitution of one actual filter into another. Source payoff q may be
the payoff of any column selected at observation t. -/
theorem nested_impulse_swap {α β t B Q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (b q : ℝ → ℝ) (hb : Measurable b) (hq : Measurable q)
    (hbnd : ∀ τ ∈ Ioc 0 t, |b τ| ≤ B) (hqnd : ∀ v ∈ Ioc 0 t, |q v| ≤ Q) :
    (∫ τ in Ioc 0 t, impulse α τ t * b τ *
      ∫ v in Ioc 0 τ, impulse β v τ * q v) =
    ∫ v in Ioc 0 t, q v * ∫ τ in Ioc v t, impulse α τ t * b τ * impulse β v τ := by
  let F (τ v : ℝ) := (impulse α τ t * b τ) * (impulse β v τ * q v)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F impulse
    exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => α * Real.exp (-α*(t-p.1)))).mul
      (hb.comp measurable_fst)).mul
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => β * Real.exp (-β*(p.1-p.2)))).mul
      (hq.comp measurable_snd))
  have hBnd (τ : ℝ) (hτ : τ ∈ Ioc 0 t) (v : ℝ) (hv : v ∈ Ioc 0 τ) :
      |F τ v| ≤ (α*B)*(β*Q) := by
    simp only [F,abs_mul]
    gcongr
    · exact impulse_le_rate hα hτ.2
    · exact hbnd τ hτ
    · exact impulse_le_rate hβ hv.2
    · exact hqnd v ⟨hv.1,hv.2.trans hτ.2⟩
  calc
    _ = ∫ τ in Ioc 0 t, ∫ v in Ioc 0 τ, F τ v := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro τ _
      dsimp only
      rw [← integral_const_mul]
    _ = ∫ v in Ioc 0 t, ∫ τ in Ioc v t, F τ v :=
      causal_triangle_swap (mul_nonneg (mul_nonneg hα hB) (mul_nonneg hβ hQ)) F hm hBnd
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v _
      dsimp only
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => by dsimp only [F]; ring

end Feedback
