import Feedback.SourceMass
import Feedback.Failure

/-! Time averaging of the actual two Volterra source integrals. -/
open MeasureTheory Set
open scoped Interval

namespace Feedback

private theorem bounded_int {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ t, f t ∈ Icc 0 C) (S : ℝ) : IntervalIntegrable f volume 0 S := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hC t).1] using (hC t).2

private theorem averaged_int {K : ℕ} {S : ℝ} {f : Fin K → ℝ → ℝ}
    (hf : ∀ k, IntervalIntegrable (f k) volume 0 S) :
    IntervalIntegrable (fun t => (∑ k, f k t) / K) volume 0 S := by
  have hs := (IntervalIntegrable.sum Finset.univ (fun k _ => hf k)).mul_const ((K : ℝ)⁻¹)
  simpa only [Finset.sum_apply, div_eq_mul_inv] using hs

/-- The two moment functions in the comparison are integrable for every
bounded measurable gate and interval-integrable held slope. -/
theorem filtered_moment_intervalIntegrable {K : ℕ} {S b : ℝ} {a : ℝ → ℝ}
    {g : Fin K → ℝ → ℝ} (α : Fin K → ℝ)
    (ha : IntervalIntegrable a volume 0 S)
    (hgM : ∀ k, Measurable (g k)) (hg : ∀ k t, g k t ∈ Icc 0 3) (i : ℕ) :
    IntervalIntegrable (fun t => (∑ k, g k t * expFilter (α k) b a t ^ i) / K)
      volume 0 S := by
  apply averaged_int
  intro k
  apply (bounded_int (hgM k) (hg k) S).mul_continuousOn
  exact (expFilter_regular (α := α k) (b := b) ha).1.continuousOn.pow i

/-- For a fixed forcing, the source integral itself is interval integrable.
After distributing the finite sum, each inner response is the continuous
exponential filter started from zero. -/
theorem source_projection_intervalIntegrable {K : ℕ} {S : ℝ} (hS : 0 < S)
    {a q : ℝ → ℝ} {g : Fin K → ℝ → ℝ} (α : Fin K → ℝ)
    (hga : ∀ k, IntervalIntegrable (fun t => g k t * a t) volume 0 S)
    (hq : ∀ t, IntervalIntegrable q volume 0 t) :
    IntervalIntegrable
      (fun t => ∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * q τ) volume 0 S := by
  let x (k : Fin K) := expFilter (α k) 0 q
  have hc (k : Fin K) : ContinuousOn (x k) (uIcc 0 S) :=
    (expFilter_regular (α := α k) (b := 0) (hq S)).1.continuousOn
  apply (averaged_int (fun k => (hga k).mul_continuousOn (hc k))).congr
  intro t ht
  rw [uIoc_of_le hS.le] at ht
  change (∑ k, g k t * a t * x k t) / K = ∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * q τ
  rw [kernel_integral_against a g α ht.1.le (hq t)]
  dsimp only [x]
  simp_rw [← filterConvolution_eq_expFilter, filterConvolution, mul_zero, zero_add]
  rw [show a t / K * (∑ k, g k t * ∫ τ in (0:ℝ)..t, impulse (α k) τ t * q τ) =
    (∑ k, a t * (g k t * ∫ τ in (0:ℝ)..t, impulse (α k) τ t * q τ)) / K by
      rw [← Finset.mul_sum]; ring]
  apply congrArg (fun y : ℝ => y / K)
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem timeMean_average {K : ℕ} {S : ℝ} {f : Fin K → ℝ → ℝ}
    (hf : ∀ k, IntervalIntegrable (f k) volume 0 S) :
    timeMean S (fun t => (∑ k, f k t) / K) = (∑ k, timeMean S (f k)) / K := by
  simp only [timeMean, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun k _ => hf k), ← Finset.sum_div]
  ring

private theorem timeMean_source_dominated {K : ℕ} {S C : ℝ}
    {v : ℝ → ℝ} {p r : Fin K → ℝ → ℝ}
    (hK : 0 < K) (hS : 0 < S) (hv : IntervalIntegrable v volume 0 S)
    (hp : ∀ k, IntervalIntegrable (p k) volume 0 S)
    (hr : ∀ k, IntervalIntegrable (r k) volume 0 S)
    (hvr : ∀ t ∈ Icc 0 S, v t ≤ (∑ k, p k t) / K)
    (hpr : ∀ k, timeMean S (fun t => p k t - r k t) ≤ C) :
    timeMean S v ≤ timeMean S (fun t => (∑ k, r k t) / K) + C := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun k => timeMean S (p k))
    (g := fun k => timeMean S (r k) + C) (fun k _ => by
      have h := hpr k
      simp only [timeMean, intervalIntegral.integral_sub (hp k) (hr k), sub_div] at h ⊢
      linarith)
  have hmean : timeMean S v ≤ timeMean S (fun t => (∑ k, p k t) / K) :=
    div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on hS.le hv (averaged_int hp) hvr) hS.le
  rw [timeMean_average hp] at hmean
  rw [timeMean_average hr]
  refine hmean.trans ?_
  rw [div_add' _ _ _ hK'.ne']
  apply div_le_div_of_nonneg_right _ hK'.le
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm C] using hsum

/-- The two scalar-filter defects imply the two bounds on actual source-time
integrals, with the same error after averaging over the branches. -/
theorem source_time_mean_moments {K : ℕ} {S b H : ℝ} {a : ℝ → ℝ}
    {g : Fin K → ℝ → ℝ} {α : Fin K → ℝ}
    (hK : 0 < K) (hS : 0 < S) (hb : 0 ≤ b)
    (haM : Measurable a) (hgM : ∀ k, Measurable (g k))
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3)
    (_hα : ∀ k, 0 ≤ α k)
    (h1 : ∀ k, timeMean S (fun t => g k t * (a t - expFilter (α k) b a t)) ≤ 12*H)
    (h2 : ∀ k, timeMean S (fun t => g k t *
      (a t * expFilter (α k) b a t - expFilter (α k) b a t ^ 2)) ≤ 24*H) :
    timeMean S (fun t => ∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ) ≤
      timeMean S (fun t => (∑ k, g k t * expFilter (α k) b a t) / K) + 12*H ∧
    timeMean S (fun t => ∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * a τ) ≤
      timeMean S (fun t => (∑ k, g k t * expFilter (α k) b a t ^ 2) / K) + 24*H := by
  let x (k : Fin K) := expFilter (α k) b a
  have hai (t : ℝ) := bounded_int haM ha t
  have hgi (k : Fin K) := bounded_int (hgM k) (hg k) S
  have hga (k : Fin K) : IntervalIntegrable (fun t => g k t * a t) volume 0 S :=
    bounded_int ((hgM k).mul haM) (C := 12) (fun t =>
      ⟨mul_nonneg (hg k t).1 (ha t).1,
       (mul_le_mul (hg k t).2 (ha t).2 (ha t).1 (by norm_num)).trans_eq (by norm_num)⟩) S
  have hc (k : Fin K) : ContinuousOn (x k) (uIcc 0 S) :=
    (expFilter_regular (α := α k) (b := b) (hai S)).1.continuousOn
  have hbnd (t : ℝ) (ht : 0 ≤ t) := kernel_source_time_bounds α (fun _ => b) (fun _ => hb)
    ht (ha t).1 (fun k => (hg k t).1) (hai t)
  constructor
  · have hv := source_projection_intervalIntegrable hS (q := fun _ => (1:ℝ))
      α hga (fun _ => intervalIntegrable_const)
    simp only [mul_one] at hv
    apply timeMean_source_dominated hK hS hv hga (fun k => (hgi k).mul_continuousOn (hc k))
    · intro t ht
      refine (hbnd t ht.1).1.trans_eq ?_
      rw [show (∑ k, g k t * a t) = (∑ k, g k t) * a t from (Finset.sum_mul ..).symm]
      ring
    · intro k
      simpa only [mul_sub] using h1 k
  · apply timeMean_source_dominated hK hS
      (source_projection_intervalIntegrable hS α hga hai)
      (fun k => (hga k).mul_continuousOn (hc k))
      (fun k => (hgi k).mul_continuousOn ((hc k).pow 2))
    · intro t ht
      refine (hbnd t ht.1).2.trans_eq ?_
      rw [show a t / K * (∑ k, g k t * expFilter (α k) b a t) =
        (∑ k, a t * (g k t * expFilter (α k) b a t)) / K by
          rw [← Finset.mul_sum]; ring]
      apply congrArg (fun y : ℝ => y / K)
      exact Finset.sum_congr rfl (fun _ _ => by dsimp only [x]; ring)
    · intro k
      simpa only [mul_sub, mul_assoc, x, Pi.pow_apply] using h2 k

end Feedback
