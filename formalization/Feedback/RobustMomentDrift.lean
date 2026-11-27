import Feedback.SlackParameters
import Feedback.PaperMoments

/-! Coefficient perturbation in the failed-run separation inequality.
The first and second moments use the same gates and filtered slopes at
both parameter values. -/
noncomputable section
namespace Feedback.RobustMomentDrift
open MeasureTheory Set MatrixRun SlackParameters

private theorem bin_width {k : ℤ} {x y : ℝ} (hx : bin k x) (hy : bin k y) :
    |x-y| ≤ 1/2^40 := by
  rcases hx with ⟨hxl,hxu⟩
  rcases hy with ⟨hyl,hyu⟩
  exact abs_le.mpr ⟨by linarith only [hxl,hyu], by linarith only [hxu,hyl]⟩

theorem coefficient_drift :
    |clipA inner - clipA target| ≤ 1/2^40 ∧ |clipB inner - clipB target| ≤ 1/2^40 := by
  have hi := shared_fixed_point_cells inner (Or.inr rfl)
  have ht := shared_fixed_point_cells target (Or.inl rfl)
  exact ⟨bin_width hi.2.1 ht.2.1, bin_width hi.2.2.1 ht.2.2.1⟩

private theorem weighted {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |(clipA inner - clipA target)*x + (clipB inner - clipB target)*y| ≤ (X+Y)/2^40 := by
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  have ha := mul_le_mul coefficient_drift.1 hx (abs_nonneg _) (by norm_num)
  have hb := mul_le_mul coefficient_drift.2 hy (abs_nonneg _) (by norm_num)
  linarith only [ha,hb]

/-- Total effect of the two coefficient displacements for moments in their
actual range. The resulting dyadic bound is less than the reserve. -/
theorem weighted_difference {x y : ℝ} (hx : |x| ≤ 12) (hy : |y| ≤ 48) :
    |(clipA inner - clipA target)*x + (clipB inner - clipB target)*y| ≤ 1/10^10 :=
  (weighted hx hy).trans (by norm_num)

private theorem avg_range {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {B : ℝ}
    (hf : ∀ k, f k ∈ Icc 0 B) : |(∑ k, f k)/(K:ℝ)| ≤ B := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have h0 := Finset.sum_nonneg (s := Finset.univ) (fun k _ => (hf k).1)
  rw [abs_of_nonneg (div_nonneg h0 hK'.le)]
  apply (div_le_iff₀ hK').mpr
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hf k).2)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm B (K:ℝ)] using h

/-- The actual paper moments on every nonnegative time slice. -/
theorem moment_bounds {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    |paperFirstMoment c z t| ≤ 12 ∧ |paperSecondMoment c z t| ≤ 48 := by
  have hb := fun (k : Fin c.K) => paperBranch_range c z hs hs' k.val ht
  have hb₀ (k : Fin c.K) : 0 ≤ paperBranch c z k.val t :=
    (by norm_num : (0:ℝ) ≤ 1/4).trans (hb k).1
  have hg := fun (k : Fin c.K) => momentGate_range c z k t
  constructor
  · apply avg_range c.K_pos
    intro k
    exact ⟨mul_nonneg (hg k).1 (hb₀ k),
      (mul_le_mul (hg k).2 (hb k).2 (hb₀ k) (by norm_num)).trans_eq (by norm_num)⟩
  · apply avg_range c.K_pos
    intro k
    exact ⟨mul_nonneg (hg k).1 (sq_nonneg _),
      (mul_le_mul (hg k).2 (pow_le_pow_left₀ (hb₀ k) (hb k).2 2)
        (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)⟩

variable {m n : ℕ} {value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h inner value)

private theorem inner_le : SlackParameters.inner ≤ 1/5 := by
  norm_num [SlackParameters.inner,target]

theorem pointwise {t : ℝ} (ht : 0 ≤ t) :
    |(clipA inner - clipA target)*paperFirstMoment c z t +
      (clipB inner - clipB target)*paperSecondMoment c z t| ≤ 1/10^10 := by
  obtain ⟨h₁,h₂⟩ := moment_bounds c z thresholds.1 inner_le ht
  exact weighted_difference h₁ h₂

private theorem mean_abs {S B : ℝ} {f : ℝ → ℝ} (hS : 0 < S)
    (hf : ∀ t ∈ Icc 0 S, |f t| ≤ B) : |timeMean S f| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (0:ℝ)) (b := S) (f := f) (C := B) (Filter.Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hS.le] at ht
      simpa only [Real.norm_eq_abs] using hf t ⟨ht.1.le,ht.2⟩)
  rw [timeMean, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hS] using h

theorem time_mean :
    |(clipA inner - clipA target)*timeMean c.S (paperFirstMoment c z) +
      (clipB inner - clipB target)*timeMean c.S (paperSecondMoment c z)| ≤ 1/10^10 := by
  apply weighted_difference
  · exact mean_abs c.S_pos fun _ ht => (moment_bounds c z thresholds.1 inner_le ht.1).1
  · exact mean_abs c.S_pos fun _ ht => (moment_bounds c z thresholds.1 inner_le ht.1).2

/-- The full change in the mean separation, including its filter boundary
term, fits inside the reserve even after adding the oracle tolerance. -/
theorem time_mean_with_boundary :
    |(clipA inner - clipA target)*timeMean c.S (paperFirstMoment c z) +
      (clipB inner - clipB target)*timeMean c.S (paperSecondMoment c z) +
      ((12*clipA inner+24*clipB inner) - (12*clipA target+24*clipB target))*
        (ErrorLedger.h₀ c+ErrorLedger.h₁)| + tol ≤ 1/10^10 := by
  have hm := weighted
    (mean_abs c.S_pos fun _ ht => (moment_bounds c z thresholds.1 inner_le ht.1).1)
    (mean_abs c.S_pos fun _ ht => (moment_bounds c z thresholds.1 inner_le ht.1).2)
  have hb := weighted (x := 12) (y := 24) (X := 12) (Y := 24) (by norm_num) (by norm_num)
  have hH : |ErrorLedger.h₀ c + ErrorLedger.h₁| ≤ 1 := by
    cases c <;> norm_num [ErrorLedger.h₀,ErrorLedger.h₁,Clock.timeScale]
  have he := mul_le_mul hb hH (abs_nonneg _) (by norm_num)
  rw [show (12*clipA inner+24*clipB inner) - (12*clipA target+24*clipB target) =
    (clipA inner - clipA target)*12 + (clipB inner - clipB target)*24 by ring]
  have tri := abs_add_le
    ((clipA inner - clipA target)*timeMean c.S (paperFirstMoment c z) +
      (clipB inner - clipB target)*timeMean c.S (paperSecondMoment c z))
    (((clipA inner - clipA target)*12+(clipB inner - clipB target)*24)*
      (ErrorLedger.h₀ c+ErrorLedger.h₁))
  rw [abs_mul] at tri
  unfold tol
  linarith only [hm,he,tri]

end Feedback.RobustMomentDrift
