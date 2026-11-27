import Feedback.PaperGate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The physical tail and the probability coordinate used in Appendix C.5.
The substitution theorem for monotone differentiable functions applies to
discontinuous scale profiles as well. -/
open MeasureTheory Set
open scoped Interval

namespace Feedback.TailChangeVar
noncomputable section

def toUnit (ξ : ℝ) := 2/(4-3*ξ)-1
def ofUnit (x : ℝ) := 4/3-(2/3)*(1+x)⁻¹
def jac (x : ℝ) := (2/3)*((1+x)⁻¹)^2

@[simp] theorem toUnit_start : toUnit (2/3) = 0 := by norm_num [toUnit]
@[simp] theorem toUnit_one : toUnit 1 = 1 := by norm_num [toUnit]
@[simp] theorem ofUnit_zero : ofUnit 0 = 2/3 := by norm_num [ofUnit]
@[simp] theorem ofUnit_one : ofUnit 1 = 1 := by norm_num [ofUnit]

theorem ofUnit_mem {x : ℝ} (hx : x ∈ Icc 0 1) : ofUnit x ∈ Icc (2/3) 1 := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hi : (1+x)⁻¹ ≤ 1 := (inv_le_one₀ hp).2 (by linarith [hx.1])
  have hl : (1/2:ℝ) ≤ (1+x)⁻¹ := by
    rw [← one_div, le_div_iff₀ hp]
    linarith [hx.2]
  constructor <;> dsimp [ofUnit] <;> linarith

theorem toUnit_mem {ξ : ℝ} (hξ : ξ ∈ Icc (2/3) 1) : toUnit ξ ∈ Icc 0 1 := by
  have hp : 0 < 4-3*ξ := by linarith [hξ.2]
  have h1 : 1 ≤ 2/(4-3*ξ) := (le_div_iff₀ hp).2 (by linarith [hξ.1])
  have h2 : 2/(4-3*ξ) ≤ 2 := (div_le_iff₀ hp).2 (by linarith [hξ.2])
  constructor <;> dsimp [toUnit] <;> linarith

@[simp] theorem ofUnit_toUnit {ξ : ℝ} (hξ : ξ ∈ Icc (2/3) 1) : ofUnit (toUnit ξ) = ξ := by
  have hn : 4-3*ξ ≠ 0 := by linarith [hξ.2]
  unfold ofUnit toUnit
  rw [show 1+(2/(4-3*ξ)-1) = 2/(4-3*ξ) by ring]
  field_simp
  ring

@[simp] theorem toUnit_ofUnit {x : ℝ} (hx : x ∈ Icc 0 1) : toUnit (ofUnit x) = x := by
  have hn : 1+x ≠ 0 := by linarith [hx.1]
  unfold ofUnit toUnit
  rw [show 4-3*(4/3-2/3*(1+x)⁻¹) = 2*(1+x)⁻¹ by ring]
  field_simp
  ring

theorem measurable_ofUnit : Measurable ofUnit := by unfold ofUnit; fun_prop

theorem ofUnit_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt ofUnit (jac x) x := by
  have hn : 1+x ≠ 0 := by linarith
  have hi := ((hasDerivAt_id x).const_add (1:ℝ)).inv hn
  convert ((hi.const_mul (2/3)).const_sub (4/3)) using 1
  all_goals first | rfl | (change (2/3)*((1+x)⁻¹)^2 = -(2/3*(-1/(1+x)^2)); field_simp)

theorem toUnit_deriv {ξ : ℝ} (hξ : ξ ≤ 1) :
    HasDerivAt toUnit (2*paperTailDensity ξ) ξ := by
  have hn : 4-3*ξ ≠ 0 := by linarith
  have hn' : 1-3*ξ/4 ≠ 0 := by linarith
  have hi := (((hasDerivAt_id ξ).const_mul (3:ℝ)).const_sub (4:ℝ)).inv hn
  have hfun : toUnit = (fun t : ℝ => 2*(4-3*t)⁻¹-1) := by
    funext t
    simp only [toUnit,div_eq_mul_inv]
  have hval : 2*paperTailDensity ξ = 2*(- -(3*1)/(4-3*ξ)^2) := by
    unfold paperTailDensity
    field_simp [hn, hn']
    ring
  rw [hfun,hval]
  exact (hi.const_mul 2).sub_const 1

private theorem ofUnit_data {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn ofUnit [[0,p]] ∧
    (∀ x ∈ Ioo (min 0 p) (max 0 p), HasDerivAt ofUnit (jac x) x) ∧
    (∀ x ∈ Ioo (min 0 p) (max 0 p), 0 ≤ jac x) := by
  rw [uIcc_of_le hp,min_eq_left hp,max_eq_right hp]
  exact ⟨fun _ hx => (ofUnit_deriv hx.1).continuousAt.continuousWithinAt,
    fun _ hx => ofUnit_deriv hx.1.le, fun x _ => by unfold jac; positivity⟩

theorem unweighted_prefix (q : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (2/3) 1) :
    (∫ t in (2/3:ℝ)..ξ, q t) =
      (2/3)*(∫ x in (0:ℝ)..toUnit ξ, ((1+x)⁻¹)^2*q (ofUnit x)) := by
  obtain ⟨hc, hd, hnn⟩ := ofUnit_data (toUnit_mem hξ).1
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := q) hc hd hnn
  rw [ofUnit_zero, ofUnit_toUnit hξ] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, jac]
  ring

theorem density_jac {x : ℝ} (hx : 0 ≤ x) :
    2 * paperTailDensity (ofUnit x) * jac x = 1 := by
  have hn : 1+x ≠ 0 := by linarith
  unfold paperTailDensity ofUnit jac
  rw [show 1-3*(4/3-2/3*(1+x)⁻¹)/4 = (1+x)⁻¹/2 by ring]
  field_simp
  norm_num

theorem weighted_prefix (q : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (2/3) 1) :
    (∫ t in (2/3:ℝ)..ξ, 2*paperTailDensity t*q t) =
      ∫ x in (0:ℝ)..toUnit ξ, q (ofUnit x) := by
  obtain ⟨hc, hd, hnn⟩ := ofUnit_data (toUnit_mem hξ).1
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun t => 2*paperTailDensity t*q t) hc hd hnn
  rw [ofUnit_zero, ofUnit_toUnit hξ] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (toUnit_mem hξ).1] at hx
  change 2*paperTailDensity (ofUnit x)*q (ofUnit x)*jac x = _
  rw [mul_right_comm, density_jac hx.1, one_mul]

theorem toUnit_eq_mass {ξ : ℝ} (hξ : ξ ∈ Icc (2/3) 1) :
    toUnit ξ = 2*(∫ t in (2/3:ℝ)..ξ, paperTailDensity t) := by
  have he := weighted_prefix (fun _ => 1) hξ
  simpa [intervalIntegral.integral_const_mul] using he.symm

/-- Interval integrability transfers to the probability coordinate for any
physical profile, including bounded step profiles and their centered squares. -/
theorem integrable_pullback {q : ℝ → ℝ} (hq : IntervalIntegrable q volume (2/3) 1) :
    IntervalIntegrable (fun x => q (ofUnit x)) volume 0 1 := by
  obtain ⟨hc, hd, hnn⟩ := ofUnit_data (show (0:ℝ) ≤ 1 by norm_num)
  have hw := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
    (g := q) hc hd hnn).mpr (by simpa using hq)
  have hrec : ContinuousOn (fun x : ℝ => (3/2)*(1+x)^2) [[(0:ℝ),1]] := by fun_prop
  apply (hw.continuousOn_mul hrec).congr
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  have hn : 1+x ≠ 0 := by linarith [hx.1]
  simp only [smul_eq_mul,Function.comp_apply,jac]
  field_simp

end
end Feedback.TailChangeVar
