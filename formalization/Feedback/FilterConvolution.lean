import Feedback.Kernel
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set
open scoped Interval

namespace Feedback
noncomputable section

/-- The initial contribution and the entire causal exponential convolution
of a scalar feedback signal, in physical time. -/
def filterConvolution (α initial : ℝ) (input : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-α*t)*initial + ∫ τ in (0:ℝ)..t, impulse α τ t * input τ

private theorem source_impulse_mass (α a b : ℝ) :
    (∫ τ in a..b, impulse α τ b) = 1-Real.exp (-α*(b-a)) := by
  let F (τ : ℝ) := Real.exp (-α*(b-τ))
  have der (τ : ℝ) : HasDerivAt F (impulse α τ b) τ := by
    have h := (((hasDerivAt_id τ).const_sub b).const_mul (-α)).exp
    convert h using 1 <;> first | rfl | (simp only [impulse, id_eq]; ring)
  have hi : Continuous (fun τ => impulse α τ b) := by unfold impulse; fun_prop
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => der τ) (hi.intervalIntegrable a b)

private theorem convolution_cell (α initial u a b : ℝ) (input : ℝ → ℝ)
    (hint : ∀ x y, IntervalIntegrable input volume x y)
    (hab : a ≤ b) (hcell : ∀ τ ∈ Ioo a b, input τ = u) :
    filterConvolution α initial input b =
      Real.exp (-α*(b-a)) * filterConvolution α initial input a +
      (1-Real.exp (-α*(b-a)))*u := by
  have hcont : Continuous (fun τ => impulse α τ b) := by unfold impulse; fun_prop
  have hhead : (∫ τ in (0:ℝ)..a, impulse α τ b * input τ) =
      Real.exp (-α*(b-a)) * ∫ τ in (0:ℝ)..a, impulse α τ a * input τ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [impulse]
    rw [show -α*(b-τ) = (-α*(b-a)) + (-α*(a-τ)) by ring, Real.exp_add]
    ring
  have htail : (∫ τ in a..b, impulse α τ b * input τ) =
      (1-Real.exp (-α*(b-a)))*u := by
    rw [← source_impulse_mass, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr_Ioo_of_le hab (fun τ hτ => by rw [hcell τ hτ])
  unfold filterConvolution
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hint 0 a).continuousOn_mul hcont.continuousOn)
    ((hint a b).continuousOn_mul hcont.continuousOn), hhead, htail,
    show -α*b = (-α*(b-a))+(-α*a) by ring, Real.exp_add]
  ring

/-- Continuous-time extension of an indexed input, constant on every step. -/
def cellSignal (h : ℝ) (q : ℕ → ℝ) (τ : ℝ) : ℝ := q ⌊τ/h⌋₊

/-- The causal kernel evaluated anywhere in a cell is the exact exponential
update from the convolution at the left endpoint. Values of q at later
cells do not enter. -/
theorem filterConvolution_cellSignal (α initial : ℝ) {h : ℝ} (hh : 0 < h)
    (q : ℕ → ℝ) (hq : ∀ j, |q j| ≤ 1) (n : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    filterConvolution α initial (cellSignal h q) (((n:ℝ)+θ)*h) =
      Real.exp (-(θ*(h*α))) * filterConvolution α initial (cellSignal h q) (n*h) +
      (1-Real.exp (-(θ*(h*α))))*q n := by
  have hint (x y : ℝ) : IntervalIntegrable (cellSignal h q) volume x y := by
    have hm : Measurable (cellSignal h q) := (measurable_of_countable q).comp
      (measurable_id.div_const h).nat_floor
    apply intervalIntegrable_iff.mpr
    exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun τ => hq _))
  have half : (n:ℝ)*h ≤ ((n:ℝ)+θ)*h := by nlinarith
  have hc (τ : ℝ) (hτ : τ ∈ Ioo ((n:ℝ)*h) (((n:ℝ)+θ)*h)) : cellSignal h q τ = q n := by
    have hl : (n:ℝ) ≤ τ/h := (le_div_iff₀ hh).mpr hτ.1.le
    have hu : τ/h < (n:ℝ)+1 := (div_lt_iff₀ hh).mpr
      (hτ.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) hh.le))
    exact congrArg q ((Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hl)).mpr ⟨hl,hu⟩)
  simpa only [show -α*(((n:ℝ)+θ)*h - (n:ℝ)*h) = -(θ*(h*α)) by ring] using
    convolution_cell α initial (q n) ((n:ℝ)*h) (((n:ℝ)+θ)*h) (cellSignal h q) hint half hc

/-- The node recurrence with the same initial state is exactly the full
causal convolution, including at intermediate observation times. -/
theorem filterConvolution_nodes (α initial : ℝ) {h : ℝ} (hh : 0 < h)
    (q x : ℕ → ℝ) (hq : ∀ j, |q j| ≤ 1) (hx0 : x 0 = initial)
    (hx : ∀ j, x (j+1) = Real.exp (-(h*α))*x j + (1-Real.exp (-(h*α)))*q j)
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    filterConvolution α initial (cellSignal h q) (((n:ℝ)+θ)*h) =
      Real.exp (-(θ*(h*α))) * x n + (1-Real.exp (-(θ*(h*α))))*q n := by
  have hn (j : ℕ) : filterConvolution α initial (cellSignal h q) ((j:ℝ)*h) = x j := by
    induction j with
    | zero => simp [filterConvolution, hx0]
    | succ j ih =>
      rw [hx, ← ih, Nat.cast_succ]
      simpa only [one_mul] using
        filterConvolution_cellSignal α initial hh q hq j (θ := 1) zero_le_one le_rfl
  rw [filterConvolution_cellSignal α initial hh q hq n hθ hθ', hn]

end
end Feedback
