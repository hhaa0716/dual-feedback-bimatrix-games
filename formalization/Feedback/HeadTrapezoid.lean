import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Composite upper trapezoid for the positive affine part in the fast scales. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.HeadTrapezoid

def line (a b x : ℝ) : ℝ := a+(3/2)*x*(b-a)

def sample (a b x : ℝ) : ℝ := max 0 (line a b x)

private theorem sample_cont (a b : ℝ) : Continuous (sample a b) := by
  unfold sample line
  fun_prop

private theorem cell (a b l : ℝ) :
    (∫ x in l..(l+1/36), sample a b x) ≤
      (sample a b l+sample a b (l+1/36))/72 := by
  let A := sample a b l
  let B := sample a b (l+1/36)
  let G := fun x : ℝ => (B-A)*36*x+(A-(B-A)*36*l)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) (show l ≤ l+1/36 by linarith)
    ((sample_cont a b).intervalIntegrable ..) (hG.intervalIntegrable ..) (by
      intro x hx
      have h0 : 0 ≤ (1-36*(x-l)) := by linarith [hx.2]
      have h1 : 0 ≤ 36*(x-l) := by linarith [hx.1]
      have ge : G x = (1-36*(x-l))*A + (36*(x-l))*B := by dsimp [G]; ring
      rw [ge]
      apply max_le
      · exact add_nonneg (mul_nonneg h0 (le_max_left 0 _)) (mul_nonneg h1 (le_max_left 0 _))
      · change line a b x ≤ _
        calc
          _ = (1-36*(x-l))*(line a b l)+(36*(x-l))*(line a b (l+1/36)) := by
            unfold line
            ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) h0)
            (mul_le_mul_of_nonneg_left (le_max_right 0 _) h1))
  refine hm.trans_eq ?_
  change (∫ x in l..(l+1/36), (B-A)*36*x+(A-(B-A)*36*l)) = (A+B)/72
  have hlin : Continuous (fun x : ℝ => (B-A)*36*x) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_add (hlin.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- This finite sum is definitionally the calibrated 24-panel cube formula
after unfolding the positive part. -/
def rule (a b : ℝ) : ℝ :=
  (max 0 a+max 0 b)/384 + ∑ i : Fin 23,
    max 0 (((23-(i.val:ℝ))/24)*a+(((i.val:ℝ)+1)/24)*b)/192

theorem scaled_integral_le (a b : ℝ) :
    (3/16:ℝ)*(∫ x in (0:ℝ)..(2/3:ℝ), sample a b x) ≤ rule a b := by
  let g := fun i : ℕ => (i:ℝ)/36
  let p := fun i : ℕ => sample a b (g i)
  have add (i : ℕ) : g (i+1) = g i + 1/36 := by dsimp [g]; push_cast; ring
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := 24)
    (μ := volume) (fun k _ => (sample_cont a b).intervalIntegrable (g k) (g (k+1)))
  have hsum := Finset.sum_le_sum (s := Finset.range 24) (fun (i : ℕ) _ =>
    show (∫ x in g i..g (i+1), sample a b x) ≤ (p i+p (i+1))/72 by
      simpa only [p,add] using cell a b (g i))
  rw [h] at hsum
  have g0 : g 0 = 0 := by norm_num [g]
  have g24 : g 24 = 2/3 := by norm_num [g]
  rw [g0,g24] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 3/16)).trans_eq ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  have sum2 := Finset.sum_range_succ' p 23
  let mid := ∑ i ∈ Finset.range 23, p (i+1)
  have hfirst : ∑ i ∈ Finset.range 24, p i = mid + p 0 := sum2
  have hlast : ∑ i ∈ Finset.range 24, p (i+1) = mid + p 24 :=
    Finset.sum_range_succ (fun j => p (j+1)) 23
  rw [hfirst,hlast]
  have p0 : p 0 = max 0 a := by simp [p,g,sample,line]
  have p24 : p 24 = max 0 b := by
    unfold p sample
    rw [g24]
    congr 1
    unfold line
    ring
  have mid_eq : mid = ∑ i : Fin 23, max 0
      (((23-(i.val:ℝ))/24)*a+(((i.val:ℝ)+1)/24)*b) := by
    unfold mid
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    unfold p sample
    congr 1
    unfold line g
    push_cast
    ring
  rw [p0,p24,mid_eq,rule,← Finset.sum_div]
  ring

/-- Direct substitution of the two endpoints of the frozen switching
coefficient, with the coefficient 3/16 from Step 6. -/
theorem frozen_integral (f u v : ℝ) :
    (3/16:ℝ)*(∫ x in (0:ℝ)..(2/3:ℝ),
      max ((v+f*u-2*f)/2 + 3*f/2*((1-u)*x)) 0) ≤
        rule ((v+f*u-2*f)/2) ((v-f*u)/2) := by
  have he : (fun x : ℝ => max ((v+f*u-2*f)/2 + 3*f/2*((1-u)*x)) 0) =
      sample ((v+f*u-2*f)/2) ((v-f*u)/2) := by
    funext x
    unfold sample line
    rw [max_comm _ 0]
    apply congrArg (max 0)
    ring
  exact he ▸ scaled_integral_le ((v+f*u-2*f)/2) ((v-f*u)/2)

end Feedback.HeadTrapezoid
