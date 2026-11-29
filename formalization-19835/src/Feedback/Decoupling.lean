import Feedback.PaperMomentFilter
import Feedback.PaperGate
import Feedback.ScaleCoefficients
import Feedback.DecouplingPair

/-! Bounds for moving Step 3's observation-time row coefficient to source
time. Errors are integrated against the actual exponential density at each
scale on the finite causal interval. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.Decoupling

/-- The finite interval first lag moment is bounded by the full decay time. -/
theorem lag_first_moment {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    (∫ u in (0:ℝ)..T, u * impulse α 0 u) ≤ 1 / α := by
  simpa only [impulse,density,sub_zero,mul_comm] using density_first_moment hα hT

/-- Actual source-time oscillation of the slope filter initialized with the
run's global mean. -/
theorem branch_oscillation {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ) {t v : ℝ}
    (ht : t ∈ Icc 0 c.S) (hv : v ∈ Icc 0 c.S) :
    |z.paperBranch c k t - z.paperBranch c k v| ≤ 4*paperRate k*|t-v| := by
  have hsub : uIcc v t ⊆ uIcc 0 c.S :=
    uIcc_subset_uIcc (uIcc_of_le c.S_pos.le ▸ hv) (uIcc_of_le c.S_pos.le ▸ ht)
  have hI := ((z.paperBranch_regular c hs hs' k).1.mono hsub).integral_deriv_eq_sub
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := v) (b := t) (f := deriv (z.paperBranch c k)) (C := 4*paperRate k) (by
      filter_upwards [z.paperBranch_deriv_bound c hs hs' k] with u hu hm
      exact (Real.norm_eq_abs _).symm ▸ hu (hsub (uIoc_subset_uIcc hm)))
  simpa only [hI,Real.norm_eq_abs] using hh

def runRow {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value) (i : Fin c.K) (t : ℝ) : ℝ :=
  ScaleCoefficients.row c.K (2*c.K/3) i.val (paperGateFactor (z.paperBranch c (paperBuffer c) t))

/-- The clipped row coefficient vanishes on the tail; in the head, its
oscillation is controlled by the buffered filter, irrespective of scale i. -/
theorem runRow_change {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (i : Fin c.K) {v t : ℝ}
    (ht : t ∈ Icc 0 c.S) (hv : v ∈ Icc 0 c.S) :
    |runRow c z i t - runRow c z i v| ≤
      gateDerivativeBound c i (paperRate (paperBuffer c))*|t-v| := by
  by_cases hi : i.val < 2*c.K/3
  · have h := branch_oscillation c z hs hs' (paperBuffer c) ht hv
    have h1 := paperGateFactor_lipschitz.dist_le_mul
      (z.paperBranch c (paperBuffer c) t) (z.paperBranch c (paperBuffer c) v)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    let w : ℝ := 1 - 3*(i.val:ℝ)/(2*c.K)
    have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
    have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by
      exact_mod_cast (show 3*i.val ≤ 2*c.K by omega)))
    have hw1 : w ≤ 1 := sub_le_self _ (by positivity)
    simp only [runRow, ScaleCoefficients.row, if_pos hi, gateDerivativeBound]
    change |3/4 * _ * w - 3/4 * _ * w| ≤ _
    rw [← sub_mul, ← mul_sub, abs_mul, abs_of_nonneg hw, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
    calc
      _ ≤ (3/4)*(4*paperRate (paperBuffer c)*|t-v|)*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h) (by norm_num)) hw1 hw
            (by have := paperRate_pos (paperBuffer c); positivity)
      _ = _ := by ring
  · simp [runRow,ScaleCoefficients.row,gateDerivativeBound,hi]

theorem runRow_shift_per_scale {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (i : Fin c.K) {t : ℝ} (ht : t ∈ Icc 0 c.S) :
    (∫ u in (0:ℝ)..t, |runRow c z i t - runRow c z i (t-u)| *
      impulse (paperRate i.val) 0 u) ≤ 3*ErrorLedger.h₁ := by
  let α := paperRate i.val
  let D := gateDerivativeBound c i (paperRate (paperBuffer c))
  have hD : 0 ≤ D := by
    dsimp only [D,gateDerivativeBound]
    split
    · exact mul_nonneg (by norm_num) (paperRate_pos _).le
    · exact le_rfl
  have hα : 0 < α := paperRate_pos _
  have hd : D/α ≤ 3*ErrorLedger.h₁ := by
    by_cases hi : i.val < 2*c.K/3
    · simp only [D,gateDerivativeBound,α,if_pos hi]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c i hi) (by norm_num)
    · simp [D,gateDerivativeBound,hi, ErrorLedger.h₁]
  have hcont : Continuous (runRow c z i) := by
    unfold runRow ScaleCoefficients.row
    split
    · exact ((continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
        (z.paperBranch_continuous c hs hs' _))).mul continuous_const)
    · exact continuous_const
  have hc : Continuous (fun u : ℝ => impulse α 0 u) := by unfold impulse; fun_prop
  have hmaj := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (f := fun u => |runRow c z i t-runRow c z i (t-u)| * impulse α 0 u)
    (g := fun u => D*(u*impulse α 0 u))
    (((continuous_const.sub (hcont.comp (continuous_const.sub continuous_id))).abs.mul hc).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.mul hc)).intervalIntegrable _ _) (fun u hu => by
      have hpos : 0 ≤ impulse α 0 u := mul_nonneg hα.le (Real.exp_pos _).le
      have hs' := runRow_change c z hs hs' i ht
        (show t-u ∈ Icc 0 c.S from ⟨sub_nonneg.mpr hu.2, by linarith [hu.1,ht.2]⟩)
      rw [show t-(t-u) = u by ring, abs_of_nonneg hu.1] at hs'
      exact (mul_le_mul_of_nonneg_right hs' hpos).trans_eq (mul_assoc ..))
  rw [intervalIntegral.integral_const_mul] at hmaj
  calc
    _ ≤ D*(∫ u in (0:ℝ)..t, u*impulse α 0 u) := hmaj
    _ ≤ D*(1/α) := mul_le_mul_of_nonneg_left (lag_first_moment hα ht.1) hD
    _ ≤ _ := by simpa [div_eq_mul_inv] using hd

end Feedback.Decoupling
