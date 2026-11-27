import Feedback.PotentialLipschitzTracking
import Feedback.BaselineLambda
import Feedback.BaselineHeadIntegral

/-! The two signed, time-averaged head corrections of Proposition 4.1,
Step 4. Each linear scale weight is evaluated at the midpoint of its cell. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback.MatrixRun

private abbrev headCount (c : Clock) := 2*c.K/3

def headMidpoint (c : Clock) (i : Fin (2*c.K/3)) : ℝ :=
  (2*(i.val:ℝ)+1)/(2*(c.K:ℝ))

private theorem headMidpoint_mem (c : Clock) (i : Fin (2*c.K/3)) :
    headMidpoint c i ∈ Icc 0 (2/3) := by
  have hK : 0 < (c.K:ℝ) := Nat.cast_pos.mpr c.K_pos
  have h3 : 3*(i.val+1) ≤ 2*c.K := by have := i.isLt; omega
  have h3' : (3:ℝ)*((i.val:ℝ)+1) ≤ 2*(c.K:ℝ) := by exact_mod_cast h3
  unfold headMidpoint
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).2 (by linarith)⟩

private def cellOne (c : Clock) (i : Fin (2*c.K/3)) : ℝ :=
  (3/4)*(1/2-3*headMidpoint c i/2)

private def cellTwo (c : Clock) (i : Fin (2*c.K/3)) : ℝ :=
  (9/32)*(1/3-headMidpoint c i)

private theorem cellOne_abs (c : Clock) (i : Fin (2*c.K/3)) : |cellOne c i| ≤ 3/8 := by
  obtain ⟨hl,hr⟩ := headMidpoint_mem c i
  unfold cellOne
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem cellTwo_abs (c : Clock) (i : Fin (2*c.K/3)) : |cellTwo c i| ≤ 3/32 := by
  obtain ⟨hl,hr⟩ := headMidpoint_mem c i
  unfold cellTwo
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem scaled_bounds {F : ℝ → ℝ} {M L d w : ℝ}
    (hF : ∀ x, |F x| ≤ M) (hL : ∀ x y, |F x-F y| ≤ L*|x-y|)
    (hM : 0 ≤ M) (hl : 0 ≤ L) (hw : |w| ≤ d) (hMd : M*d ≤ 1) (hLd : L*d ≤ 1) :
    (∀ x, |F x*w| ≤ 1) ∧ (∀ x y, |F x*w-F y*w| ≤ |x-y|) := by
  constructor
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hF x) hw (abs_nonneg _) hM).trans hMd
  · intro x y
    rw [← sub_mul,abs_mul]
    calc
      _ ≤ (L*|x-y|)*d := mul_le_mul (hL x y) hw (abs_nonneg _) (mul_nonneg hl (abs_nonneg _))
      _ = (L*d)*|x-y| := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hLd (abs_nonneg _)).trans_eq (one_mul _)

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private def headSum (F : ℝ → ℝ) (w : Fin (headCount c) → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin (headCount c), F (paperBranch c z (paperBuffer c) t)*w i*
    (paperBranch c z i.val t-paperBranch c z (paperBuffer c) t))/(c.K:ℝ)

def paperBaselineHeadOne := headSum c z paperGateFactor (cellOne c)

def paperBaselineHeadTwo := headSum c z BaselineLambda.θf (cellTwo c)

private theorem headSum_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {F : ℝ → ℝ} (hF : Continuous F) (w : Fin (headCount c) → ℝ) :
    Continuous (headSum c z F w) := by
  have hZ := paperBranch_continuous c z hs hs' (paperBuffer c)
  unfold headSum
  exact (continuous_finsetSum Finset.univ fun (i : Fin (headCount c)) _ => ((hF.comp hZ).mul (continuous_const (y := w i))).mul
    ((paperBranch_continuous c z hs hs' i.val).sub hZ)).div_const _

theorem paperBaselineHeadOne_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperBaselineHeadOne c z) :=
  headSum_continuous c z hs hs' paperGateFactor_lipschitz.continuous _

theorem paperBaselineHeadTwo_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperBaselineHeadTwo c z) :=
  headSum_continuous c z hs hs' BaselineLambda.thetaFactor_continuous _

private theorem head_sum_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (F : ℝ → ℝ) (w : Fin (headCount c) → ℝ) (hF : Continuous F)
    (hb : ∀ i, (∀ x, |F x*w i| ≤ 1) ∧ (∀ x y, |F x*w i-F y*w i| ≤ |x-y|)) :
    |timeMean c.S (headSum c z F w)| ≤ 11*ErrorLedger.h₀ c+32*ErrorLedger.h₁ := by
  let Z := paperBranch c z (paperBuffer c)
  let f (i : Fin (headCount c)) (t : ℝ) := F (Z t)*w i*(paperBranch c z i.val t-Z t)
  have hZ := paperBranch_continuous c z hs hs' (paperBuffer c)
  have hi (i : Fin (headCount c)) : IntervalIntegrable (f i) volume 0 c.S :=
    (((hF.comp hZ).mul (continuous_const (y := w i))).mul
      ((paperBranch_continuous c z hs hs' i.val).sub hZ)).intervalIntegrable ..
  have ha (i : Fin (headCount c)) :
      |timeMean c.S (f i)| ≤ 16*ErrorLedger.h₀ c+48*ErrorLedger.h₁ := by
    have hik : i.val < c.K := by have := i.isLt; dsimp [headCount] at this; omega
    have h := paper_head_lipschitz_scale c z hs hs' ⟨i.val,hik⟩ i.isLt
      (H := fun x _ => F x*w i) (M := 1) (L := 1) (by norm_num) (by norm_num)
      (fun x _ _ _ => (hb i).1 x) (fun x _ y _ v _ v' _ => by
        rw [one_mul]; exact ((hb i).2 x y).trans (le_add_of_nonneg_right (abs_nonneg (v-v'))))
    simpa only [mul_one] using h
  have hK := Nat.cast_pos (α := ℝ).mpr c.K_pos
  have hN : (3:ℝ)*(headCount c:ℝ) = 2*(c.K:ℝ) := by
    exact_mod_cast (show 3*headCount c=2*c.K by cases c <;> decide)
  have he : timeMean c.S (headSum c z F w) =
      (∑ i : Fin (headCount c), timeMean c.S (f i))/(c.K:ℝ) := by
    change (∫ t in (0:ℝ)..c.S, (∑ i, f i t)/(c.K:ℝ))/c.S = _
    simp only [timeMean,intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun i _ => hi i),
      ← Finset.sum_div]
    ring
  have tri : |∑ i, timeMean c.S (f i)| ≤ ∑ i, |timeMean c.S (f i)| :=
    Finset.abs_sum_le_sum_abs .. 
  have hn := tri.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  rw [he,abs_div,abs_of_pos hK]
  apply (div_le_div_of_nonneg_right hn hK.le).trans
  have hN' : (headCount c:ℝ) = (2/3)*(c.K:ℝ) := by linarith
  rw [hN']
  have h0 : 0 ≤ ErrorLedger.h₀ c := by
    unfold ErrorLedger.h₀
    exact div_nonneg zero_le_one ((by norm_num : (0:ℝ) ≤ 2^30).trans c.scale_lower)
  calc
    _ = (2/3)*(16*ErrorLedger.h₀ c+48*ErrorLedger.h₁) := by field_simp
    _ ≤ _ := by linarith

/-- Both midpoint sums use all the head cells of the same physical bank. -/
theorem paper_baseline_head_means (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    |timeMean c.S (paperBaselineHeadOne c z)| ≤ 11*ErrorLedger.h₀ c+32*ErrorLedger.h₁ ∧
    |timeMean c.S (paperBaselineHeadTwo c z)| ≤ 11*ErrorLedger.h₀ c+32*ErrorLedger.h₁ := by
  constructor
  · apply head_sum_bound c z hs hs' _ _ paperGateFactor_lipschitz.continuous
    intro i
    apply scaled_bounds (M := 43/25) (L := 1) (d := 3/8) _ _
      (by norm_num) (by norm_num) (cellOne_abs c i) (by norm_num) (by norm_num)
    · intro x
      have h := paperGateFactor_range x
      simpa only [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans h.1)] using h.2
    · intro x y
      simpa only [Real.dist_eq,NNReal.coe_one] using paperGateFactor_lipschitz.dist_le_mul x y
  · apply head_sum_bound c z hs hs' _ _ BaselineLambda.thetaFactor_continuous
    intro i
    apply scaled_bounds (M := 1) (L := 4) (d := 3/32) _ _
      (by norm_num) (by norm_num) (cellTwo_abs c i) (by norm_num) (by norm_num)
    · intro x
      have h := BaselineLambda.thetaFactor_range x
      rw [abs_of_nonneg h.1]; exact h.2
    · exact BaselineLambda.thetaFactor_lip

private theorem head_sum_integral (F : ℝ → ℝ) (w : Fin (headCount c) → ℝ)
    (b d t : ℝ) (hw : ∀ i, w i=b+d*headMidpoint c i) :
    headSum c z F w t =
      ∫ x in (0:ℝ)..(2/3), F (paperBranch c z (paperBuffer c) t)*(b+d*x) *
        (ScaleIntegrals.stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x -
          paperBranch c z (paperBuffer c) t) := by
  let Z := paperBranch c z (paperBuffer c) t
  let A (i : Fin c.K) := paperBranch c z i.val t
  change _ = ∫ x in (0:ℝ)..(2/3), F Z*(b+d*x)*(ScaleIntegrals.stepProfile A x-Z)
  have eq (x : ℝ) : F Z*(b+d*x) = F Z*b + (F Z*d)*x := by ring
  simp_rw [eq]
  rw [ScaleIntegrals.head_affine_midpoint c A Z]
  unfold headSum
  apply congrArg (fun v : ℝ => v/(c.K:ℝ))
  apply Finset.sum_congr rfl
  intro i _
  rw [hw i]
  change F Z*(b+d*headMidpoint c i)*_ = (F Z*b+(F Z*d)*headMidpoint c i)*_
  ring

theorem paperBaselineHeadOne_integral (t : ℝ) :
    let Z := paperBranch c z (paperBuffer c) t
    paperBaselineHeadOne c z t =
      ∫ x in (0:ℝ)..(2/3), (3/4)*paperGateFactor Z*(1/2-3*x/2) *
        (ScaleIntegrals.stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x-Z) := by
  dsimp only
  rw [paperBaselineHeadOne,head_sum_integral c z _ _ (3/8) (-(9/8)) t
    (fun i => by unfold cellOne; ring)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem paperBaselineHeadTwo_integral (t : ℝ) :
    let Z := paperBranch c z (paperBuffer c) t
    paperBaselineHeadTwo c z t =
      ∫ x in (0:ℝ)..(2/3), (9/32)*BaselineLambda.θf Z*(1/3-x) *
        (ScaleIntegrals.stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x-Z) := by
  dsimp only
  rw [paperBaselineHeadTwo,head_sum_integral c z _ _ (3/32) (-(9/32)) t
    (fun i => by unfold cellTwo; ring)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end Feedback.MatrixRun
