import Feedback.PotentialIntegration
import Feedback.PotentialPrimitive
import Feedback.PotentialBuffer
import Feedback.PotentialFunctions

/-! Per-scale time averages for the two potentials in Appendix C.
For the head potential, separate the part depending on the buffer branch from
the part depending on the slower tail mean before applying the primitive identity. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun
open PotentialIntegration PotentialFunctions

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem physical_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    (t : ℝ) (ht : t ∈ uIcc 0 c.S) : |paperBranch c z k t| ≤ 4 := by
  have h := paperBranch_range c z hs hs' k ((uIcc_of_le c.S_pos.le ▸ ht).1)
  rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ paperBranch c z k t)]
  exact h.2

private theorem physical_primitive (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    {F : ℝ → ℝ} {M : ℝ} (hc : Continuous F) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc (1/4:ℝ) 4, |F x| ≤ M) :
    |timeMean c.S (fun t => F (paperBranch c z k.val t)*(heldSlope c z t-paperBranch c z k.val t))|
      ≤ 4*M*ErrorLedger.h₀ c := by
  let α := paperRate k.val
  have hr := paperBranch_regular c z hs hs' k.val
  have h := filter_primitive_bound hr.1 hr.2 hc hM
    (fun t ht => paperBranch_range c z hs hs' k.val ((uIcc_of_le c.S_pos.le ▸ ht).1)) hb
  rw [abs_mul,abs_of_pos (paperRate_pos _)] at h
  unfold timeMean
  rw [abs_div,abs_of_pos c.S_pos]
  calc
    _ ≤ (4*M/α)/c.S :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (paperRate_pos _)).2 (by linarith only [h])) c.S_pos.le
    _ = 4*M*(1/(c.S*α)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paperRate_boundary c k) (by positivity)

private theorem defect_int (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc 0 c.S)) :
    IntervalIntegrable (fun t => g t*(heldSlope c z t-paperBranch c z k t)) volume 0 c.S :=
  ((heldSlope_intervalIntegrable c z hs hs' 0 c.S).sub
    ((paperBranch_continuous c z hs hs' k).intervalIntegrable 0 c.S)).continuousOn_mul hg

theorem paper_head_potential_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : k.val < 2*c.K/3) :
    |timeMean c.S (fun t => P (paperBranch c z (paperBuffer c) t) (paperBufferedTail c z t) *
      (paperBranch c z k.val t - paperBranch c z (paperBuffer c) t))| ≤
        16*0.521585*ErrorLedger.h₀ c + 48*0.1073058*ErrorLedger.h₁ := by
  let q : Fin c.K := ⟨paperBuffer c,paperBuffer_lt c⟩
  let α := paperRate k.val
  let β := paperRate q.val
  let A := paperBranch c z k.val
  let Z := paperBranch c z q.val
  let V := paperBufferedTail c z
  let a := heldSlope c z
  let g := fun t => P (Z t) (V t)
  let g₂ := fun t => p₂ (V t)
  let d : ℝ := 4*β*ErrorLedger.h₁
  have hβ : 0 < β := paperRate_pos _
  have hα : 0 < α := paperRate_pos _
  have hsmall : ErrorLedger.h₁ ≤ 1 := by norm_num [ErrorLedger.h₁]
  have hn : 0 ≤ ErrorLedger.h₁ := by norm_num [ErrorLedger.h₁]
  have hd' : d ≤ 4*β := by dsimp [d]; nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hsmall)]
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) hβ.le) hn
  have vd (x : ℝ) (hx : x ∈ uIcc 0 c.S) (y : ℝ) (hy : y ∈ uIcc 0 c.S) :
      dist (V x) (V y) ≤ d*dist x y := paperBufferedTail_dist c z hs hs' hx hy
  have vi (x : ℝ) (hx : x ∈ uIcc 0 c.S) := paperBufferedTail_range c z hs hs'
    ((uIcc_of_le c.S_pos.le ▸ hx).1)
  have zi (x : ℝ) (hx : x ∈ uIcc 0 c.S) := paperBranch_range c z hs hs' q.val
    ((uIcc_of_le c.S_pos.le ▸ hx).1)
  have vc : ContinuousOn V (uIcc 0 c.S) := (paperBufferedTail_continuous c z hs hs').continuousOn
  have zc : Continuous Z := paperBranch_continuous c z hs hs' _
  have gc : ContinuousOn g (uIcc 0 c.S) :=
    (p₁_continuous.comp zc).continuousOn.add (p₂_continuous.comp_continuousOn vc)
  have hl₂ (x : ℝ) (hx : x ∈ uIcc 0 c.S) (y : ℝ) (hy : y ∈ uIcc 0 c.S) :
      dist (g₂ x) (g₂ y) ≤ (0.1040155*d)*dist x y := by
    have h := vd x hx y hy
    rw [Real.dist_eq (V x)] at h
    rw [Real.dist_eq (g₂ x),mul_assoc]
    exact (p₂_lip _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hl (x : ℝ) (hx : x ∈ uIcc 0 c.S) (y : ℝ) (hy : y ∈ uIcc 0 c.S) :
      dist (g x) (g y) ≤ (8*0.1073058*β)*dist x y := by
    have vz := paperBranch_dist c z hs hs' q.val hx hy
    have vv := (vd x hx y hy).trans (mul_le_mul_of_nonneg_right hd' dist_nonneg)
    change dist (Z x) (Z y) ≤ 4*β*dist x y at vz
    rw [Real.dist_eq (Z x)] at vz
    rw [Real.dist_eq (V x)] at vv
    rw [Real.dist_eq (g x)]
    exact (P_lip (Z x) (Z y) (V x) (V y)).trans (by linarith only [vz,vv])
  have rZ := paperBranch_regular c z hs hs' q.val
  have rA := paperBranch_regular c z hs hs' k.val
  have one := physical_primitive c z hs hs' q p₁_continuous (by norm_num : (0:ℝ) ≤ 0.5)
    (fun _ h => p₁_abs h)
  have two := weighted_defect c.S_pos hβ (by positivity : 0 ≤ 0.1040155*d) rZ.1 rZ.2
    (physical_bound c z hs hs' q.val) (g := g₂) (fun t ht => p₂_abs (vi t ht)) hl₂
  have head := weighted_defect c.S_pos hα (by positivity : 0 ≤ 8*0.1073058*β) rA.1 rA.2
    (physical_bound c z hs hs' k.val) (g := g) (fun t ht => P_abs (zi t ht) (vi t ht)) hl
  have hbq := paperRate_boundary c q
  have hbk := paperRate_boundary c k
  have hratio := paperRate_buffer_ratio c k hk
  change 1/(c.S*β) ≤ _ at hbq
  change 1/(c.S*α) ≤ _ at hbk
  change β/α ≤ _ at hratio
  have hpos : 0 ≤ ErrorLedger.h₀ c := (one_div_nonneg.mpr (mul_nonneg c.S_pos.le hβ.le)).trans hbq
  have split :
      timeMean c.S (fun t => g t*(a t-Z t)) =
      timeMean c.S (fun t => p₁ (Z t)*(a t-Z t)) +
      timeMean c.S (fun t => g₂ t*(a t-Z t)) := by
    unfold timeMean
    simp only [g,P,add_mul]
    have h₁ : IntervalIntegrable (fun t => p₁ (Z t)*(a t-Z t)) volume 0 c.S :=
      defect_int c z hs hs' q.val (p₁_continuous.comp zc).continuousOn
    have h₂ : IntervalIntegrable (fun t => p₂ (V t)*(a t-Z t)) volume 0 c.S :=
      defect_int c z hs hs' q.val (p₂_continuous.comp_continuousOn vc)
    rw [intervalIntegral.integral_add h₁ h₂, add_div]
  have Zbound : |timeMean c.S (fun t => g t*(a t-Z t))| ≤
      8*0.521585*ErrorLedger.h₀ c + 16*0.1073058*ErrorLedger.h₁ := by
    change |timeMean c.S (fun t => g₂ t*(a t-Z t))| ≤ 8*0.25*(1/(c.S*β)) + 4*(0.1040155*d/β) at two
    rw [show 0.1040155*d/β=0.1040155*4*ErrorLedger.h₁ by dsimp [d]; field_simp] at two
    rw [split]
    apply (abs_add_le ..).trans
    change |timeMean c.S (fun t => p₁ (Z t)*(a t-Z t))| ≤ _ at one
    linarith only [one,two,hbq,hn,hpos]
  have Abound : |timeMean c.S (fun t => g t*(a t-A t))| ≤
      8*0.521585*ErrorLedger.h₀ c + 32*0.1073058*ErrorLedger.h₁ := by
    change |timeMean c.S (fun t => g t*(a t-A t))| ≤ 8*0.521585*(1/(c.S*α)) + 4*((8*0.1073058*β)/α) at head
    rw [mul_div_assoc] at head
    linarith only [head,hbk,hratio]
  have h := defect_sub (defect_int c z hs hs' k.val gc) (defect_int c z hs hs' q.val gc)
  change |timeMean c.S (fun t => g t*(A t-Z t))| ≤ _
  exact h.trans (by linarith only [Zbound,Abound])

theorem paper_tail_potential_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : paperBuffer c + 20 ≤ k.val) :
    |timeMean c.S (fun t => Q c (paperBranch c z k.val t) *
      (paperBranch c z (paperBuffer c) t - paperBranch c z k.val t))| ≤
        12*ErrorLedger.MQ c*ErrorLedger.h₀ c + 16*0.0120799*ErrorLedger.h₁ := by
  let q : Fin c.K := ⟨paperBuffer c,paperBuffer_lt c⟩
  let α := paperRate k.val
  let β := paperRate q.val
  let A := paperBranch c z k.val
  let Z := paperBranch c z q.val
  let a := heldSlope c z
  let g := fun t => Q c (A t)
  have hα : 0 < α := paperRate_pos _
  have hβ : 0 < β := paperRate_pos _
  have hM : 0 ≤ ErrorLedger.MQ c := by cases c <;> norm_num [ErrorLedger.MQ]
  have one := physical_primitive c z hs hs' k (Q_continuous c) hM (fun _ h => Q_abs c h)
  have rZ := paperBranch_regular c z hs hs' q.val
  have hl (x : ℝ) (hx : x ∈ uIcc 0 c.S) (y : ℝ) (hy : y ∈ uIcc 0 c.S) :
      dist (g x) (g y) ≤ (0.0120799*4*α)*dist x y := by
    have h := paperBranch_dist c z hs hs' k.val hx hy
    rw [Real.dist_eq (paperBranch c z k.val x)] at h
    rw [Real.dist_eq (g x)]
    apply (Q_lip c (A x) (A y)).trans
    calc
      _ ≤ 0.0120799*(4*α*dist x y) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring
  have two := weighted_defect c.S_pos hβ (by positivity : 0 ≤ 0.0120799*4*α) rZ.1 rZ.2
    (physical_bound c z hs hs' q.val) (g := g)
    (fun t ht => Q_abs c (paperBranch_range c z hs hs' k.val ((uIcc_of_le c.S_pos.le ▸ ht).1))) hl
  have hb := mul_le_mul_of_nonneg_left (paperRate_boundary c q) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hM)
  have ratio : α/β ≤ ErrorLedger.h₁ := paperRate_far_ratio c k hk
  have gc : ContinuousOn g (uIcc 0 c.S) :=
    ((Q_continuous c).comp (paperBranch_continuous c z hs hs' k.val)).continuousOn
  change |timeMean c.S (fun t => g t*(a t-A t))| ≤ _ at one
  change |timeMean c.S (fun t => g t*(a t-Z t))| ≤ 8*ErrorLedger.MQ c*(1/(c.S*β)) + 4*(0.0120799*4*α/β) at two
  rw [mul_div_assoc] at two
  change 8*ErrorLedger.MQ c*(1/(c.S*β)) ≤ _ at hb
  have h := defect_sub (defect_int c z hs hs' q.val gc) (defect_int c z hs hs' k.val gc)
  change |timeMean c.S (fun t => g t*(Z t-A t))| ≤ _
  exact h.trans (by linarith only [one,two,hb,ratio])

end Feedback.MatrixRun
