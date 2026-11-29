import Feedback.PotentialMovingPrimitive
import Feedback.PotentialIntegration
import Feedback.PotentialBuffer

/-! The two scale-separation estimates for general Lipschitz weights on the
paper's state interval. The time-dependent inputs and both scale ratios
come from the physical filter bank of the given run. -/
noncomputable section
open Set MeasureTheory
open scoped Interval NNReal
namespace Feedback.MatrixRun
open PotentialIntegration

private abbrev I := Icc (1/4:ℝ) 4

private theorem mean_from_integral {S α E D : ℝ} {f : ℝ → ℝ}
    (hS : 0 < S) (hα : 0 < α) (hb : |α*(∫ t in (0:ℝ)..S, f t)| ≤ E + D*S) :
    |timeMean S f| ≤ E*(1/(S*α)) + D/α := by
  rw [abs_mul,abs_of_pos hα] at hb
  unfold timeMean
  rw [abs_div,abs_of_pos hS,div_le_iff₀ hS]
  calc
    _ ≤ (E + D*S)/α := (le_div_iff₀ hα).mpr (by linarith only [hb])
    _ = _ := by field_simp

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem state_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    (t : ℝ) (ht : t ∈ uIcc 0 c.S) : paperBranch c z k t ∈ I :=
  paperBranch_range c z hs hs' k ((uIcc_of_le c.S_pos.le ▸ ht).1)

private theorem state_abs (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    (t : ℝ) (ht : t ∈ uIcc 0 c.S) : |paperBranch c z k t| ≤ 4 := by
  have hr := state_range c z hs hs' k t ht
  exact abs_le.mpr ⟨by linarith [hr.1],hr.2⟩

private theorem integrable_defect (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc 0 c.S)) :
    IntervalIntegrable (fun t => g t*(heldSlope c z t-paperBranch c z k t)) volume 0 c.S :=
  ((heldSlope_intervalIntegrable c z hs hs' 0 c.S).sub
    ((paperBranch_continuous c z hs hs' k).intervalIntegrable 0 c.S)).continuousOn_mul hg

/-- Gate versus head for every bounded joint Lipschitz potential on the state square. -/
theorem paper_head_lipschitz_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : k.val < 2*c.K/3) {H : ℝ → ℝ → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hmax : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ v ∈ Icc (1/4:ℝ) 4, |H x v| ≤ M)
    (hlip : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ y ∈ Icc (1/4:ℝ) 4,
      ∀ v ∈ Icc (1/4:ℝ) 4, ∀ w ∈ Icc (1/4:ℝ) 4,
        |H x v-H y w| ≤ L*(|x-y|+|v-w|)) :
    |timeMean c.S (fun t => H (paperBranch c z (paperBuffer c) t) (paperBufferedTail c z t) *
      (paperBranch c z k.val t-paperBranch c z (paperBuffer c) t))| ≤
      16*M*ErrorLedger.h₀ c + 48*L*ErrorLedger.h₁ := by
  let q : Fin c.K := ⟨paperBuffer c,paperBuffer_lt c⟩
  let α := paperRate k.val
  let β := paperRate q.val
  let A := paperBranch c z k.val
  let Z := paperBranch c z q.val
  let V := paperBufferedTail c z
  let g := fun t => H (Z t) (V t)
  let a := heldSlope c z
  have hα : 0 < α := paperRate_pos _
  have hβ : 0 < β := paperRate_pos _
  have h₁ : 0 ≤ ErrorLedger.h₁ := by norm_num [ErrorLedger.h₁]
  have h₁' : ErrorLedger.h₁ ≤ 1 := by norm_num [ErrorLedger.h₁]
  let DZ : ℝ≥0 := ⟨4*β,by positivity⟩
  let DV : ℝ≥0 := ⟨4*β*ErrorLedger.h₁,by positivity⟩
  have vslow : (DV:ℝ) ≤ DZ :=
    (mul_le_mul_of_nonneg_left h₁' (by positivity : 0 ≤ 4*β)).trans_eq (mul_one _)
  have zlip : LipschitzOnWith DZ Z (uIcc 0 c.S) :=
    LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => paperBranch_dist c z hs hs' q.val hx hy
  have vlip : LipschitzOnWith DV V (uIcc 0 c.S) :=
    LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => paperBufferedTail_dist c z hs hs' hx hy
  have zi := state_range c z hs hs' q.val
  have vi (t : ℝ) (h : t ∈ uIcc 0 c.S) : V t ∈ I :=
    paperBufferedTail_range c z hs hs' ((uIcc_of_le c.S_pos.le ▸ h).1)
  have zode := (paperBranch_regular c z hs hs' q.val).2
  have zint := moving_filter_primitive_bound c.S_pos hM hL zlip vlip zode zi vi hmax hlip
  have zerr := mean_from_integral c.S_pos hβ zint
  change |timeMean c.S (fun t => g t*(a t-Z t))| ≤
    8*M*(1/(c.S*β)) + (4*L*(4*β*ErrorLedger.h₁))/β at zerr
  rw [show (4*L*(4*β*ErrorLedger.h₁))/β=16*L*ErrorLedger.h₁ by field_simp; ring] at zerr
  have hgz (x : ℝ) (hx : x ∈ uIcc 0 c.S) (y : ℝ) (hy : y ∈ uIcc 0 c.S) :
      dist (g x) (g y) ≤ (8*L*β)*dist x y := by
    have sZ := zlip.dist_le_mul x hx y hy
    have sV := (vlip.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right vslow dist_nonneg)
    rw [Real.dist_eq (Z x)] at sZ
    rw [Real.dist_eq (V x)] at sV
    rw [Real.dist_eq (g x)]
    calc
      _ ≤ L*(|Z x-Z y|+|V x-V y|) := hlip _ (zi x hx) _ (zi y hy) _ (vi x hx) _ (vi y hy)
      _ ≤ L*((DZ:ℝ)*dist x y+(DZ:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (add_le_add sZ sV) hL
      _ = _ := by change L*(4*β*dist x y+4*β*dist x y)=_; ring
  let D : ℝ≥0 := ⟨8*L*β,by positivity⟩
  have gc : ContinuousOn g (uIcc 0 c.S) := (LipschitzOnWith.of_dist_le_mul (K := D) hgz).continuousOn
  have ra := paperBranch_regular c z hs hs' k.val
  have aerr := weighted_defect c.S_pos hα D.coe_nonneg ra.1 ra.2 (state_abs c z hs hs' k.val)
    (g := g) (fun t ht => hmax _ (zi t ht) _ (vi t ht)) hgz
  change |timeMean c.S (fun t => g t*(a t-A t))| ≤ 8*M*(1/(c.S*α)) + 4*(8*L*β/α) at aerr
  rw [show 4*(8*L*β/α) = 32*L*(β/α) by ring] at aerr
  have hb₁ := mul_le_mul_of_nonneg_left (paperRate_boundary c q) (by positivity : 0 ≤ 8*M)
  have hb₂ := mul_le_mul_of_nonneg_left (paperRate_boundary c k) (by positivity : 0 ≤ 8*M)
  have hrat := mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c k hk) (by positivity : 0 ≤ 32*L)
  change 8*M*(1/(c.S*β)) ≤ _ at hb₁
  change 8*M*(1/(c.S*α)) ≤ _ at hb₂
  change 32*L*(β/α) ≤ _ at hrat
  have d := defect_sub (integrable_defect c z hs hs' k.val gc) (integrable_defect c z hs hs' q.val gc)
  change |timeMean c.S (fun t => g t*(A t-Z t))| ≤ _
  exact d.trans (by linarith only [zerr,aerr,hb₁,hb₂,hrat])

/-- Far tail versus gate for every Lipschitz potential on the one-dimensional state interval. -/
theorem paper_tail_lipschitz_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : paperBuffer c+20 ≤ k.val) {φ : ℝ → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hmax : ∀ x ∈ Icc (1/4:ℝ) 4, |φ x| ≤ M)
    (hlip : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ y ∈ Icc (1/4:ℝ) 4, |φ x-φ y| ≤ L*|x-y|) :
    |timeMean c.S (fun t => φ (paperBranch c z k.val t) *
      (paperBranch c z (paperBuffer c) t-paperBranch c z k.val t))| ≤
      12*M*ErrorLedger.h₀ c + 16*L*ErrorLedger.h₁ := by
  let q : Fin c.K := ⟨paperBuffer c,paperBuffer_lt c⟩
  let α := paperRate k.val
  let β := paperRate q.val
  let A := paperBranch c z k.val
  let Z := paperBranch c z q.val
  let a := heldSlope c z
  let g := fun t => φ (A t)
  have hα : 0 < α := paperRate_pos _
  have hβ : 0 < β := paperRate_pos _
  have ar := state_range c z hs hs' k.val
  let lc : ℝ≥0 := ⟨L,hL⟩
  have hl : LipschitzOnWith lc φ I := LipschitzOnWith.of_dist_le_mul hlip
  let clip (x : ℝ) := max (1/4:ℝ) (min 4 x)
  have cm (x : ℝ) : clip x ∈ I := ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
  have fix {x : ℝ} (hx : x ∈ I) : clip x = x := by
    change max (1/4) (min 4 x) = x
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let F (x : ℝ) := φ (clip x)
  have fc : Continuous F := hl.continuousOn.comp_continuous (by unfold clip; fun_prop) cm
  have regular := paperBranch_regular c z hs hs' k.val
  have ai := filter_primitive_bound regular.1 regular.2 fc hM ar (fun x _ => hmax _ (cm x))
  have ae := mean_from_integral (f := fun t => F (A t)*(a t-A t)) (E := 4*M) (D := 0)
    c.S_pos hα (by simpa only [zero_mul,add_zero] using ai)
  have ae' : |timeMean c.S (fun t => g t*(a t-A t))| ≤ 4*M*(1/(c.S*α)) := by
    have eq : timeMean c.S (fun t => F (A t)*(a t-A t)) =
        timeMean c.S (fun t => g t*(a t-A t)) := by
      unfold timeMean
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      change φ (clip (A t)) * (a t-A t) = φ (A t) * (a t-A t)
      rw [show clip (A t) = A t from fix (ar t ht)]
    simpa only [eq,zero_div,add_zero] using ae
  let D : ℝ≥0 := ⟨4*L*α,by positivity⟩
  have glip : LipschitzOnWith D g (uIcc 0 c.S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      _ ≤ L*dist (A x) (A y) := hl.dist_le_mul _ (ar x hx) _ (ar y hy)
      _ ≤ L*(4*α*dist x y) := mul_le_mul_of_nonneg_left (paperBranch_dist c z hs hs' k.val hx hy) hL
      _ = _ := by change _=(4*L*α)*dist x y; ring
  have zr := paperBranch_regular c z hs hs' q.val
  have ze := weighted_defect c.S_pos hβ D.coe_nonneg zr.1 zr.2 (state_abs c z hs hs' q.val)
    (g := g) (fun t ht => hmax _ (ar t ht)) glip.dist_le_mul
  change |timeMean c.S (fun t => g t*(a t-Z t))| ≤ 8*M*(1/(c.S*β)) + 4*(4*L*α/β) at ze
  rw [show 4*(4*L*α/β) = 16*L*(α/β) by ring] at ze
  have bk := mul_le_mul_of_nonneg_left (paperRate_boundary c k) (by positivity : 0 ≤ 4*M)
  have bq := mul_le_mul_of_nonneg_left (paperRate_boundary c q) (by positivity : 0 ≤ 8*M)
  have br := mul_le_mul_of_nonneg_left (paperRate_far_ratio c k hk) (by positivity : 0 ≤ 16*L)
  change 4*M*(1/(c.S*α)) ≤ _ at bk
  change 8*M*(1/(c.S*β)) ≤ _ at bq
  change 16*L*(α/β) ≤ _ at br
  have d := defect_sub (integrable_defect c z hs hs' q.val glip.continuousOn)
    (integrable_defect c z hs hs' k.val glip.continuousOn)
  change |timeMean c.S (fun t => g t*(Z t-A t))| ≤ _
  exact d.trans (by linarith only [ae',ze,bk,bq,br])

end Feedback.MatrixRun
