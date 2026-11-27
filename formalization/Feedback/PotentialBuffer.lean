import Feedback.PaperMomentFilter
import Feedback.PaperGateMass
import Mathlib.Order.Interval.Finset.Fin

/-! The buffered tail of Appendix C. Scales are indexed from zero, so the
first far-tail index is the gate index plus twenty. The comparison uses
only the omitted mass and the oscillation of a single filtered slope. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback

def paperTailScales (c : Clock) : Finset (Fin c.K) :=
  Finset.univ.filter (fun k => 2*c.K/3 ≤ k.val)

def paperFarScales (c : Clock) : Finset (Fin c.K) :=
  (paperTailScales c).filter (fun k => paperBuffer c + 20 ≤ k.val)

def paperNearScales (c : Clock) : Finset (Fin c.K) :=
  (paperTailScales c).filter (fun k => ¬ paperBuffer c + 20 ≤ k.val)

theorem paperTail_split (c : Clock) (f : Fin c.K → ℝ) :
    (∑ k ∈ paperTailScales c, f k) =
      (∑ k ∈ paperFarScales c, f k) + (∑ k ∈ paperNearScales c, f k) :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem paperTail_mass (c : Clock) :
    (∑ k ∈ paperTailScales c, paperTailGate c k) = (c.K:ℝ)/2 := by
  let H := 2*c.K/3
  have hH : H < c.K := by dsimp only [H]; have := c.K_pos; omega
  let gate := paperGate c (fun _ => 0)
  let head := Finset.univ.filter (fun k : Fin c.K => k.val < H)
  have hhead : head = Finset.Iio (⟨H,hH⟩ : Fin c.K) := by
    ext i
    simp only [head, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  have card : head.card = H := by rw [hhead, Fin.card_Iio]
  have hheadSum : (∑ k ∈ head, gate k 0) = (H:ℝ)*(3/4) := by
    calc
      _ = ∑ _k ∈ head, (3/4:ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : k.val < 2*c.K/3 := (Finset.mem_filter.mp hk).2
        norm_num [gate,paperGate,h,paperGateFactor]
      _ = _ := by simp [card]
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin c.K => k.val < H) (fun k => gate k 0)
  have tail : Finset.univ.filter (fun k : Fin c.K => ¬ k.val < H) = paperTailScales c := by
    simp [not_lt,paperTailScales,H]
  rw [tail] at split
  have htailSum : (∑ k ∈ paperTailScales c, gate k 0) =
      ∑ k ∈ paperTailScales c, paperTailGate c k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact if_neg (not_lt.mpr (Finset.mem_filter.mp hk).2)
  rw [htailSum] at split
  have tot := paperGate_sum c (fun _ => 0) 0
  change (∑ k, gate k 0) = _ at tot
  norm_num [paperGateFactor] at tot
  have hex : 3*H = 2*c.K := by cases c <;> decide
  have hr : 3*(H:ℝ) = 2*c.K := by exact_mod_cast hex
  linarith only [split,tot,hheadSum,hr]

theorem paperNear_card (c : Clock) : (paperNearScales c).card = 39 := by
  let H := 2*c.K/3
  have hp : H+39 < c.K := by dsimp only [H]; have := c.K_large; omega
  have hi : paperNearScales c =
      Finset.Ico (⟨H, by omega⟩ : Fin c.K) (⟨H+39,hp⟩ : Fin c.K) := by
    apply Finset.ext
    intro k
    rw [Finset.mem_Ico]
    constructor
    · intro hk
      obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hk
      have hl : H ≤ k.val := (Finset.mem_filter.mp ht).2
      change ¬ (H+20-1)+20 ≤ k.val at hu
      exact ⟨hl, show k.val < H+39 by omega⟩
    · rintro ⟨hl,hu⟩
      change H ≤ k.val at hl
      change k.val < H+39 at hu
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩, ?_⟩
      change ¬ (H+20-1)+20 ≤ k.val
      omega
  rw [hi,Fin.card_Ico]
  exact Nat.add_sub_cancel_left H 39

theorem paperNear_mass_le (c : Clock) :
    (∑ k ∈ paperNearScales c, paperTailGate c k) ≤ 120 := by
  calc
    _ ≤ ∑ _k ∈ paperNearScales c, (3:ℝ) :=
      Finset.sum_le_sum (fun k _ => (paperTailGate_range c k).2)
    _ ≤ _ := by norm_num [paperNear_card]

theorem paperFar_mass_pos (c : Clock) : 0 < ∑ k ∈ paperFarScales c, paperTailGate c k := by
  have h := paperTail_split c (paperTailGate c)
  rw [paperTail_mass] at h
  have hk : (65536:ℝ) ≤ c.K := by exact_mod_cast c.K_large
  linarith [paperNear_mass_le c]

theorem paperRate_far_ratio (c : Clock) (k : Fin c.K) (hk : paperBuffer c+20 ≤ k.val) :
    paperRate k.val / paperRate (paperBuffer c) ≤ ErrorLedger.h₁ := by
  apply (div_le_iff₀ (paperRate_pos _)).mpr
  rw [mul_comm]
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/64:ℝ)) (by norm_num : (1/64:ℝ) ≤ 1) hk
  simpa only [paperRate, ErrorLedger.h₁, pow_add, one_div_pow] using hp

theorem paperRate_far_le (c : Clock) (k : Fin c.K) (hk : k ∈ paperFarScales c) :
    paperRate k.val ≤ paperRate (paperBuffer c) * ErrorLedger.h₁ := by
  rw [mul_comm]
  exact (div_le_iff₀ (paperRate_pos _)).mp (paperRate_far_ratio c k (Finset.mem_filter.mp hk).2)

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def paperFullTail (t : ℝ) : ℝ :=
  (2/(c.K:ℝ)) * ∑ k ∈ paperTailScales c, paperTailGate c k * paperBranch c z k.val t

def paperBufferedTail (t : ℝ) : ℝ :=
  (∑ k ∈ paperFarScales c, paperTailGate c k * paperBranch c z k.val t) /
    (∑ k ∈ paperFarScales c, paperTailGate c k)

theorem paperFullTail_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperFullTail c z) := by
  unfold paperFullTail
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_const.mul (paperBranch_continuous c z hs hs' k.val))

theorem paperBufferedTail_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperBufferedTail c z) := by
  unfold paperBufferedTail
  exact (continuous_finsetSum _ fun k _ =>
    continuous_const.mul (paperBranch_continuous c z hs hs' k.val)).div_const _

theorem paperFullTail_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    paperFullTail c z t ∈ Icc (1/4) 4 := by
  let w := paperTailGate c
  let A := fun k : Fin c.K => paperBranch c z k.val t
  have hK := Nat.cast_pos (α := ℝ).mpr c.K_pos
  have lo : (∑ k ∈ paperTailScales c, w k*(1/4)) ≤ ∑ k ∈ paperTailScales c, w k * A k :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (paperBranch_range c z hs hs' k.val ht).1 (paperTailGate_range c k).1)
  have hi : (∑ k ∈ paperTailScales c, w k * A k) ≤ ∑ k ∈ paperTailScales c, w k * 4 :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (paperBranch_range c z hs hs' k.val ht).2 (paperTailGate_range c k).1)
  have mass : ∑ k ∈ paperTailScales c, w k = (c.K:ℝ)/2 := paperTail_mass c
  rw [← Finset.sum_mul,mass] at lo hi
  rw [mem_Icc,paperFullTail, div_mul_eq_mul_div,le_div_iff₀ hK, div_le_iff₀ hK]
  dsimp only [w,A] at lo hi
  constructor <;> linarith only [lo,hi]

theorem paperBufferedTail_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    paperBufferedTail c z t ∈ Icc (1/4) 4 := by
  unfold paperBufferedTail
  rw [mem_Icc, le_div_iff₀ (paperFar_mass_pos c), div_le_iff₀ (paperFar_mass_pos c),
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    rw [mul_comm (1/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (paperBranch_range c z hs hs' _ ht).1 (paperTailGate_range c k).1
  · apply Finset.sum_le_sum
    intro k _
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (paperBranch_range c z hs hs' _ ht).2 (paperTailGate_range c k).1

theorem paperBranch_dist (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    {x y : ℝ} (hx : x ∈ uIcc 0 c.S) (hy : y ∈ uIcc 0 c.S) :
    dist (paperBranch c z k x) (paperBranch c z k y) ≤ 4*paperRate k * dist x y := by
  have hsub := uIcc_subset_uIcc hy hx
  have hi := ((paperBranch_regular c z hs hs' k).1.mono hsub).integral_deriv_eq_sub
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := y) (b := x) (f := deriv (paperBranch c z k)) (C := 4*paperRate k) (by
      filter_upwards [paperBranch_deriv_bound c z hs hs' k] with t ht hmem
      exact (Real.norm_eq_abs _).symm ▸ ht (hsub (uIoc_subset_uIcc hmem)))
  simpa only [hi,Real.norm_eq_abs,Real.dist_eq] using hh

theorem paperBufferedTail_dist (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {x y : ℝ} (hx : x ∈ uIcc 0 c.S) (hy : y ∈ uIcc 0 c.S) :
    dist (paperBufferedTail c z x) (paperBufferedTail c z y) ≤
      (4*paperRate (paperBuffer c)*ErrorLedger.h₁)*dist x y := by
  rw [Real.dist_eq, paperBufferedTail, paperBufferedTail, ← sub_div, abs_div,
    abs_of_pos (paperFar_mass_pos c), div_le_iff₀ (paperFar_mass_pos c), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [← mul_sub, abs_mul, abs_of_nonneg (paperTailGate_range c k).1, mul_comm _ (paperTailGate c k)]
  apply mul_le_mul_of_nonneg_left _ (paperTailGate_range c k).1
  apply (paperBranch_dist c z hs hs' k.val hx hy).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (paperRate_far_le c k hk) (by norm_num)

theorem paperBufferedTail_lipschitz (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    LipschitzOnWith (Real.toNNReal (4*paperRate (paperBuffer c)*ErrorLedger.h₁))
      (paperBufferedTail c z) (uIcc 0 c.S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h : 0 ≤ 4*paperRate (paperBuffer c)*ErrorLedger.h₁ := by
    unfold ErrorLedger.h₁
    positivity [paperRate_pos (paperBuffer c)]
  rw [Real.coe_toNNReal _ h]
  exact paperBufferedTail_dist c z hs hs' hx hy

theorem paperFullTail_close (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    |paperFullTail c z t-paperBufferedTail c z t| ≤ 48*20/(c.K:ℝ) := by
  let B := paperBufferedTail c z t
  let w := paperTailGate c
  let A := fun k : Fin c.K => paperBranch c z k.val t
  have hK : (0:ℝ) < c.K := by exact_mod_cast c.K_pos
  have far : (∑ k ∈ paperFarScales c, w k * (A k-B)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [B,paperBufferedTail,w,A]
    rw [mul_comm _ (_ / _), div_mul_cancel₀ _ (paperFar_mass_pos c).ne', sub_self]
  have eq : paperFullTail c z t - B =
      (2/(c.K:ℝ)) * ∑ k ∈ paperNearScales c, w k * (A k-B) := by
    have split := paperTail_split c (fun k => w k*(A k-B))
    rw [far,zero_add] at split
    rw [← split, paperFullTail]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w, A, paperTail_mass]
    field_simp
  have slack : (∑ k ∈ paperNearScales c, |w k*(A k-B)|) ≤ 480 := by
    calc
      _ ≤ ∑ k ∈ paperNearScales c, w k*4 := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (paperTailGate_range c k).1]
        apply mul_le_mul_of_nonneg_left _ (paperTailGate_range c k).1
        have ha := paperBranch_range c z hs hs' k.val ht
        have hb := paperBufferedTail_range c z hs hs' ht
        dsimp only [A,B]
        exact abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        dsimp only [w]
        linarith only [paperNear_mass_le c]
  change |paperFullTail c z t-B| ≤ _
  rw [eq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/c.K)]
  calc
    _ ≤ (2/(c.K:ℝ))*480 := mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans slack)
      (by positivity)
    _ = _ := by ring

end MatrixRun
end Feedback
