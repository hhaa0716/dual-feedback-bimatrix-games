import Feedback.ScaleIntegrals
import Feedback.PotentialAverages

/-! Cell identities relating the exact weighted sums on the physical filter
bank to the integrals of its step profile. All test functions below are
evaluated at only finitely many states in the scale variable. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.ScaleIntegrals

private theorem map_step (c : Clock) (A : Fin c.K → ℝ) (F : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    stepProfile (fun i => F (A i)) x = F (stepProfile A x) := by
  have hx' : x*(c.K:ℝ) ≤ (c.K:ℝ) := (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have hn : ⌈x*c.K⌉₊ ≤ c.K := Nat.ceil_le.mpr hx'
  have hj : ⌈x*c.K⌉₊-1 < c.K := by have := c.K_pos; omega
  simp [stepProfile,extendByZero,hj]

/-- The unnormalized integral over the head has weight 1/K per cell. -/
theorem head_test_integral (c : Clock) (A : Fin c.K → ℝ) (F : ℝ → ℝ) :
    (∫ x in (0:ℝ)..(2/3), F (stepProfile A x)) =
      (∑ i : Fin (2*c.K/3), F (A ⟨i.val,by have := i.isLt; omega⟩))/(c.K:ℝ) := by
  let H := 2*c.K/3
  let B (k : Fin c.K) := F (A k)
  have hk := Nat.cast_pos (α := ℝ).mpr c.K_pos
  have hH : 3*H=2*c.K := by cases c <;> decide
  have hmid : node c.K H = 2/3 := by
    have hr : 3*(H:ℝ)=2*(c.K:ℝ) := by exact_mod_cast hH
    exact (div_eq_iff hk.ne').2 (by linarith)
  have hi (j : Fin c.K) : IntervalIntegrable (fun x => (1:ℝ) * stepProfile B x) volume
      (node c.K j.val) (node c.K (j.val+1)) := by
    have hle : node c.K j.val ≤ node c.K (j.val+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast j.val.le_succ) hk.le
    apply (intervalIntegrable_congr (g := fun _ => B j) _).mpr intervalIntegrable_const
    intro x hx
    change 1*stepProfile B x = B j
    rw [one_mul,step_eq_cell B j (uIoc_of_le hle ▸ hx)]
  have av (j : Fin c.K) : average (fun _ => 1) j = 1 := by
    simp [average,node,smul_eq_mul]
    field_simp
    ring
  have eq := integral_cells c.K_pos (Nat.zero_le H) (by omega : H ≤ c.K) B (fun _ => 1) hi
  simp only [av,one_mul, Nat.zero_le, true_and] at eq
  rw [show node c.K 0=0 by simp [node],hmid] at eq
  have idx (i : Fin H) : i.val < c.K := by have := i.isLt; omega
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin c.K => i.val < H), B i) =
      ∑ j : Fin H, B ⟨j.val,idx j⟩ := by
    apply Finset.sum_bij (fun i hi => (⟨i.val,(Finset.mem_filter.mp hi).2⟩ : Fin H))
    · intro _ _; exact Finset.mem_univ _
    · intro i _ j _ he; exact Fin.ext (congrArg (fun q : Fin H => q.val) he)
    · intro j _; exact ⟨⟨j.val,idx j⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,rfl⟩
    · intro _ _; rfl
  rw [hsum] at eq
  refine (intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 2/3) ?_).trans eq
  intro x hx
  exact (map_step c A F (hx.2.le.trans (by norm_num))).symm

/-- Integrating a function of the state over the tail gives its original
finite weighted sum, for arbitrary (even discontinuous) state tests. -/
theorem tail_test_integral (c : Clock) (A : Fin c.K → ℝ) (F : ℝ → ℝ) :
    (∫ x in (2/3:ℝ)..1, paperTailDensity x * F (stepProfile A x)) =
      (∑ k ∈ paperTailScales c, paperTailGate c k * F (A k))/(c.K:ℝ) := by
  let H := 2*c.K/3
  let B (k : Fin c.K) := F (A k)
  have hk : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  have hH : 3*H = 2*c.K := by cases c <;> decide
  have hmid : node c.K H = 2/3 := by
    have hr : 3*(H:ℝ) = 2*(c.K:ℝ) := by exact_mod_cast hH
    exact (div_eq_iff hk.ne').2 (by linarith)
  have htop : node c.K c.K = 1 := div_self hk.ne'
  have he {x : ℝ} (hx : x ≤ 1) : stepProfile B x = F (stepProfile A x) := map_step c A F hx
  have hi (k : Fin c.K) : IntervalIntegrable (fun x => paperTailDensity x * stepProfile B x)
      volume (node c.K k.val) (node c.K (k.val+1)) := by
    have hle : node c.K k.val ≤ node c.K (k.val+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast k.val.le_succ) hk.le
    have hu : node c.K (k.val+1) ≤ 1 := (div_le_one hk).2 (by exact_mod_cast k.isLt)
    have hc : ContinuousOn paperTailDensity (uIcc (node c.K k.val) (node c.K (k.val+1))) := by
      unfold paperTailDensity
      fun_prop (disch := intro t ht; have ht' := (uIcc_of_le hle ▸ ht).2.trans hu
                         positivity [show 0 < 1-3*t/4 by linarith])
    apply (intervalIntegrable_congr (g := fun x => paperTailDensity x * B k) _).mpr
    · exact hc.intervalIntegrable.mul_const _
    · intro x hx
      exact congrArg (paperTailDensity x * ·) (step_eq_cell B k (uIoc_of_le hle ▸ hx))
  have val (i : Fin c.K) : average paperTailDensity i = paperTailGate c i := by
    simp only [average,node,paperTailGate,Nat.cast_add,Nat.cast_one]
  have eq := integral_cells c.K_pos (m := H) (n := c.K) (by omega) le_rfl B paperTailDensity hi
  have hs : Finset.univ.filter (fun i : Fin c.K => H ≤ i.val ∧ i.val < c.K) = paperTailScales c := by
    ext i
    simp only [paperTailScales,Finset.mem_filter,Finset.mem_univ,true_and,i.isLt,and_true,H]
  rw [hmid,htop,hs] at eq
  simp only [val,B] at eq
  refine (intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (2/3:ℝ) ≤ 1) ?_).trans eq
  intro x hx
  exact congrArg (paperTailDensity x * ·) (he hx.2.le).symm

end Feedback.ScaleIntegrals

namespace Feedback.MatrixRun
open ScaleIntegrals
variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem paperHeadMean_integral (t : ℝ) :
    paperHeadMean c z t =
      (3/2)*(∫ x in (0:ℝ)..(2/3), stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x) := by
  have eq := head_test_integral c (fun i : Fin c.K => paperBranch c z i.val t) id
  simp only [id_eq] at eq
  rw [eq,paperHeadMean]
  have hH : 3*(2*c.K/3)=2*c.K := by cases c <;> decide
  have hR : 3*((2*c.K/3:ℕ):ℝ)=2*(c.K:ℝ) := by exact_mod_cast hH
  rw [show ((2*c.K/3:ℕ):ℝ) = (2/3)*(c.K:ℝ) by linarith]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem paperFullTail_integral (t : ℝ) :
    paperFullTail c z t = 2*(∫ x in (2/3:ℝ)..1, paperTailDensity x *
      stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x) := by
  have eq := tail_test_integral c (fun i : Fin c.K => paperBranch c z i.val t) id
  simp only [id_eq] at eq
  rw [eq,paperFullTail]
  ring

/-- Both the additional potential and the baseline affine multiplier use
this identity. The factor two is the normalization of the tail mass. -/
theorem paperTailCorrection_integral (φ : ℝ → ℝ) (t : ℝ) :
    paperTailCorrection c z φ t = 2*(∫ x in (2/3:ℝ)..1, paperTailDensity x *
      (φ (stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x) *
        (paperBranch c z (paperBuffer c) t -
          stepProfile (fun i : Fin c.K => paperBranch c z i.val t) x))) := by
  rw [tail_test_integral c (fun i : Fin c.K => paperBranch c z i.val t)
    (fun y => φ y*(paperBranch c z (paperBuffer c) t-y)),paperTailCorrection]
  ring

end Feedback.MatrixRun
