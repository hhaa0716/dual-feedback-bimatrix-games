import Feedback.Clip
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! At the constant quarter profile the potential corrections vanish. The
remaining scalar, including the signed panel gain, changes sign at a
quadratic algebraic number. -/
noncomputable section
namespace Feedback.Update35

def cornerScalar (s : ℝ) : ℝ :=
  -(1/1280) + clipA s/4 + clipB s/16 - (3/64)*(1-payoffScale s)

theorem cornerScalar_eq {s : ℝ} (hlo : 99/500 ≤ s) (hhi : s ≤ 1/5) :
    cornerScalar s = 7*(4*s^2-26*s+5)/(256*(2-3*s)) := by
  have hred := (clip_parameters hlo hhi).2.2.1
  have hcap : reducedCap s - 1/4 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hred)
  have loss : clipA s + clipB s / 4 =
      (3/2)*anchorLoss s + payoffScale s * clipAmplitude s := by
    have h := clip_affine s (1/4)
    have he : clipChord s (1/4) = clipAmplitude s := by
      unfold clipChord
      exact mul_div_cancel_right₀ (clipAmplitude s) hcap
    rw [he] at h
    linarith only [h]
  have hs1 : 1-s ≠ 0 := by linarith
  have hs2 : 2-3*s ≠ 0 := by linarith
  have hratio : 2-s/(1-s) = (2-3*s)/(1-s) := by
    apply (eq_div_iff hs1).mpr
    rw [sub_mul,div_mul_cancel₀ _ hs1]
    ring
  have hk : payoffScale s = (7*(1-s))/(4*(2-3*s)) := by
    unfold payoffScale
    rw [hratio,div_div_eq_mul_div]
    field_simp [hs2]
  calc
    cornerScalar s = -(1/1280) + ((3/2)*anchorLoss s +
        payoffScale s * clipAmplitude s)/4 - (3/64)*(1-payoffScale s) := by
      unfold cornerScalar
      linarith only [loss]
    _ = _ := by
      unfold anchorLoss clipAmplitude
      rw [hk]
      field_simp [hs1,hs2]
      ring

theorem cornerScalar_pos_iff {s : ℝ} (hlo : 99/500 ≤ s) (hhi : s ≤ 1/5) :
    0 < cornerScalar s ↔ s < (13-Real.sqrt 149)/4 := by
  rw [cornerScalar_eq hlo hhi]
  have hs : 0 < 256*(2-3*s) := by linarith
  rw [div_pos_iff_of_pos_right hs]
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 149)
  have hsum : 0 < 13-4*s+Real.sqrt 149 := by
    linarith only [hhi, Real.sqrt_nonneg 149]
  have hfactor : (13-4*s-Real.sqrt 149)*(13-4*s+Real.sqrt 149) =
      4*(4*s^2-26*s+5) := by nlinarith only [hroot]
  constructor
  · intro h
    have hprod : 0 < (13-4*s-Real.sqrt 149)*(13-4*s+Real.sqrt 149) := by
      rw [hfactor]
      linarith only [h]
    have hleft := (mul_pos_iff_of_pos_right hsum).mp hprod
    linarith only [hleft]
  · intro h
    have hleft : 0 < 13-4*s-Real.sqrt 149 := by linarith only [h]
    have hprod := mul_pos hleft hsum
    rw [hfactor] at hprod
    linarith only [hprod]

#print axioms cornerScalar_eq
#print axioms cornerScalar_pos_iff
end Feedback.Update35
