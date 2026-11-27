import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Per-column clipping and the transient budget. All bounds concern real
payoffs and include the endpoints of the permitted accuracy interval. -/
namespace Feedback
noncomputable section

def rawCap (s : ℝ) := 1 / s - 5 / 4

def reducedCap (s : ℝ) := rawCap s - 3 / 20

def clipSlope (s c : ℝ) := min (reducedCap s) (max (1 / 4) c)

def clipAmplitude (s : ℝ) := s * (1 / 4 - s / (1 - s))

def clipChord (s z : ℝ) :=
  clipAmplitude s * (reducedCap s - z) / (reducedCap s - 1 / 4)

def clipPenalty (s : ℝ) (warm : Bool) :=
  if warm then (1 - s) * (3 / 20) else 0

theorem clip_parameters {s : ℝ} (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1 / 5) :
    0 < s ∧ s / (1 - s) ≤ 1 / 4 ∧ 1 / 4 < reducedCap s ∧ reducedCap s ≤ 4 := by
  have hs : 0 < s := by linarith
  have h1 : 0 < 1 - s := by linarith
  have lo : (5 : ℝ) ≤ 1 / s := (le_div_iff₀ hs).2 (by linarith)
  have hi : 1 / s ≤ (53/10 : ℝ) := (div_le_iff₀ hs).2 (by linarith)
  refine ⟨hs, (div_le_iff₀ h1).2 (by linarith), ?_, ?_⟩ <;>
    unfold reducedCap rawCap <;> linarith

theorem clipSlope_mem {s c : ℝ} (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1 / 5) :
    1 / 4 ≤ clipSlope s c ∧ clipSlope s c ≤ reducedCap s := by
  obtain ⟨_, _, hc, _⟩ := clip_parameters hlo hhi
  exact ⟨le_min hc.le (le_max_left _ _), min_le_left _ _⟩

theorem clipped_separation {s c Q D : ℝ} (warm : Bool)
    (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1 / 5)
    (hlow : s / (1-s) ≤ c) (hraw : c ≤ rawCap s)
    (hafter : warm = false → c ≤ reducedCap s)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1) (hsep : s*(1+c) < Q+c*D) :
    s*(1+clipSlope s c) - clipChord s (clipSlope s c) - clipPenalty s warm
      ≤ Q + clipSlope s c*D := by
  obtain ⟨hs, hn, hc, _⟩ := clip_parameters hlo hhi
  have hd : 0 ≤ clipAmplitude s := mul_nonneg hs.le (sub_nonneg.mpr hn)
  have hpen : 0 ≤ clipPenalty s warm := by
    cases warm <;> simp [clipPenalty]
    linarith
  by_cases h : c ≤ 1/4
  · have hclip : clipSlope s c = 1/4 := by
      rw [clipSlope, max_eq_left h, min_eq_right hc.le]
    have hchord : clipChord s (1/4) = clipAmplitude s := by
      unfold clipChord
      exact mul_div_cancel_right₀ _ (ne_of_gt (sub_pos.mpr hc))
    rw [hclip, hchord]
    unfold clipAmplitude
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hD₀,
      mul_nonneg hs.le (sub_nonneg.mpr hlow)]
  · have hlow' : 1/4 ≤ c := (lt_of_not_ge h).le
    by_cases h' : c ≤ reducedCap s
    · have hclip : clipSlope s c = c := by
        rw [clipSlope, max_eq_right hlow', min_eq_right h']
      have hchord : 0 ≤ clipChord s c :=
        div_nonneg (mul_nonneg hd (sub_nonneg.mpr h')) (sub_nonneg.mpr hc.le)
      rw [hclip]
      linarith
    · have htop := le_of_not_ge h'
      have hclip : clipSlope s c = reducedCap s := by
        rw [clipSlope, max_eq_right hlow', min_eq_left htop]
      have hw : warm = true := by
        cases warm with
        | false => exact False.elim (h' (hafter rfl))
        | true => rfl
      have hgap : 0 ≤ (3/20 : ℝ) - (c - reducedCap s) := by
        unfold reducedCap
        linarith
      rw [hclip, hw]
      simp only [clipPenalty, ↓reduceIte, clipChord, sub_self,
        mul_zero, zero_div, sub_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr hD₁),
        mul_nonneg hgap (show 0 ≤ 1 - s by linarith)]

def payoffScale (s : ℝ) := (7 / 4) / (2 - s / (1-s))

def anchorLoss (s : ℝ) := 1/5 - payoffScale s * s

def clipA (s : ℝ) :=
  (5/4) * anchorLoss s + payoffScale s * clipAmplitude s * reducedCap s /
    (reducedCap s - 1/4)

def clipB (s : ℝ) :=
  anchorLoss s - payoffScale s * clipAmplitude s / (reducedCap s - 1/4)

theorem clip_affine (s z : ℝ) :
    anchorLoss s * (1+z) + anchorLoss s / 4 + payoffScale s * clipChord s z
      = clipA s + clipB s * z := by
  unfold clipA clipB clipChord
  ring

theorem payoffScale_bounds {s : ℝ} (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1 / 5) :
    0 < payoffScale s ∧ payoffScale s ≤ 1 := by
  obtain ⟨_, hn, _, _⟩ := clip_parameters hlo hhi
  have hden : 0 < 2 - s / (1-s) := by linarith
  exact ⟨div_pos (by norm_num) hden, (div_le_iff₀ hden).2 (by linarith)⟩

theorem anchorLoss_nonneg {s : ℝ} (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1 / 5) :
    0 ≤ anchorLoss s := by
  have hk := (payoffScale_bounds hlo hhi).2
  have hs := (clip_parameters hlo hhi).1
  unfold anchorLoss
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hs.le]

theorem anchor_floor_excess {s row : ℝ} (hlo : 99 / 500 ≤ s) (hhi : s ≤ 1/5)
    (hr : s ≤ row) :
    0 ≤ max (1/5) (payoffScale s*row) - payoffScale s*row ∧
    max (1/5) (payoffScale s*row) - payoffScale s*row ≤ anchorLoss s := by
  have hk := (payoffScale_bounds hlo hhi).1
  refine ⟨sub_nonneg.mpr (le_max_right _ _), ?_⟩
  rw [sub_le_iff_le_add]
  apply max_le
  · unfold anchorLoss
    nlinarith [mul_le_mul_of_nonneg_left hr hk.le]
  · linarith [anchorLoss_nonneg hlo hhi]

/-- Clipping, rescaling, and raising the scaled anchor give the affine
loss in the reference separation inequality. The last input bounds the
loss in replacing the discrete branch payoffs by continuous payoffs. -/
theorem scaled_clipped_separation {s c Q D row interp μ : ℝ} (warm : Bool)
    (hlo : 99/500 ≤ s) (hhi : s ≤ 1/5)
    (hlow : s/(1-s) ≤ c) (hraw : c ≤ rawCap s)
    (hafter : warm = false → c ≤ reducedCap s)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1) (hsep : s*(1+c) < Q+c*D)
    (hanchor : s ≤ row) (hinterp : interp ≤ μ) :
    1/5 * (1 + clipSlope s c) - (clipA s + clipB s * clipSlope s c)
        - payoffScale s * clipPenalty s warm - μ
      ≤ payoffScale s * (Q + clipSlope s c * D)
        - (max (1/5) (payoffScale s * row) - payoffScale s * row)/4 - interp := by
  have hk := (payoffScale_bounds hlo hhi).1
  have hclip := mul_le_mul_of_nonneg_left
    (clipped_separation warm hlo hhi hlow hraw hafter hD₀ hD₁ hsep) hk.le
  have ha := (anchor_floor_excess hlo hhi hanchor).2
  rw [← clip_affine]
  unfold anchorLoss at *
  linarith only [hclip, ha, hinterp]

theorem clip_target_coefficients :
    let s : ℝ := 39703 / 200000
    reducedCap s = 722079 / 198515 ∧
    clipA s = 258915873386511 / 96709234264448000 ∧
    clipB s = 121780097246511 / 75554089269100000 := by
  norm_num [clipA, clipB, clipAmplitude, payoffScale, anchorLoss, reducedCap, rawCap]

/-- The ceiling and the separation of the time scales give the two product
bounds on the window and horizon; they can be used without forming the
astronomically large natural number denoting the horizon. -/
theorem transient_fraction {window horizon rate : ℝ}
    (hT : 0 < horizon) (hP : 0 ≤ window)
    (hwin : rate * window ≤ 9)
    (hsched : (2:ℝ)^30 * 64^10 ≤ rate * horizon) :
    12 * window / horizon < 1 / (10:ℝ)^20 := by
  have haux : window * ((2:ℝ)^30 * 64^10) ≤ 9 * horizon := by
    calc
      _ ≤ window * (rate * horizon) := mul_le_mul_of_nonneg_left hsched hP
      _ = (rate * window) * horizon := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hwin hT.le
  have hpos : (0:ℝ) < 2^30 * 64^10 := by norm_num
  have hw : window ≤ 9 * horizon / ((2:ℝ)^30 * 64^10) :=
    (le_div_iff₀ hpos).2 haux
  apply (div_lt_iff₀ hT).2
  norm_num at hw ⊢
  linarith

theorem scaled_transient {s window horizon rate : ℝ}
    (hlo : 99/500 ≤ s) (hhi : s ≤ 1/5) (hT : 0 < horizon) (hP : 0 ≤ window)
    (hwin : rate * window ≤ 9)
    (hsched : (2:ℝ)^30 * 64^10 ≤ rate * horizon) :
    12 * payoffScale s * ((1-s)*(3/20)) * window / horizon < 1/(10:ℝ)^20 := by
  have hk := (payoffScale_bounds hlo hhi)
  have hs := (clip_parameters hlo hhi).1
  have hcoef₀ : 0 ≤ (1-s)*(3/20) := by linarith
  have hcoef₁ : (1-s)*(3/20) ≤ 1 := by linarith
  have hcoef := (mul_le_mul_of_nonneg_right hk.2 hcoef₀).trans (by simpa using hcoef₁)
  have hf := transient_fraction hT hP hwin hsched
  have hmul := mul_le_mul_of_nonneg_right hcoef hP
  apply lt_of_le_of_lt _ hf
  apply div_le_div_of_nonneg_right _ hT.le
  linarith only [hmul]

end
end Feedback
