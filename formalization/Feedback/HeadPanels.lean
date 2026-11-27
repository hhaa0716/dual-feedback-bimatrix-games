import Feedback.HeadPrefix
import Feedback.Support

/-! Pointwise panel bounds from the same cumulative head profile. Upper and
lower coefficient bounds include the variance-bin cut, prior to integration. -/
noncomputable section
namespace Feedback.Head
open Set MeasureTheory
open scoped Interval

def headA (f x : ℝ) : ℝ := 3*f/4-(9*f/8)*x
def headD (f u v : ℝ) : ℝ := 3*(v+f*u)/8
def headDL (f u v : ℝ) : ℝ := 3*(v-f*u)/8
def headS (f u : ℝ) : ℝ := 3*f*u/4
def headT (c : ℝ → ℝ) (f u v x : ℝ) : ℝ :=
  headD f u v - (9*f/8)*(∫ y in (0:ℝ)..x, c y)

def panelAlo (f u l e : ℝ) : ℝ :=
  max (max (max 0 (l*headS f u/4)) (3*f/4-4*(1-l)*headS f u))
    ((3*f/4)*l-(9*f/8)/u*Real.sqrt (e/6))

def panelAhi (f u h e : ℝ) : ℝ :=
  min (min (min (3*f/4) (4*h*headS f u)) (3*f/4-(1-h)*headS f u/4))
    ((3*f/4)*h+(9*f/8)/u*Real.sqrt (e/6))

def panelD (f u v p : ℝ) : ℝ := max (headDL f u v + p*headS f u) 0

/-- If the column coefficient lies in a consecutive fraction panel, the
row coefficient belongs to its explicit denominator-safe, variance-narrowed
interval and the positive column coefficient belongs to its clipped interval. -/
theorem panel_coefficients {c : ℝ → ℝ} {f u v l h x e : ℝ}
    (hf : 0 < f) (hu : 0 < u) (hx : x ∈ Icc 0 (2/3))
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ e)
    (hp : headT c f u v x ∈ Icc (headDL f u v + l*headS f u) (headDL f u v + h*headS f u)) :
    headA f x ∈ Icc (panelAlo f u l e) (panelAhi f u h e) ∧
        max (headT c f u v x) 0 ∈ Icc (panelD f u v l) (panelD f u v h) := by
  let H := 9*f/8
  let m := 3*f/4
  let P := ∫ y in (0:ℝ)..x, c y
  let Q := ∫ y in x..(2/3), c y
  let I := ∫ y in (0:ℝ)..(2/3), (c y-u)^2
  have hL : (0:ℝ) ≤ 2/3 := by norm_num
  have hH : 0 < H := by dsimp [H]; positivity
  have hleft : [[(0:ℝ),x]] ⊆ [[(0:ℝ),2/3]] := by
    rw [uIcc_of_le hx.1, uIcc_of_le hL]
    exact Icc_subset_Icc le_rfl hx.2
  have hright : [[x,(2/3:ℝ)]] ⊆ [[(0:ℝ),2/3]] := by
    rw [uIcc_of_le hx.2, uIcc_of_le hL]
    exact Icc_subset_Icc hx.1 le_rfl
  have mass_bound (b d : ℝ) (hd : b ≤ d) (hh : Icc b d ⊆ Icc 0 (2/3))
      (hi : IntervalIntegrable c volume b d) :
      (d-b)/4 ≤ (∫ y in b..d, c y) ∧ (∫ y in b..d, c y) ≤ 4*(d-b) := by
    have hlo := intervalIntegral.integral_mono_on hd
      (intervalIntegrable_const (c := (1/4:ℝ))) hi (fun y hy => (hb y (hh hy)).1)
    have hhi := intervalIntegral.integral_mono_on hd hi
      (intervalIntegrable_const (c := (4:ℝ))) (fun y hy => (hb y (hh hy)).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hP := mass_bound 0 x hx.1 (Icc_subset_Icc le_rfl hx.2) (hc.mono_set hleft)
  have hQ := mass_bound x (2/3) hx.2 (Icc_subset_Icc hx.1 le_rfl) (hc.mono_set hright)
  change (x-0)/4 ≤ P ∧ P ≤ 4*(x-0) at hP
  change (2/3-x)/4 ≤ Q ∧ Q ≤ 4*(2/3-x) at hQ
  have hsum : P+Q = 2/3*u := (intervalIntegral.integral_add_adjacent_intervals
    (hc.mono_set hleft) (hc.mono_set hright)).trans hm
  have hrel : headA f x = H*(2/3-x) := by unfold headA H; ring
  have hrel' : m-headA f x = H*x := by unfold headA H m; ring
  have hTQ : headT c f u v x - headDL f u v = H*Q := by
    change 3*(v+f*u)/8 - H*P - 3*(v-f*u)/8 = H*Q
    dsimp only [H]
    linear_combination -(9*f/8)*hsum
  have hTP : headD f u v-headT c f u v x = H*P := by unfold headT; ring
  have hDS : headD f u v = headDL f u v+headS f u := by unfold headD headDL headS; ring
  have blo := mul_le_mul_of_nonneg_left hQ.1 hH.le
  have bhi := mul_le_mul_of_nonneg_left hQ.2 hH.le
  have alo := mul_le_mul_of_nonneg_left hP.1 hH.le
  have ahi := mul_le_mul_of_nonneg_left hP.2 hH.le
  obtain ⟨low,high⟩ := hp
  have hp0 := mul_nonneg hH.le hx.1
  have hp1 := mul_nonneg hH.le (sub_nonneg.mpr hx.2)
  have sc := headcoupled (v:=v) hf.le hu hx hc hb hm
  have sb : |headA f x-(headT c f u v x-headDL f u v)/u| ≤ H/u*Real.sqrt (e/6) :=
    sc.1.trans (sc.2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he (by norm_num))) (div_nonneg hH.le hu.le)))
  have flo : m*l ≤ (headT c f u v x-headDL f u v)/u := by
    apply (le_div_iff₀ hu).2
    have hid : m*l*u = l*headS f u := by dsimp [m,headS]; ring
    linarith only [low,hid]
  have fhi : (headT c f u v x-headDL f u v)/u ≤ m*h := by
    apply (div_le_iff₀ hu).2
    have hid : m*h*u = h*headS f u := by dsimp [m,headS]; ring
    linarith only [high,hid]
  change headA f x ∈ Icc (max (max (max 0 _) _) (m*l-H/u*Real.sqrt (e/6)))
    (min (min (min m _) _) (m*h+H/u*Real.sqrt (e/6))) ∧ _
  constructor
  · constructor
    · apply max_le
      · apply max_le
        · exact max_le (by linarith only [hrel,hp1]) (by nlinarith only [hrel,hTQ,bhi,low])
        · change m-4*(1-l)*headS f u ≤ headA f x
          nlinarith only [hrel',hTP,hDS,alo,low]
      · linarith only [(abs_le.mp sb).1,flo]
    · apply le_min
      · apply le_min
        · exact le_min (by linarith only [hrel',hp0]) (by nlinarith only [hrel,hTQ,blo,high])
        · change headA f x ≤ m-(1-h)*headS f u/4
          nlinarith only [hrel',hTP,hDS,ahi,high]
      · linarith only [(abs_le.mp sb).2,fhi]
  · exact ⟨max_le_max_right _ low, max_le_max_right _ high⟩

end Feedback.Head



