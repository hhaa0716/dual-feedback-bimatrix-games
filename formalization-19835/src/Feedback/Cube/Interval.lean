import Feedback.Cube.Radical
import Mathlib.Tactic

/-! Outward rounding of signed intervals at scale 2^40, as used by the
three-dimensional fixed-point certificate. All endpoint operations use
unbounded integers. -/

namespace Feedback.Cube

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace Interval

def scale : ℤ := 1099511627776

noncomputable def value (a : ℤ) : ℝ := (a : ℝ) / (scale : ℝ)

def Contains (a : Interval) (x : ℝ) : Prop := value a.lo ≤ x ∧ x ≤ value a.hi

def literal (a b : ℤ) : Interval :=
  ⟨(a * scale) / b, -((-(a * scale)) / b)⟩

def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def sub (a b : Interval) : Interval := add a (neg b)
def minimum (a b : Interval) : Interval := ⟨min a.lo b.lo, min a.hi b.hi⟩
def maximum (a b : Interval) : Interval := ⟨max a.lo b.lo, max a.hi b.hi⟩
def positive (a : Interval) : Interval := maximum ⟨0, 0⟩ a
def hull (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Enclose a single product between exact grid points. -/
def cornerProduct (a b : ℤ) : Interval :=
  ⟨(a * b) / scale, -((-(a * b)) / scale)⟩

/-- Enclose outputs at the four pairs of endpoints. -/
def corners (f : ℤ → ℤ → Interval) (a b : Interval) : Interval :=
  hull (hull (f a.lo b.lo) (f a.lo b.hi)) (hull (f a.hi b.lo) (f a.hi b.hi))

def mul := corners cornerProduct
def div := corners literal

/-- Exact branchwise interval extension of a square including sign changes. -/
def square (a : Interval) : Interval :=
  let p := cornerProduct a.lo a.lo
  let q := cornerProduct a.hi a.hi
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min p.lo q.lo, max p.hi q.hi⟩

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
private theorem scale_int_pos : (0 : ℤ) < scale := by decide

theorem value_mono : Monotone value := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

@[simp] theorem value_zero : value 0 = 0 := by simp [value]
@[simp] theorem value_neg (a : ℤ) : value (-a) = -value a := by simp [value, neg_div]
@[simp] theorem value_add (a b : ℤ) : value (a+b) = value a + value b := by
  simp [value, add_div]
@[simp] theorem value_min (a b : ℤ) : value (min a b) = min (value a) (value b) :=
  value_mono.map_min
@[simp] theorem value_max (a b : ℤ) : value (max a b) = max (value a) (value b) :=
  value_mono.map_max

private theorem down_le (a b : ℤ) (hb : 0 < b) : ((a/b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem le_up (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ ((-((-a)/b) : ℤ) : ℝ) := by
  have h := down_le (-a) b hb
  rw [Int.cast_neg, neg_div] at h
  rw [Int.cast_neg]
  linarith

private theorem rounded_sound (a b : ℤ) (hb : 0 < b) :
    Contains ⟨a / b, -((-a) / b)⟩ (((a : ℝ) / b) / (scale : ℝ)) := by
  exact ⟨div_le_div_of_nonneg_right (down_le a b hb) scale_pos.le,
    div_le_div_of_nonneg_right (le_up a b hb) scale_pos.le⟩

theorem literal_sound (a b : ℤ) (hb : 0 < b) :
    (literal a b).Contains ((a : ℝ) / b) := by
  have h := rounded_sound (a*scale) b hb
  have he : ((↑(a*scale : ℤ) : ℝ) / b) / (scale : ℝ) = (a : ℝ) / b := by
    push_cast
    field_simp [scale_pos.ne']
  rw [he] at h
  exact h

theorem cornerProduct_sound (a b : ℤ) :
    (cornerProduct a b).Contains (value a * value b) := by
  have h := rounded_sound (a*b) scale scale_int_pos
  have he : ((↑(a*b : ℤ) : ℝ) / (scale : ℝ)) / (scale : ℝ) = value a * value b := by
    simp only [value, Int.cast_mul]
    ring
  rw [he] at h
  exact h

theorem add_sound {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (add a b).Contains (x+y) := by
  simpa only [Contains, add, value_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem neg_sound {a : Interval} {x : ℝ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  simpa only [Contains, neg, value_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem sub_sound {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (sub a b).Contains (x-y) := by
  simpa [sub, sub_eq_add_neg] using add_sound hx (neg_sound hy)

theorem minimum_sound {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (minimum a b).Contains (min x y) := by
  simpa only [Contains, minimum, value_min] using And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2)

theorem maximum_sound {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (maximum a b).Contains (max x y) := by
  simpa only [Contains, maximum, value_max] using And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2)

theorem positive_sound {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.positive.Contains (max 0 x) :=
  maximum_sound (by simp [Contains]) hx

theorem hull_left {a : Interval} (b : Interval) {x : ℝ} (hx : a.Contains x) :
    (hull a b).Contains x := by
  simpa only [Contains, hull, value_min, value_max] using
    And.intro (min_le_of_left_le hx.1) (le_max_of_le_left hx.2)

theorem hull_right (a : Interval) {b : Interval} {x : ℝ} (hx : b.Contains x) :
    (hull a b).Contains x := by
  simpa only [Contains, hull, value_min, value_max] using
    And.intro (min_le_of_right_le hx.1) (le_max_of_le_right hx.2)

/-- An unordered bracket; useful for multiplication with a signed factor. -/
private def between (x y t : ℝ) : Prop := (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x)

private theorem contains_between {a : Interval} {x y t : ℝ} (hx : a.Contains x) (hy : a.Contains y)
    (ht : between x y t) : a.Contains t := by
  rcases ht with ht | ht
  · exact ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  · exact ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩

private theorem between_mul {x y t : ℝ} (ht : between x y t) (c : ℝ) :
    between (x*c) (y*c) (t*c) := by
  rcases le_total 0 c with hc | hc <;> rcases ht with h | h
  · exact Or.inl ⟨mul_le_mul_of_nonneg_right h.1 hc, mul_le_mul_of_nonneg_right h.2 hc⟩
  · exact Or.inr ⟨mul_le_mul_of_nonneg_right h.1 hc, mul_le_mul_of_nonneg_right h.2 hc⟩
  · exact Or.inr ⟨mul_le_mul_of_nonpos_right h.2 hc, mul_le_mul_of_nonpos_right h.1 hc⟩
  · exact Or.inl ⟨mul_le_mul_of_nonpos_right h.2 hc, mul_le_mul_of_nonpos_right h.1 hc⟩

private theorem product_four {c : Interval} {al ah bl bh t s : ℝ}
    (hll : c.Contains (al*bl)) (hlh : c.Contains (al*bh))
    (hhl : c.Contains (ah*bl)) (hhh : c.Contains (ah*bh))
    (ht : between al ah t) (hs : between bl bh s) : c.Contains (t*s) := by
  apply contains_between (contains_between hll hhl (between_mul ht bl))
    (contains_between hlh hhh (between_mul ht bh))
  simpa only [mul_comm t] using between_mul hs t

theorem mul_sound {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x*y) :=
  product_four (hull_left _ (hull_left _ (cornerProduct_sound _ _)))
    (hull_left _ (hull_right _ (cornerProduct_sound _ _)))
    (hull_right _ (hull_left _ (cornerProduct_sound _ _)))
    (hull_right _ (hull_right _ (cornerProduct_sound _ _)))
    (Or.inl hx) (Or.inl hy)

private theorem quotient_corner (a b : ℤ) (hb : 0 < b) :
    (literal a b).Contains (value a * (value b)⁻¹) := by
  convert literal_sound a b hb using 1
  simp only [value]
  field_simp [scale_pos.ne']

theorem div_sound {a b : Interval} {x y : ℝ} (hb : 0 < b.lo)
    (hx : a.Contains x) (hy : b.Contains y) : (div a b).Contains (x/y) := by
  have hbl : 0 < value b.lo := div_pos (by exact_mod_cast hb) scale_pos
  have hbh : 0 < value b.hi := hbl.trans_le (hy.1.trans hy.2)
  have hhi : 0 < b.hi := by
    by_contra! h
    exact (not_lt_of_ge (value_mono h)) (by simpa using hbh)
  have hs : between (value b.lo)⁻¹ (value b.hi)⁻¹ y⁻¹ :=
    Or.inr ⟨inv_anti₀ (hbl.trans_le hy.1) hy.2, inv_anti₀ hbl hy.1⟩
  rw [div_eq_mul_inv]
  exact product_four
    (hull_left _ (hull_left _ (quotient_corner _ _ hb)))
    (hull_left _ (hull_right _ (quotient_corner _ _ hhi)))
    (hull_right _ (hull_left _ (quotient_corner _ _ hb)))
    (hull_right _ (hull_right _ (quotient_corner _ _ hhi)))
    (Or.inl hx) hs

theorem square_sound {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.square.Contains (x^2) := by
  have hl := cornerProduct_sound a.lo a.lo
  have hh := cornerProduct_sound a.hi a.hi
  have upper : x^2 ≤ max (value (cornerProduct a.lo a.lo).hi) (value (cornerProduct a.hi a.hi).hi) := by
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right ((sq_le_sq' (by linarith [hx.2]) hx.2).trans (by simpa [pow_two] using hh.2))
    · exact le_max_of_le_left ((sq_le_sq' (by linarith [hx.1]) (by linarith [hx.1]) (b := -value a.lo)).trans (by simpa [pow_two] using hl.2))
  refine ⟨?_, by simpa only [square, value_max] using upper⟩
  simp only [square]
  split_ifs with h
  · simpa only [value_zero] using sq_nonneg x
  · push Not at h
    rcases lt_or_ge a.lo 0 with ha | ha
    · have hb : a.hi < 0 := h ha.le
      have hr : value a.hi ≤ 0 := by simpa using value_mono hb.le
      apply (value_mono (min_le_right _ _)).trans
      exact hh.1.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.2] : 0 ≤ -x-value a.hi)])
    · have hr : 0 ≤ value a.lo := by simpa using value_mono ha
      apply (value_mono (min_le_left _ _)).trans
      exact hl.1.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [hx.1] : 0 ≤ x+value a.lo)])

def sqrt (a : Interval) : Interval := ⟨Radical.rootDown a.lo, Radical.rootUp a.hi⟩

theorem sqrt_sound {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.sqrt.Contains (Real.sqrt x) := by
  have hs : (scale : ℝ) = 2^40 := by norm_num [scale]
  have hl : value (Radical.rootDown a.lo) ≤ Real.sqrt (value a.lo) := by
    simpa only [value, hs] using Radical.rootDown_le a.lo
  have hh : Real.sqrt (value a.hi) ≤ value (Radical.rootUp a.hi) := by
    simpa only [value, hs] using Radical.le_rootUp a.hi
  exact ⟨hl.trans (Real.sqrt_le_sqrt hx.1), (Real.sqrt_le_sqrt hx.2).trans hh⟩

end Interval
end Feedback.Cube

