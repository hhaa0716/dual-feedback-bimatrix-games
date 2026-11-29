import Feedback.FutureColumn
import Feedback.Realized

/-! Physical-time separation on a full failed matrix run, with a measurable
best-response selector for the continuous column payoff. -/
open MeasureTheory Set
noncomputable section
namespace Feedback.MatrixRun

variable (c : Clock)

/-- The last endpoint of the horizon uses the last executed round. -/
def physicalIndex (t : ℝ) : ℕ := min ⌊t / c.h⌋₊ (c.T-1)

def cellFraction (t : ℝ) : ℝ := t / c.h - physicalIndex c t

theorem physicalIndex_lt (t : ℝ) : physicalIndex c t < c.T :=
  (min_le_right _ _).trans_lt (by have := c.T_pos; omega)

theorem physicalIndex_measurable : Measurable (physicalIndex c) :=
  (measurable_of_countable (fun i : ℕ => min i (c.T-1))).comp
    ((measurable_id.div_const c.h).nat_floor)

theorem cellFraction_measurable : Measurable (cellFraction c) :=
  (measurable_id.div_const c.h).sub
    ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp (physicalIndex_measurable c))

theorem cellFraction_mem {t : ℝ} (ht : t ∈ Icc 0 c.S) :
    cellFraction c t ∈ Icc 0 1 := by
  have hx := div_nonneg ht.1 c.h_pos.le
  have hscale : (c.T:ℝ)*c.h = c.S := by
    unfold Clock.h
    field_simp [(Nat.cast_pos (α := ℝ)).mpr c.T_pos |>.ne']
  have hupper : t / c.h ≤ c.T := (div_le_iff₀ c.h_pos).mpr (hscale ▸ ht.2)
  have hcast : ((c.T-1:ℕ):ℝ) = c.T-1 := by
    rw [Nat.cast_sub (by have := c.T_pos; omega), Nat.cast_one]
  constructor
  · apply sub_nonneg.mpr
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx)
  · unfold cellFraction physicalIndex
    by_cases h : ⌊t / c.h⌋₊ ≤ c.T-1
    · rw [min_eq_left h]
      linarith only [Nat.lt_floor_add_one (t / c.h)]
    · rw [min_eq_right (le_of_not_ge h), hcast]
      linarith

theorem physical_time_eq (t : ℝ) :
    (((physicalIndex c t : ℕ):ℝ) + cellFraction c t)*c.h = t := by
  simp [cellFraction, c.h_pos.ne']

theorem physicalIndex_warm_iff {t : ℝ} (ht : t ∈ Icc 0 c.S) :
    physicalIndex c t < window c.h (c.H-1) ↔ t < c.h*(window c.h (c.H-1):ℝ) := by
  have hp := c.warm_within_horizon
  have hnot : ¬c.T-1 < window c.h (c.H-1) := by omega
  rw [physicalIndex, min_lt_iff, or_iff_left hnot, Nat.floor_lt (div_nonneg ht.1 c.h_pos.le),
    div_lt_iff₀ c.h_pos, mul_comm]

variable {m n : ℕ} {s value : ℝ}
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def physicalCenter (t : ℝ) : Fin m → ℝ :=
  continuousCenter c z (physicalIndex c t) (cellFraction c t)

set_option maxHeartbeats 3000000 in
theorem physicalCenter_measurable (i : Fin m) :
    Measurable (fun t => physicalCenter c z t i) := by
  have hf : Measurable (fun p : ℕ × ℝ => continuousCenter c z p.1 p.2 i) := by
    apply measurable_from_prod_countable_right
    intro u
    change Measurable (fun θ => continuousCenter c z u θ i)
    have hb (k : Fin c.K) : Continuous (fun θ => continuousBranch c z k.val u θ i) := by
      let x := expNodes (rate c.h k.val) (z.branch k.val 0) (fun u => feedbackRow s (z.firstDual u)) u i
      let q := feedbackRow s (z.firstDual u) i
      let w (θ : ℝ) := (1 - Real.exp (-(θ * rate c.h k.val)))
      have hw : Continuous w := continuous_const.sub
        (Real.continuous_exp.comp (continuous_id.mul_const _).neg)
      change Continuous (fun θ => (1-w θ)*x+w θ*q)
      exact ((continuous_const.sub hw).mul_const x).add (hw.mul_const q)
    have hsum : Continuous (fun θ : ℝ => ∑ k : Fin c.K, continuousBranch c z k.val u θ i) :=
      continuous_finsetSum Finset.univ (fun k _ => hb k)
    change Measurable (fun θ : ℝ => z.anchor i / 4 + (3/(4*(c.K:ℝ))) *
      ∑ k : Fin c.K, continuousBranch c z k.val u θ i)
    exact (continuous_const.add (hsum.const_mul (3/(4*(c.K:ℝ))))).measurable
  change Measurable ((fun p : ℕ × ℝ => continuousCenter c z p.1 p.2 i) ∘
    (fun t : ℝ => (physicalIndex c t, cellFraction c t)))
  exact hf.comp ((physicalIndex_measurable c).prodMk (cellFraction_measurable c))

theorem physicalBase_measurable (A : Fin m → Fin n → ℝ) (j : Fin n) :
    Measurable (fun t => WeightedTest.base A (physicalCenter c z t) j) := by
  unfold WeightedTest.base rowPay
  exact Finset.measurable_sum Finset.univ
    (fun i _ => (physicalCenter_measurable c z i).mul_const (A i j))

/-- The actual center payoff at physical time is the anchored average of
the causal responses to that same sequence of first-LP feedback rows. -/
theorem physicalCenter_convolution (hs : 0 < s) (hs' : s ≤ 1/2)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (t : ℝ) (ht : t ∈ Icc 0 c.S) :
    rowPay (physicalCenter c z t) a =
      rowPay z.anchor a / 4 + 3/(4*(c.K:ℝ)) * ∑ k : Fin c.K,
        filterConvolution ((1/64:ℝ)^k.val) (rowPay (z.branch k.val 0) a)
          (cellSignal c.h (fun u => rowPay (feedbackRow s (z.firstDual u)) a)) t := by
  unfold physicalCenter continuousCenter
  rw [rowPay_anchor]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  simpa only [physical_time_eq] using continuousBranch_convolution c z hs hs' k.val
    (physicalIndex c t) (cellFraction c t) (cellFraction_mem c ht).1 (cellFraction_mem c ht).2 a ha

private theorem physicalTop_measurable [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ) :
    Measurable (fun t => WeightedTest.top (WeightedTest.base A (physicalCenter c z t))) := by
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
    (fun j _ => physicalBase_measurable c z A j)
  convert h using 1
  funext t
  exact (Finset.sup'_apply Finset.univ_nonempty (fun j t => WeightedTest.base A
    (physicalCenter c z t) j) t).symm

variable [Nonempty (Fin n)]

def physicalScore (t : ℝ) (j : Fin n) : ℝ :=
  continuousSeparationScore c z (physicalIndex c t) (cellFraction c t) j

theorem physicalScore_measurable (j : Fin n) :
    Measurable (fun t => physicalScore c z t j) := by
  have hq := (measurable_of_countable (fun u : ℕ =>
    rowPay (feedbackRow s (z.firstDual u)) (fun i => z.R i j))).comp
      (physicalIndex_measurable c)
  change Measurable (fun t => payoffScale s *
    (rowPay (feedbackRow s (z.firstDual (physicalIndex c t))) (fun i => z.R i j)
    - WeightedTest.base z.R (physicalCenter c z t) j + heldSlope c z t *
      (WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t))
      - WeightedTest.base z.C (physicalCenter c z t) j)) - _)
  have hgap := (physicalTop_measurable c z z.C).sub (physicalBase_measurable c z z.C j)
  have hmain := (hq.sub (physicalBase_measurable c z z.R j)).add ((heldSlope_measurable c z).mul hgap)
  exact (hmain.const_mul _).sub_const _

theorem physicalScore_abs_le (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (t : ℝ) (ht : t ∈ Icc 0 c.S) (j : Fin n) : |physicalScore c z t j| ≤ 20 := by
  let u := physicalIndex c t
  let x := physicalCenter c z t
  let a := heldSlope c z t
  let q := rowPay (feedbackRow s (z.firstDual u)) (fun i => z.R i j)
  let y := rowPay z.anchor (fun i => z.R i j)
  let d := WeightedTest.gap z.C x j
  have hx : isRowMix x := rowMix_anchor c.K_pos z.anchorMix
    (fun k => z.continuousBranch_mix c (by linarith) (by linarith) k.val k.isLt u
      (cellFraction_mem c ht).1)
  have hq : 0 ≤ q ∧ q ≤ 1 := rowPay_bounds _ _ (feedbackRow_mix s _ (by linarith) (by linarith))
    (fun i => z.Runit i j)
  have hy : 0 ≤ y ∧ y ≤ 1 := rowPay_bounds _ _ z.anchorMix (fun i => z.Runit i j)
  have hr := rowPay_bounds x _ hx (fun i => z.Runit i j)
  change 0 ≤ WeightedTest.base z.R x j ∧ WeightedTest.base z.R x j ≤ 1 at hr
  have hc (k : Fin n) : 0 ≤ WeightedTest.base z.C x k ∧ WeightedTest.base z.C x k ≤ 1 :=
    rowPay_bounds x _ hx (fun i => z.Cunit i k)
  have hd : 0 ≤ d ∧ d ≤ 1 := by
    obtain ⟨k,hk⟩ := WeightedTest.top_attained (WeightedTest.base z.C x)
    exact ⟨sub_nonneg.mpr (WeightedTest.le_top _ _), by
      dsimp only [d, WeightedTest.gap]; rw [hk]; linarith [(hc k).2,(hc j).1]⟩
  have ha := heldSlope_range c z hs hs' t
  have had : 0 ≤ a*d ∧ a*d ≤ 4 :=
    ⟨mul_nonneg ha.1 hd.1, (mul_le_of_le_one_right ha.1 hd.2).trans ha.2⟩
  have hk := payoffScale_bounds hs hs'
  have hkY : 0 ≤ payoffScale s*y ∧ payoffScale s*y ≤ 1 :=
    ⟨mul_nonneg hk.1.le hy.1, (mul_le_of_le_one_right hk.1.le hy.2).trans hk.2⟩
  have hmax : max (1/5) (payoffScale s*y) ≤ 1 := max_le (by norm_num) hkY.2
  have hlo : -1 ≤ q - WeightedTest.base z.R x j + a*d := by linarith only [hq.1,hr.2,had.1]
  have hhi : q - WeightedTest.base z.R x j + a*d ≤ 5 := by linarith only [hq.2,hr.1,had.2]
  change |payoffScale s*(q-WeightedTest.base z.R x j+a*d) -
    (max (1/5) (payoffScale s*y) - payoffScale s*y)/4| ≤ 20
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hlo hk.1.le,
    mul_le_mul_of_nonneg_left hhi hk.1.le, hmax, le_max_right (1/5) (payoffScale s*y),
    hkY.1, hk.2]

theorem physical_separation (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (t : ℝ) (ht : t ∈ Icc 0 c.S) (j : Fin n) :
    separationThreshold c z (physicalIndex c t) ≤ physicalScore c z t j :=
  paper_continuous_best_separation c z hm le_rfl hs hs' hv (physicalIndex c t)
    (physicalIndex_lt c t) (cellFraction c t) (cellFraction_mem c ht).1 (cellFraction_mem c ht).2 j

/-- Choose the least maximizing column of the continuous center. Measurability
is proved from the finite payoff tests, including ties. -/
theorem exists_measurable_best_column :
    ∃ pick : ℝ → Fin n, Measurable pick ∧ ∀ t,
      WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
      WeightedTest.base z.C (physicalCenter c z t) (pick t) := by
  classical
  let toCol (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else Classical.choice inferInstance
  have inv (j : Fin n) : toCol j.val = j := by simp [toCol, j.isLt]
  let p (t : ℝ) (u : ℕ) := WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
      WeightedTest.base z.C (physicalCenter c z t) (toCol u)
  have ex (t : ℝ) : ∃ i, p t i := by
    obtain ⟨j,hj⟩ := WeightedTest.top_attained (WeightedTest.base z.C (physicalCenter c z t))
    exact ⟨j.val, by simpa [p, inv] using hj⟩
  have hm (i : ℕ) : MeasurableSet {t | p t i} := measurableSet_eq_fun
    (physicalTop_measurable c z z.C) (physicalBase_measurable c z z.C (toCol i))
  exact ⟨fun t => toCol (Nat.find (ex t)), (measurable_of_countable toCol).comp
    (measurable_find ex hm), fun t => Nat.find_spec (ex t)⟩

end Feedback.MatrixRun
