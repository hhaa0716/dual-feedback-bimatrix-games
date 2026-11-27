import ResourceAudit.GridTransitionEncoding

/-! The filter bank uses natural grid counts. Feedback denominators are
cleared once per round. Each branch computes its list of remainder winners
once and stores the resulting coordinates in a finite vector. -/
open scoped BigOperators
namespace Feedback.RationalGridState

variable {m n : ℕ}

abbrev Bank (c : Clock) (m : ℕ) := Fin c.K → Fin m → ℕ

/-- Materialize a finite function as a vector before returning its accessor. -/
private def tabulate {r : ℕ} {α : Type} (f : Fin r → α) : Fin r → α :=
  (Vector.ofFn f).get

private theorem tabulate_eq {r : ℕ} {α : Type} (f : Fin r → α) : tabulate f = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  simp

def initial (c : Clock) (m : ℕ) : Bank c m :=
  let D := ClockRational.gridDen c m
  fun _ i => if i.val = 0 then D else 0

def row (c : Clock) (b : Bank c m) (k : Fin c.K) (i : Fin m) : ℚ :=
  (b k i : ℚ) / ClockRational.gridDen c m

/-- Add stored integer masses at all scales before dividing by the grid. -/
def center (c : Clock) (anchor : Fin m → ℚ) (b : Bank c m) : Fin m → ℚ :=
  let D := ClockRational.gridDen c m
  let coeff : ℚ := 3 / (4 * (c.K : ℚ))
  tabulate fun i => anchor i / 4 + coeff * ((∑ k, b k i : ℕ) / (D : ℚ))

def feedbackDen (q : Fin m → ℚ) : ℕ := ∏ i, (q i).den

def feedbackNumer (q : Fin m → ℚ) (H : ℕ) (i : Fin m) : ℕ :=
  (q i).num.natAbs * (H / (q i).den)

private def branchStep (D Q P w : ℕ) (u v : Fin m → ℕ) : Fin m → ℕ :=
  let L := P*Q
  let N := tabulate fun j => GridTransitionEncoding.stepNumer D Q P w (u j) (v j)
  let win := GridIntegerSorting.selected D L N
  tabulate fun i => N i / L + if i ∈ win then 1 else 0

/-- Evaluate feedback conversion before iterating through the branches. -/
def update (c : Clock) (b : Bank c m) (q : Fin m → ℚ) : Bank c m :=
  let D := ClockRational.gridDen c m
  let P := ClockRational.stepCount c
  let Q := feedbackDen q
  let v := tabulate (feedbackNumer q Q)
  tabulate fun k => branchStep D Q P (ClockRational.rateNum c k) (b k) v

/-- Coordinatewise embedding into a physical bank. -/
def Rep (c : Clock) (b : Bank c m) (f : Fin c.K → Fin m → ℝ) : Prop :=
  ∀ k, RationalGateOutput.lit (row c b k) = f k

theorem row_cast (c : Clock) (b : Bank c m) (k : Fin c.K) (i : Fin m) :
    ((row c b k i : ℚ) : ℝ) = (b k i : ℝ) / c.D m := by
  simp only [row, Rat.cast_div, Rat.cast_natCast, ClockRational.gridDen_eq]

theorem feedbackDen_pos (q : Fin m → ℚ) : 0 < feedbackDen q :=
  Finset.prod_pos fun i _ => (q i).den_pos

theorem feedbackDen_bound {f : ℕ} (q : Fin m → ℚ) (h : ∀ i, (q i).den ≤ 2^f) :
    feedbackDen q ≤ 2^(f*m) := by
  calc
    _ ≤ ∏ _i : Fin m, 2^f := Finset.prod_le_prod' fun i _ => h i
    _ = _ := by simp [pow_mul]

theorem feedbackNumer_eq (q : Fin m → ℚ) (hq : ∀ i, 0 ≤ q i) (i : Fin m) :
    (q i : ℝ) = (feedbackNumer q (feedbackDen q) i : ℝ) / feedbackDen q := by
  have dvd : (q i).den ∣ feedbackDen q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have he : ((feedbackDen q / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (feedbackDen q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel dvd
  have hn : (0 : ℤ) ≤ (q i).num := Rat.num_nonneg.mpr (hq i)
  have hN : ((q i).num.natAbs : ℝ) = ((q i).num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg hn]
  have hd : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have hD : (feedbackDen q : ℝ) ≠ 0 := by exact_mod_cast (feedbackDen_pos q).ne'
  rw [Rat.cast_def, feedbackNumer, Nat.cast_mul, hN, div_eq_div_iff hd hD, mul_assoc, he]

theorem feedbackNumer_le (q : Fin m → ℚ) (hq : ∀ i, 0 ≤ q i) (i : Fin m) (hi : q i ≤ 1) :
    feedbackNumer q (feedbackDen q) i ≤ feedbackDen q := by
  have h : (q i : ℝ) ≤ 1 := by exact_mod_cast hi
  rw [feedbackNumer_eq q hq i] at h
  exact_mod_cast (div_le_one (Nat.cast_pos.mpr (feedbackDen_pos q) : (0:ℝ)<feedbackDen q)).mp h

theorem update_counts (c : Clock) (b : Bank c m) (q : Fin m → ℚ) (k : Fin c.K) (i : Fin m) :
    update c b q k i = GridTransitionEncoding.integerStep (c.D m) (feedbackDen q) c.T
      (ClockRational.rateNum c k) (b k) (feedbackNumer q (feedbackDen q)) i := by
  simp only [update, tabulate_eq, branchStep, GridTransitionEncoding.integerStep,
    GridIntegerSorting.count, ClockRational.gridDen_eq, ClockRational.stepCount_eq]

theorem center_rep (c : Clock) (anchor : Fin m → ℚ) (b : Bank c m)
    {f : Fin c.K → Fin m → ℝ} (h : Rep c b f) :
    RationalGateOutput.lit (center c anchor b) = anchoredRows (RationalGateOutput.lit anchor) f := by
  funext i
  have he (k : Fin c.K) : f k i = (b k i : ℝ) / c.D m := (congrFun (h k).symm i).trans (row_cast c b k i)
  simp only [RationalGateOutput.lit, center, tabulate_eq, Rat.cast_add, Rat.cast_div,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_natCast, Nat.cast_sum, ClockRational.gridDen_eq,
    anchoredRows, he, ← Finset.sum_div]

theorem update_rep (c : Clock) (b : Bank c m) (q : Fin m → ℚ)
    (hm : 0 < m) (hq : ∀ i, 0 ≤ q i) {f : Fin c.K → Fin m → ℝ} (h : Rep c b f) :
    Rep c (update c b q) (fun k => gridRow (c.D m)
      (mixRows (rate c.h k.val) (f k) (RationalGateOutput.lit q))) := by
  intro k
  funext i
  have hu (j : Fin m) : f k j = (b k j : ℝ) / c.D m :=
    (congrFun (h k).symm j).trans (row_cast c b k j)
  change ((row c (update c b q) k i : ℚ) : ℝ) =
    gridRow (c.D m) (mixRows (rate c.h k.val) (f k) (RationalGateOutput.lit q)) i
  rw [row_cast, update_counts, ((ClockRational.rate_encoding c).2 k).2.1]
  exact (GridTransitionEncoding.integerStep_eq (c.D_pos hm) (feedbackDen_pos q) c.T_pos
    (ClockRational.rateNum_le_T c k) hu (feedbackNumer_eq q hq) i).symm

section
variable [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℝ) (solve : FilterAlgorithm.Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ)

theorem initial_rep (hm : 0 < m) :
    Rep c (initial c m) (fun k => FilterAlgorithm.bank R C solve c s anchor 0 k.val) := by
  intro k
  funext i
  let j : Fin m := ⟨0,hm⟩
  change ((row c (initial c m) k i : ℚ) : ℝ) = AlgorithmExit.pureAt j i
  rw [row_cast]
  have hd : (c.D m : ℝ) ≠ 0 := by exact_mod_cast (c.D_pos hm).ne'
  by_cases he : i.val = 0
  · have h' : i = j := Fin.ext he
    simp only [initial, if_pos he, ClockRational.gridDen_eq, div_self hd, AlgorithmExit.pureAt, if_pos h']
  · have h' : i ≠ j := by intro h; exact he (congrArg Fin.val h)
    simp [initial, he, AlgorithmExit.pureAt, h']

theorem update_bank (hm : 0 < m) {t : ℕ} {b : Bank c m} {q : Fin m → ℚ}
    (h : Rep c b (fun k => FilterAlgorithm.bank R C solve c s anchor t k.val))
    (hq : ∀ i, 0 ≤ q i)
    (he : RationalGateOutput.lit q = feedbackRow s (solve s (FilterAlgorithm.center R C solve c s anchor t)).π) :
    Rep c (update c b q) (fun k => FilterAlgorithm.bank R C solve c s anchor (t+1) k.val) := by
  have ht := update_rep c b q hm hq h
  rw [he] at ht
  exact ht

end
#print axioms update_bank
end Feedback.RationalGridState

