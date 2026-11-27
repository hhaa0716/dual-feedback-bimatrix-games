import HostCost.HostCandidateSide

/-! A single scan materializes each pure column's exact weighted score.
The selected numerator is taken from the same vector used for the index
comparison, and every score has the same positive denominator. -/

namespace Feedback.HostCandidateCost
open HostEndpointCost ApproximateMeter ApproximatePrimitives AlgorithmExit ApproximateCandidates
open scoped BigOperators
variable {m n : ℕ}

def transpose (M : Fin m → Fin n → ℤ) := fun j i => M i j

def pure (j : Fin n) : Strategy n :=
  ⟨Vector.ofFn (fun k => if k=j then 1 else 0), 1⟩

theorem pure_decode (j : Fin n) : decode (pure j) = pureAt (F := ℚ) j := by
  funext k
  by_cases hk : k=j <;> simp [decode,pure,pureAt,rat,hk]

theorem pure_valid (j : Fin n) : Valid (pure j) := by
  refine ⟨show (0:ℤ)<1 by decide, fun i => ?_, ?_⟩
  · by_cases h : i=j <;> simp [pure,h]
  · simp [pure]

def scoreNum [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ)
    (p d : ℤ) (x : Strategy m) (y : Strategy n) : Charged ℤ :=
  let a := side R x y
  let b := side (transpose C) y x
  let c := op .sub d p
  let leq := op .le a.value.gap b.value.gap
  let ordered := if leq.value=1 then (b.value.gap,a.value.gap) else (a.value.gap,b.value.gap)
  let w := linear c.value ordered.1 p ordered.2
  ⟨w.value,a.ticks+b.ticks+c.ticks+leq.ticks+w.ticks⟩

private theorem weighted_value (p d a b D : ℤ) (hd : 0 < d) (hD : 0 < D) :
    rat ((d-p)*max a b+p*min a b) (d*D) =
      (1-rat p d)*max (rat a D) (rat b D) + rat p d * min (rat a D) (rat b D) := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hD' : (0:ℚ) < D := by exact_mod_cast hD
  have order (u v : ℤ) (h : u ≤ v) : rat u D ≤ rat v D :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hD'.le
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, max_eq_right (order _ _ h), min_eq_left (order _ _ h)]
    simp only [rat, Int.cast_add,Int.cast_sub,Int.cast_mul]
    field_simp
  · rw [max_eq_left h, min_eq_right h, max_eq_left (order _ _ h), min_eq_right (order _ _ h)]
    simp only [rat, Int.cast_add,Int.cast_sub,Int.cast_mul]
    field_simp

theorem scoreNum_value [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ) (H p d : ℤ)
    (x : Strategy m) (y : Strategy n) (hH : 0 < H) (hd : 0 < d) (hx : Valid x) (hy : Valid y) :
    rat (scoreNum R C p d x y).value (d*(H*x.den*y.den)) =
    score (rat p d) (table R H) (table C H) (decode x) (decode y) := by
  let a := (side R x y).value.gap
  let b := (side (transpose C) y x).value.gap
  have ha := side_value R H x y hH hx.den_pos hy.den_pos
  have hb := side_value (transpose C) H y x hH hy.den_pos hx.den_pos
  rw [show H*y.den*x.den=H*x.den*y.den by ring] at hb
  change rat b (H*x.den*y.den) = dev (swap (table C H)) (decode y) (decode x)
    (bestIndex (swap (table C H)) (decode x)) at hb
  have hv : (scoreNum R C p d x y).value = (d-p)*max a b+p*min a b := by
    change (linear (d-p) _ p _).value = _
    by_cases hab : a ≤ b
    · simp only [linear_value, op_value, eval, show (side R x y).value.gap = a from rfl,
        show (side (transpose C) y x).value.gap = b from rfl, hab, if_true, max_eq_right hab, min_eq_left hab]
    · simp only [linear_value, op_value, eval, show (side R x y).value.gap = a from rfl,
        show (side (transpose C) y x).value.gap = b from rfl, hab, if_false, zero_ne_one,
        max_eq_left (le_of_not_ge hab), min_eq_right (le_of_not_ge hab)]
  rw [hv, weighted_value p d a b _ hd (mul_pos (mul_pos hH hx.den_pos) hy.den_pos),
    score, ← ha, ← hb]

def scoreCost (m n B : ℕ) :=
  sideCost m n B + sideCost n m B + 5*(4*B+2)^2

theorem scoreNum_resources [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ)
    (H p d : ℤ) (x : Strategy m) (y : Strategy n) (B : ℕ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H)
    (hH : 0 < H) (hp : 0 ≤ p) (hpd : p ≤ d) (hx : Valid x) (hy : Valid y)
    (bH : H ≤ (2:ℤ)^B) (bd : d ≤ (2:ℤ)^B) (bx : x.den ≤ (2:ℤ)^B) (by' : y.den ≤ (2:ℤ)^B) :
    (scoreNum R C p d x y).ticks ≤ scoreCost m n B ∧
    (scoreNum R C p d x y).value ∈ Set.Icc 0 (d*(H*x.den*y.den)) := by
  let a := (side R x y).value.gap
  let b := (side (transpose C) y x).value.gap
  let D := H*x.den*y.den
  let order := if (op .le a b).value=1 then (b,a) else (a,b)
  have h1 := side_ticks R H x y B hR hH hx hy bH bx by'
  have h2 := side_ticks (transpose C) H y x B (fun j i => hC i j) hH hy hx bH by' bx
  have ha : 0 ≤ a ∧ a ≤ D := side_gap_bounds R H x y hR hx hy
  have hb : 0 ≤ b ∧ b ≤ D := by
    simpa only [mul_right_comm H y.den x.den] using
      side_gap_bounds (transpose C) H y x (fun j i => hC i j) hy hx
  have Dbound : D ≤ (2:ℤ)^(3*B) := by
    apply (mul_le_mul (mul_le_mul bH bx hx.den_pos.le (by positivity)) by' hy.den_pos.le
      (by positivity)).trans_eq
    rw [← pow_add, ← pow_add]; congr 1; omega
  have convert {u : ℤ} (hu : 0 ≤ u ∧ u ≤ D) : |u| ≤ (2:ℤ)^(3*B) := by
    rw [abs_of_nonneg hu.1]; exact hu.2.trans Dbound
  have ho : (0 ≤ order.1 ∧ order.1 ≤ D) ∧ (0 ≤ order.2 ∧ order.2 ≤ D) := by
    dsimp only [order]; split <;> simp only <;> tauto
  have hcomp : 0 ≤ d-p := sub_nonneg.mpr hpd
  have d0 := hp.trans hpd
  have hc : |d-p| ≤ (2:ℤ)^B := by rw [abs_of_nonneg hcomp]; exact (sub_le_self _ hp).trans bd
  have bp : |p| ≤ (2:ℤ)^B := by rw [abs_of_nonneg hp]; exact hpd.trans bd
  have ww {i : ℕ} (hi : i ≤ 4*B) : (2:ℤ)^i ≤ 2^(4*B) := pow_le_pow_right₀ (by decide) hi
  have hsub := costBound_of_abs .sub d p (4*B) (by rw [abs_of_nonneg d0]; exact bd.trans (ww (by omega)))
    (bp.trans (ww (by omega)))
  have ht := costBound_of_abs .le a b (4*B) ((convert ha).trans (ww (by omega)))
    ((convert hb).trans (ww (by omega)))
  have hw := linear_ticks hc bp (convert ho.1) (convert ho.2)
  rw [show B+3*B=4*B by omega] at hw
  refine ⟨?_, add_nonneg (mul_nonneg hcomp ho.1.1) (mul_nonneg hp ho.2.1), ?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) hsub) ht) hw).trans_eq
      (by dsimp only [scoreCost]; ring)
  · change (d-p)*order.1+p*order.2 ≤ d*D
    calc
      _ ≤ (d-p)*D+p*D := add_le_add (mul_le_mul_of_nonneg_left ho.1.2 hcomp)
        (mul_le_mul_of_nonneg_left ho.2.2 hp)
      _ = _ := by ring

structure PureResult (n : ℕ) where
  index : Fin n
  num : ℤ
  den : ℤ

def pureScan [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ) (H p d : ℤ)
    (x : Strategy m) : Charged (PureResult n) :=
  let nums := vector (fun j : Fin n => scoreNum R C p d x (pure j))
  let win := ApproximateMinCost.run nums.value
  let den0 := op .mul H x.den
  let den := op .mul d den0.value
  ⟨⟨win.1, nums.value[win.1], den.value⟩, nums.ticks+win.2+den0.ticks+den.ticks⟩

theorem pureScan_correct [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ) (H p d : ℤ)
    (x : Strategy m) (hH : 0 < H) (hd : 0 < d) (hx : Valid x) :
    let z := (pureScan R C H p d x).value
    let j := pureMinimum (rat p d) (table R H) (table C H) (decode x)
    z.index = j ∧ 0 < z.den ∧ rat z.num z.den =
      score (rat p d) (table R H) (table C H) (decode x) (pureAt j) := by
  let nums := vector (fun j : Fin n => scoreNum R C p d x (pure j))
  let D := d*(H*x.den)
  let f (j : Fin n) := score (rat p d) (table R H) (table C H) (decode x) (pureAt j)
  have hD : 0 < D := mul_pos hd (mul_pos hH hx.den_pos)
  have hv (j : Fin n) : rat nums.value[j] D = f j := by
    rw [show nums.value[j] = _ from vector_value _ _]
    simpa only [pure_decode, show (pure j).den = 1 from rfl, mul_one] using
      scoreNum_value R C H p d x (pure j) hH hd hx (pure_valid _)
  have hj : (ApproximateMinCost.run nums.value).1 = maximumIndex (fun i => -f i) := by
    apply minimum_eq_maximum
    intro i j
    rw [neg_le_neg_iff, ← hv i, ← hv j]
    change nums.value[i] ≤ nums.value[j] ↔ (_ : ℚ)/D ≤ (_ : ℚ)/D
    rw [div_le_div_iff_of_pos_right (show (0:ℚ) < D by exact_mod_cast hD)]
    norm_cast
  refine ⟨hj,hD,?_⟩
  change rat nums.value[(ApproximateMinCost.run nums.value).1] D = f _
  rw [hv, hj]
  rfl

def pureCost (m n B : ℕ) := n*scoreCost m n B+(3*n+2)*(4*B+n+2)^2

theorem pureScan_resources [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℤ)
    (H p d : ℤ) (x : Strategy m) (B : ℕ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H)
    (hH : 0 < H) (hp : 0 ≤ p) (hpd : p ≤ d) (hd : 0 < d) (hx : Valid x)
    (bH : H ≤ (2:ℤ)^B) (bd : d ≤ (2:ℤ)^B) (bx : x.den ≤ (2:ℤ)^B) :
    let z := pureScan R C H p d x
    z.ticks ≤ pureCost m n B ∧ 0 ≤ z.value.num ∧ z.value.num ≤ z.value.den ∧
      0 < z.value.den ∧ z.value.den ≤ (2:ℤ)^(3*B) := by
  let nums := vector (fun j : Fin n => scoreNum R C p d x (pure j))
  let D := d*(H*x.den)
  have hD : 0 < D := mul_pos hd (mul_pos hH hx.den_pos)
  have bD : D ≤ (2:ℤ)^(3*B) := by
    apply (mul_le_mul bd (mul_le_mul bH bx hx.den_pos.le (by positivity))
      (mul_pos hH hx.den_pos).le (by positivity)).trans_eq
    rw [← pow_add,← pow_add]; congr 1; omega
  have hpure j := scoreNum_resources R C H p d x (pure j) B hR hC hH hp hpd hx (pure_valid j)
    bH bd bx (show (1:ℤ) ≤ 2^B from one_le_pow₀ (by decide))
  have he (i : Fin n) : 0 ≤ nums.value[i] ∧ nums.value[i] ≤ D := by
    rw [show nums.value[i] = _ from vector_value _ _]
    simpa only [Set.mem_Icc, show (pure i).den=1 from rfl, mul_one, D] using (hpure i).2
  let W := 4*B+n
  have widen {a : ℕ} (h : a ≤ W) : (2:ℤ)^a ≤ 2^W := pow_le_pow_right₀ (by decide) h
  have hnums := vector_ticks_le (fun j => scoreNum R C p d x (pure j)) (scoreCost m n B)
    (fun i => (hpure i).1)
  have hidx := ApproximateMinCost.ticks_bound nums.value W (fun j => by
    have hh : |nums.value[j]| ≤ (2:ℤ)^W := by
      rw [abs_of_nonneg (he j).1]; exact ((he j).2.trans bD).trans (widen (by dsimp [W]; omega))
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh) (n.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (show n ≤ W by dsimp [W]; omega)))
  have coef (v : ℤ) (h : 0 < v) (b : v ≤ (2:ℤ)^B) : |v| ≤ (2:ℤ)^W := by
    rw [abs_of_pos h]; exact b.trans (widen (by dsimp [W]; omega))
  have hz := costBound_of_abs .mul H x.den W (coef _ hH bH) (coef _ hx.den_pos bx)
  have hzz := costBound_of_abs .mul d (H*x.den) W (coef _ hd bd) (by
    rw [abs_of_pos (mul_pos hH hx.den_pos)]
    apply (mul_le_mul bH bx hx.den_pos.le (by positivity)).trans
    rw [← pow_add]
    exact widen (by dsimp [W]; omega))
  let j := (ApproximateMinCost.run nums.value).1
  exact ⟨(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnums hidx) hz) hzz).trans_eq
    (by dsimp only [W,pureCost]; ring), (he j).1,(he j).2,hD,bD⟩

#print axioms pureScan_correct
#print axioms pureScan_resources

end Feedback.HostCandidateCost
