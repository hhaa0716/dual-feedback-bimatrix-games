import HostCost.HostEndpointCost
import Feedback.ApproximateCandidates
import Feedback.ApproximateMinCost
import Mathlib.Data.List.FinRange

/-! One player's best response and deviation, computed on shared integer
denominators. Ties agree with the rational algorithm's first maximizing
index. Both quantities are obtained from the same payoff array. -/

namespace Feedback.HostCandidateCost
open HostEndpointCost ApproximateMeter ApproximatePrimitives AlgorithmExit ApproximateCandidates
open scoped BigOperators

variable {m n : ℕ}

def decode (x : Strategy m) (i : Fin m) : ℚ := rat x.nums[i] x.den
def table (M : Fin m → Fin n → ℤ) (H : ℤ) (i : Fin m) (j : Fin n) : ℚ := rat (M i j) H

structure Valid (x : Strategy m) : Prop where
  den_pos : 0 < x.den
  nonneg : ∀ i : Fin m, 0 ≤ x.nums[i]
  mass : (∑ i : Fin m, x.nums[i]) = x.den

theorem Valid.coord_le {x : Strategy m} (hx : Valid x) (i : Fin m) : x.nums[i] ≤ x.den :=
  (Finset.single_le_sum (f := fun k : Fin m => x.nums[k])
    (fun k _ => hx.nonneg k) (Finset.mem_univ i)).trans_eq hx.mass

theorem minimum_eq_maximum [NeZero n] (d : Vector ℤ n) (f : Fin n → ℚ)
    (order : ∀ i j : Fin n, d[i] ≤ d[j] ↔ f j ≤ f i) :
    (ApproximateMinCost.run d).1 = maximumIndex f := by
  let j := ApproximateMinCost.pick d
  have hj := ApproximateMinCost.pick_spec d
  have hm : (List.finRange n).argmax f = some j := by
    apply List.argmax_eq_some_iff.mpr
    refine ⟨List.mem_finRange _, fun i _ => (order j i).mp (hj i).1, ?_⟩
    intro i _ hi
    simp only [List.idxOf_finRange]
    exact (hj i).2 (le_antisymm (hj i).1 ((order i j).mpr hi))
  simp only [maximumIndex, hm, Option.getD_some]
  rfl

def opposite {d : ℕ} (v : Vector ℤ d) := vector (fun i : Fin d => op .sub 0 v[i])

theorem opposite_value {d : ℕ} (v : Vector ℤ d) (i : Fin d) :
    (opposite v).value[i] = -v[i] := by
  simp only [opposite, vector_value, op_value, eval, zero_sub]

structure Side (d : ℕ) where
  best : Fin d
  gap : ℤ

def side [NeZero m] (M : Fin m → Fin n → ℤ) (x : Strategy m) (y : Strategy n) :
    Charged (Side m) :=
  let v := dots (fun j i => M i j) y.nums
  let minus := opposite v.value
  let pick := ApproximateMinCost.run minus.value
  let w := dots (fun i (_ : Fin 1) => v.value[i]) x.nums
  let z := op .mul x.den v.value[pick.1]
  let gap := op .sub z.value w.value[(0 : Fin 1)]
  ⟨⟨pick.1,gap.value⟩,v.ticks+minus.ticks+pick.2+w.ticks+z.ticks+gap.ticks⟩

private def payoffVec (M : Fin m → Fin n → ℤ) (y : Strategy n) :=
  (dots (fun j i => M i j) y.nums).value

theorem payoffVec_value (M : Fin m → Fin n → ℤ) (y : Strategy n) (i : Fin m) :
    (payoffVec M y)[i] = ∑ j : Fin n, y.nums[j]*M i j := dots_value _ _ _

theorem side_gap [NeZero m] (M : Fin m → Fin n → ℤ) (x : Strategy m) (y : Strategy n) :
    (side M x y).value.gap =
    x.den*(payoffVec M y)[(side M x y).value.best] -
      ∑ i : Fin m, x.nums[i]*(payoffVec M y)[i] := by
  simp only [side, op_value, eval, dots_value, payoffVec]

private theorem pay_value (M : Fin m → Fin n → ℤ) (H : ℤ) (y : Strategy n) (i : Fin m) :
    pay (decode y) (table M H i) = rat (payoffVec M y)[i] (y.den*H) := by
  simp only [decode, table, pay, rat, payoffVec_value, Int.cast_mul, Int.cast_sum,
    div_mul_div_comm, ← Finset.sum_div]

theorem side_best [NeZero m] (M : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m) (y : Strategy n)
    (hH : 0 < H) (hy : 0 < y.den) :
    (side M x y).value.best = bestIndex (table M H) (decode y) := by
  apply minimum_eq_maximum
  intro i j
  simp only [opposite_value, neg_le_neg_iff, pay_value, rat, payoffVec]
  have hp : (0:ℚ) < ((y.den*H : ℤ):ℚ) := by exact_mod_cast mul_pos hy hH
  rw [div_le_div_iff_of_pos_right hp]
  exact_mod_cast Iff.rfl

theorem side_value [NeZero m] (M : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m) (y : Strategy n)
    (hH : 0 < H) (hx : 0 < x.den) (hy : 0 < y.den) :
    rat (side M x y).value.gap (H*x.den*y.den) =
    dev (table M H) (decode x) (decode y) (bestIndex (table M H) (decode y)) := by
  rw [← side_best M H x y hH hy, side_gap, dev]
  simp_rw [pay_value]
  simp only [pay, decode, rat, Int.cast_sub, Int.cast_mul, Int.cast_sum,
    div_mul_div_comm, ← Finset.sum_div]
  have h1 : (H:ℚ) ≠ 0 := by exact_mod_cast hH.ne'
  have h2 : (x.den:ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have h3 : (y.den:ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp

private theorem payoff_bounds (M : Fin m → Fin n → ℤ) (H : ℤ) (y : Strategy n)
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ H) (hy : Valid y) (i : Fin m) :
    0 ≤ (payoffVec M y)[i] ∧ (payoffVec M y)[i] ≤ y.den*H := by
  rw [payoffVec_value]
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hy.nonneg j) (hM i j).1), ?_⟩
  calc
    _ ≤ ∑ j : Fin n, y.nums[j]*H :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hM i j).2 (hy.nonneg j))
    _ = _ := by rw [← Finset.sum_mul, hy.mass]

/-- The deviation numerator has the same denominator in both player
orders, including after switching to a pure column. -/
theorem side_gap_bounds [NeZero m] (M : Fin m → Fin n → ℤ) (H : ℤ)
    (x : Strategy m) (y : Strategy n) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ H)
    (hx : Valid x) (hy : Valid y) :
    0 ≤ (side M x y).value.gap ∧ (side M x y).value.gap ≤ H*x.den*y.den := by
  let v := payoffVec M y
  let k := (side M x y).value.best
  have hb (i : Fin m) : v[i] ≤ v[k] := by
    have h := (ApproximateMinCost.pick_spec (opposite v).value i).1
    change v[i] ≤ v[ApproximateMinCost.pick (opposite v).value]
    simpa only [opposite_value, neg_le_neg_iff] using h
  have hnon : 0 ≤ ∑ i : Fin m, x.nums[i]*v[i] :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hx.nonneg i) (payoff_bounds M H y hM hy i).1)
  have hh : (∑ i : Fin m, x.nums[i]*v[i]) ≤ x.den*v[k] := by
    calc
      _ ≤ ∑ i : Fin m, x.nums[i]*v[k] :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hx.nonneg i))
      _ = _ := by rw [← Finset.sum_mul, hx.mass]
  rw [side_gap]
  refine ⟨sub_nonneg.mpr hh, (sub_le_self _ hnon).trans ?_⟩
  calc
    _ ≤ x.den*(y.den*H) := mul_le_mul_of_nonneg_left (payoff_bounds M H y hM hy k).2 hx.den_pos.le
    _ = _ := by ring

def sideWidth (m n B : ℕ) := 3*B+m+n+2
def sideCost (m n B : ℕ) := (2*m*n+6*m+2)*(sideWidth m n B+2)^2

theorem side_ticks [NeZero m] (M : Fin m → Fin n → ℤ) (H : ℤ)
    (x : Strategy m) (y : Strategy n) (B : ℕ)
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ H) (hH : 0 < H) (hx : Valid x) (hy : Valid y)
    (bH : H ≤ (2:ℤ)^B) (bx : x.den ≤ (2:ℤ)^B) (by' : y.den ≤ (2:ℤ)^B) :
    (side M x y).ticks ≤ sideCost m n B := by
  let E := sideWidth m n B
  let v := payoffVec M y
  have widen {a : ℕ} (ha : a ≤ E) : (2:ℤ)^a ≤ 2^E := pow_le_pow_right₀ (by decide) ha
  have hB := widen (show B ≤ E by dsimp [E,sideWidth]; omega)
  have bYH : y.den*H ≤ (2:ℤ)^E := by
    apply (mul_le_mul by' bH hH.le (by positivity)).trans
    rw [← pow_add]
    apply widen
    dsimp [E,sideWidth]
    omega
  have bXYH : x.den*(y.den*H) ≤ (2:ℤ)^E := by
    apply (mul_le_mul bx (mul_le_mul by' bH hH.le (by positivity))
      (mul_pos hy.den_pos hH).le (by positivity)).trans
    rw [← pow_add,← pow_add]
    apply widen
    dsimp [E,sideWidth]
    omega
  have vnon (i : Fin m) : 0 ≤ v[i] := (payoff_bounds M H y hM hy i).1
  have vb (i : Fin m) : |v[i]| ≤ (2:ℤ)^E := by
    rw [abs_of_nonneg (vnon i)]
    exact (payoff_bounds M H y hM hy i).2.trans bYH
  have zv : (∑ i : Fin m, x.nums[i]*v[i]) ≤ x.den*(y.den*H) := by
    calc
      _ ≤ ∑ i : Fin m, x.nums[i]*(y.den*H) := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (payoff_bounds M H y hM hy i).2 (hx.nonneg i))
      _ = _ := by rw [← Finset.sum_mul, hx.mass]
  have hr := dots_ticks (fun j i => M i j) y.nums E (fun j i => (hM i j).1) hy.nonneg
    (fun j i => by rw [abs_of_nonneg (hM i j).1]; exact ((hM i j).2.trans bH).trans hB)
    (fun i => by rw [abs_of_nonneg (hy.nonneg i)]; exact ((hy.coord_le i).trans by').trans hB)
    (fun i => by rw [← payoffVec_value]; exact (payoff_bounds M H y hM hy i).2.trans bYH)
  have hn : (opposite v).ticks ≤ m*(E+2)^2 := vector_ticks_le _ _ (fun i =>
    costBound_of_abs .sub 0 v[i] E (by rw [abs_zero]; positivity) (vb i))
  have hscan := ApproximateMinCost.ticks_bound (opposite v).value E (fun i => by
    rw [opposite_value, Int.natAbs_neg]
    have hi := vb i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi) (m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (show m ≤ E by dsimp [E, sideWidth]; omega)))
  let a := fun (i : Fin m) (_ : Fin 1) => v[i]
  have hs := dots_ticks a x.nums E (fun i _ => vnon i) hx.nonneg (fun i _ => vb i)
    (fun i => by rw [abs_of_nonneg (hx.nonneg i)]; exact ((hx.coord_le i).trans bx).trans hB)
    (fun _ => zv.trans bXYH)
  let j := (ApproximateMinCost.run (opposite v).value).1
  have hmul := costBound_of_abs .mul x.den v[j] E
    (by rw [abs_of_pos hx.den_pos]; exact bx.trans hB) (vb j)
  have hsub := costBound_of_abs .sub (x.den*v[j]) (dots a x.nums).value[(0 : Fin 1)] E
    (by rw [abs_of_nonneg (mul_nonneg hx.den_pos.le (vnon j))]
        exact (mul_le_mul_of_nonneg_left (payoff_bounds M H y hM hy j).2 hx.den_pos.le).trans bXYH)
    (by rw [dots_value, abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hx.nonneg i) (vnon i)))]
        exact zv.trans bXYH)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hr hn) hscan)
    hs) hmul) hsub).trans_eq (by dsimp only [sideCost,E]; ring)

#print axioms side_value
#print axioms side_ticks

end Feedback.HostCandidateCost
