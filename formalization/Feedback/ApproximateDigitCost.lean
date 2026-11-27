import Feedback.ApproximateLP
import Feedback.ApproximatePrimitives

/-! Integer preparation of the additive oracle's digit table. Each cached
entry records the four instructions used to form its numerator and positive
denominator and to take their Euclidean quotient. -/

namespace Feedback.ApproximateDigitCost
open ApproximatePrimitives
open scoped BigOperators

structure Cell where
  value : ℤ
  trace : List Instruction

/-- The rational input arrives as its ordinary signed numerator and
positive denominator. The last instruction uses the three earlier results. -/
def cell (K : ℕ) (a : ℚ) : Cell :=
  let shift : Instruction := ⟨.add, a.num, a.den⟩
  let scaled : Instruction := ⟨.mul, K, shift.result⟩
  let twice : Instruction := ⟨.mul, 2, a.den⟩
  let quotient : Instruction := ⟨.floorDiv, scaled.result, twice.result⟩
  ⟨quotient.result, [shift, scaled, twice, quotient]⟩

theorem divisor_pos (a : ℚ) : 0 < eval .mul 2 (a.den : ℤ) := by
  exact mul_pos (by decide) (by exact_mod_cast a.den_pos)

theorem cell_value (K : ℕ) (a : ℚ) :
    (cell K a).value = ⌊((K : ℚ)/2)*(a+1)⌋ := by
  change eval .floorDiv ((K:ℤ)*(a.num+a.den)) (2*(a.den:ℤ)) = _
  have divpos : 0 < 2*(a.den:ℤ) := divisor_pos a
  rw [eval_floorDiv _ _ divpos]
  apply congrArg Int.floor
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have ha : (a.num : ℚ) = a*(a.den : ℚ) := (div_eq_iff hd).mp a.num_div_den
  push_cast
  rw [ha]
  field_simp

abbrev Table (m n : ℕ) := Vector (Vector Cell n) m

/-- Both dimensions are materialized once; the loop can query the returned
table repeatedly by bounded array indexing. -/
def compile {m n : ℕ} (A : Fin m → Fin n → ℚ) (K : ℕ) : Table m n :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => cell K (A i j)))

def read {m n : ℕ} (table : Table m n) (i : Fin m) (j : Fin n) : ℤ := table[i][j].value

theorem digits_correct {m n : ℕ} (A : Fin m → Fin n → ℚ) (K : ℕ) (i : Fin m) (j : Fin n) :
    read (compile A K) i j = ApproximateLP.digits A K i j := by
  simpa only [compile, read, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, ApproximateLP.digits] using cell_value K (A i j)

theorem read_range {m n : ℕ} (A : Fin m → Fin n → ℚ) (K : ℕ)
    (hA : ∀ i j, A i j ∈ Set.Icc (-1) 1) (i : Fin m) (j : Fin n) :
    0 ≤ read (compile A K) i j ∧ read (compile A K) i j ≤ (K : ℤ) := by
  rw [digits_correct]
  obtain ⟨lo,hi⟩ := hA i j
  have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg _
  constructor
  · apply Int.floor_nonneg.mpr
    exact mul_nonneg (by positivity) (by linarith)
  · have h : ((K:ℚ)/2)*(A i j+1) ≤ K := by
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hi)]
    simpa only [ApproximateLP.digits, Int.floor_natCast] using (Int.floor_mono h)

/-- Count and charge the actual operands on the compiled table. -/
def bitCost {m n : ℕ} (table : Table m n) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, traceCost table[i][j].trace

def instructions {m n : ℕ} (table : Table m n) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, table[i][j].trace.length

theorem preprocess_count {m n : ℕ} (A : Fin m → Fin n → ℚ) (K : ℕ) :
    instructions (compile A K) = 4*m*n := by
  simp [instructions, compile, cell]
  ring

private theorem widen {x : ℤ} {B W : ℕ} (hx : |x| ≤ (2:ℤ)^B) (hBW : B ≤ W) :
    |x| ≤ (2:ℤ)^W := hx.trans (pow_le_pow_right₀ (by norm_num) hBW)

theorem cell_cost (K : ℕ) (a : ℚ) (b k : ℕ)
    (ha : |a.num| ≤ (2:ℤ)^b ∧ a.den ≤ 2^b) (hK : K ≤ 2^k) :
    traceCost (cell K a).trace ≤ 4*(b+k+3)^2 := by
  let W := b+k+1
  have hd : |(a.den : ℤ)| ≤ (2:ℤ)^b := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast ha.2
  have hk : |(K : ℤ)| ≤ (2:ℤ)^k := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hK
  have hsum : |a.num+(a.den:ℤ)| ≤ (2:ℤ)^(b+1) := by
    calc
      _ ≤ |a.num| + |(a.den:ℤ)| := abs_add_le _ _
      _ ≤ _ := by rw [pow_succ]; linarith [ha.1]
  have htwice : |2*(a.den:ℤ)| ≤ (2:ℤ)^(b+1) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2), pow_succ]
    linarith
  have hscaled : |(K:ℤ)*(a.num+a.den)| ≤ (2:ℤ)^W := by
    rw [abs_mul, show W = k+(b+1) by dsimp [W]; omega, pow_add]
    exact mul_le_mul hk hsum (abs_nonneg _) (by positivity)
  have hden := widen hd (show b ≤ W by dsimp [W]; omega)
  have htwo : |(2:ℤ)| ≤ (2:ℤ)^W :=
    widen (B:=1) (by decide) (by dsimp [W]; omega)
  have costed (op : Op) (x y : ℤ) (hx : |x| ≤ (2:ℤ)^W) (hy : |y| ≤ (2:ℤ)^W) :
      cost op x y ≤ (b+k+3)^2 := costBound_of_abs op x y W hx hy
  have h1 := costed .add a.num a.den (widen ha.1 (by dsimp [W]; omega)) hden
  have h2 := costed .mul K (a.num+a.den) (widen hk (by dsimp [W]; omega))
    (widen hsum (by dsimp [W]; omega))
  have h3 := costed .mul 2 a.den htwo hden
  have h4 := costed .floorDiv ((K:ℤ)*(a.num+a.den)) (2*(a.den:ℤ)) hscaled
    (widen htwice (by dsimp [W]; omega))
  change cost .add a.num a.den + (cost .mul K (a.num+a.den) +
    (cost .mul 2 a.den + (cost .floorDiv ((K:ℤ)*(a.num+a.den)) (2*(a.den:ℤ)) + 0))) ≤ _
  omega

/-- The uniform exponent widths b and k may be the canonical input
coefficient bound and the binary magnitude exponent of the chosen precision. -/
theorem preprocess_cost {m n : ℕ} (A : Fin m → Fin n → ℚ) (K b k : ℕ)
    (hA : ∀ i j, |(A i j).num| ≤ (2:ℤ)^b ∧ (A i j).den ≤ 2^b) (hK : K ≤ 2^k) :
    bitCost (compile A K) ≤ 4*m*n*(b+k+3)^2 := by
  unfold bitCost
  simp only [compile, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, 4*(b+k+3)^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        cell_cost K (A i j) b k (hA i j) hK))
    _ = _ := by simp; ring

#print axioms digits_correct
#print axioms preprocess_count
#print axioms preprocess_cost
end Feedback.ApproximateDigitCost
