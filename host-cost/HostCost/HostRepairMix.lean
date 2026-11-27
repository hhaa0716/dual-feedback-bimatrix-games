import HostCost.HostCandidateSide

/-! An integer realization of the final mixture with a pure response.
All coordinates keep a common denominator. After the vector of products
is materialized, only the selected numerator is updated. -/
namespace Feedback.HostCandidateCost
open ApproximateMeter ApproximatePrimitives HostEndpointCost AlgorithmExit
open scoped BigOperators

variable {m : ℕ}

def mixPure (u v : ℤ) (x : Strategy m) (i : Fin m) : Charged (Strategy m) :=
  let diff := op .sub v u
  let bonus := op .mul diff.value x.den
  let scaled := vector (fun k : Fin m => op .mul u x.nums[k])
  let chosen := op .add scaled.value[i] bonus.value
  let den := op .mul v x.den
  ⟨⟨scaled.value.set i.val chosen.value, den.value⟩,
    diff.ticks+bonus.ticks+scaled.ticks+chosen.ticks+den.ticks⟩

theorem mixPure_num (u v : ℤ) (x : Strategy m) (i k : Fin m) :
    (mixPure u v x i).value.nums[k] =
      u*x.nums[k] + (if k = i then (v-u)*x.den else 0) := by
  by_cases hk : k = i
  · subst k
    simp [mixPure, eval]
    exact vector_value (fun k : Fin m => op .mul u x.nums[k]) i
  · have hki : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [mixPure, eval, hk, hki]
    exact vector_value (fun l : Fin m => op .mul u x.nums[l]) k

theorem mixPure_den (u v : ℤ) (x : Strategy m) (i : Fin m) :
    (mixPure u v x i).value.den = v*x.den := rfl

theorem mixPure_decode (u v : ℤ) (x : Strategy m) (i : Fin m) (hv : 0 < v) (hx : Valid x) :
    decode (mixPure u v x i).value = toward (rat u v) (decode x) i := by
  funext k
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast hx.den_pos.ne'
  change rat (mixPure u v x i).value.nums[k] (mixPure u v x i).value.den = _
  rw [mixPure_num, mixPure_den]
  by_cases h : k = i <;> simp [decode, rat, toward, pureAt, h]
      <;> field_simp

theorem mixPure_valid (u v : ℤ) (x : Strategy m) (i : Fin m) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : 0 < v) (hx : Valid x) : Valid (mixPure u v x i).value := by
  refine ⟨mul_pos hv hx.den_pos, ?_, ?_⟩
  · intro k
    rw [mixPure_num]
    apply add_nonneg (mul_nonneg hu (hx.nonneg k))
    split
    · exact mul_nonneg (sub_nonneg.mpr huv) hx.den_pos.le
    · exact le_rfl
  · simp only [mixPure_num, mixPure_den, Finset.sum_add_distrib, ← Finset.mul_sum, hx.mass]
    simp
    ring

def mixPureCost (m W B : ℕ) : ℕ := (m+4)*(W+B+2)^2

theorem mixPure_ticks (u v : ℤ) (x : Strategy m) (i : Fin m) (W B : ℕ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hx : Valid x)
    (bv : v ≤ (2:ℤ)^W) (bx : x.den ≤ (2:ℤ)^B) :
    (mixPure u v x i).ticks ≤ mixPureCost m W B := by
  let E := W+B
  let U := (E+2)^2
  have widen {a : ℕ} (h : a ≤ E) : (2:ℤ)^a ≤ 2^E :=
    pow_le_pow_right₀ (by decide) h
  have wE := widen (show W ≤ E by dsimp [E]; omega)
  have bE := widen (show B ≤ E by dsimp [E]; omega)
  have absBound {z : ℤ} {a : ℕ} (hn : 0 ≤ z) (hb : z ≤ (2:ℤ)^a) :
      |z| ≤ (2:ℤ)^a := by rwa [abs_of_nonneg hn]
  have uW := absBound hu (huv.trans bv)
  have vW := absBound hv.le bv
  have cW := absBound (sub_nonneg.mpr huv) ((sub_le_self v hu).trans bv)
  have dB := absBound hx.den_pos.le bx
  have nB (k : Fin m) := absBound (hx.nonneg k) ((hx.coord_le k).trans bx)
  have prod {a b : ℤ} (ha : |a| ≤ (2:ℤ)^W) (hb : |b| ≤ (2:ℤ)^B) :
      |a*b| ≤ (2:ℤ)^E := by
    rw [abs_mul, show E = W+B from rfl, pow_add]
    exact mul_le_mul ha hb (abs_nonneg b) (by positivity)
  have sub := costBound_of_abs .sub v u E (vW.trans wE) (uW.trans wE)
  have bonus := costBound_of_abs .mul (v-u) x.den E (cW.trans wE) (dB.trans bE)
  have rows : (vector (fun k : Fin m => op .mul u x.nums[k])).ticks ≤ m*U :=
    vector_ticks_le _ _ (fun k => costBound_of_abs .mul u x.nums[k] E (uW.trans wE) ((nB k).trans bE))
  have add := costBound_of_abs .add (u*x.nums[i]) ((v-u)*x.den) E
    (prod uW (nB i)) (prod cW dB)
  have den := costBound_of_abs .mul v x.den E (vW.trans wE) (dB.trans bE)
  change cost .sub v u + cost .mul (v-u) x.den +
    (vector (fun k : Fin m => op .mul u x.nums[k])).ticks +
    cost .add ((vector (fun k : Fin m => op .mul u x.nums[k])).value[i]) ((v-u)*x.den) +
    cost .mul v x.den ≤ _
  rw [vector_value,op_value]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sub bonus) rows) add) den).trans_eq
    (by dsimp [E,U,mixPureCost]; ring)

theorem mixPure_width (u v : ℤ) (x : Strategy m) (i : Fin m) (W B : ℕ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hx : Valid x)
    (bv : v ≤ (2:ℤ)^W) (bx : x.den ≤ (2:ℤ)^B) :
    (mixPure u v x i).value.den ≤ (2:ℤ)^(W+B) ∧
    ∀ k : Fin m, (mixPure u v x i).value.nums[k] ≤ (2:ℤ)^(W+B) := by
  have bound : (mixPure u v x i).value.den ≤ (2:ℤ)^(W+B) := by
    rw [mixPure_den,pow_add]
    exact mul_le_mul bv bx hx.den_pos.le (by positivity)
  exact ⟨bound, fun k => ((mixPure_valid u v x i hu huv hv hx).coord_le k).trans bound⟩

theorem mixPure_bits (u v : ℤ) (x : Strategy m) (i : Fin m) (W B : ℕ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hx : Valid x)
    (bv : v ≤ (2:ℤ)^W) (bx : x.den ≤ (2:ℤ)^B) :
    bits (mixPure u v x i).value.den ≤ W+B+2 ∧
    ∀ k : Fin m, bits (mixPure u v x i).value.nums[k] ≤ W+B+2 := by
  have width := mixPure_width u v x i W B hu huv hv hx bv bx
  have valid := mixPure_valid u v x i hu huv hv hx
  have bound (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ (2:ℤ)^(W+B)) : bits a ≤ W+B+2 := by
    apply bitsBound
    have h : (a.natAbs : ℤ) = a := by rw [Int.natCast_natAbs, abs_of_nonneg ha]
    rw [← h] at hb
    exact_mod_cast hb
  exact ⟨bound _ valid.den_pos.le width.1, fun k => bound _ (valid.nonneg k) (width.2 k)⟩

#print axioms mixPure_decode
#print axioms mixPure_valid
#print axioms mixPure_ticks
#print axioms mixPure_width

end Feedback.HostCandidateCost
