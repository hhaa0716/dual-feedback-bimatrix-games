import Feedback.ApproximateCachedSolve
import OracleCost.ApproximateCacheBounds
import OracleCost.ReadoutTable

/-! Both one-sided scans on the original signed rational payoff table,
with one multiplication for the common row-strategy denominator. The
reported ticks are for the same arrays that are passed to extrema selection. -/
namespace Feedback.ApproximateReadback
open ApproximateLP ApproximateCache ApproximateMeter ApproximatePrimitives EncodedReadout
open scoped BigOperators
variable {m n : ℕ}

structure Arrays (m n : ℕ) where
  rowPay : Vector ((ℤ × ℕ) × ℕ) m
  colPay : Vector ((ℤ × ℕ) × ℕ) n
  rowDen : ℤ
  colDen : ℤ

def arrays (A : Fin m → Fin n → ℚ) (c : Cache m n) (T : ℕ) : Charged (Arrays m n) :=
  let a := rows A (fun j => c.counts[j])
  let b := rows (fun j i => A i j) (fun i => c.numerators[i])
  let d := op .mul c.denominator T
  ⟨⟨a,b,d.value,T⟩,(∑ i : Fin m, a[i].2)+(∑ j : Fin n, b[j].2)+d.ticks⟩

def fraction (z : ℤ × ℕ) (W : ℤ) : ℚ := (z.1 : ℚ)/((z.2 : ℚ)*W)

theorem rowPay_value (A : Fin m → Fin n → ℚ) (c : Cache m n) {T : ℕ} (ht : 0 < T) (i : Fin m) :
    fraction ((arrays A c T).value.rowPay[i]).1 (arrays A c T).value.colDen =
      ∑ j : Fin n, A i j * ((c.counts[j] : ℚ)/T) := by
  have hT : (T : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  calc
    _ = ∑ j : Fin n, ((c.counts[j] : ℚ)/T) * A i j := by
      simpa only [arrays,fraction,Int.cast_natCast] using
        row_value A (fun j => c.counts[j]) (T:ℤ) hT i
    _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem colPay_value (A : Fin m → Fin n → ℚ) (c : Cache m n) {T : ℕ}
    (hd : 0 < c.denominator) (ht : 0 < T) (j : Fin n) :
    fraction ((arrays A c T).value.colPay[j]).1 (arrays A c T).value.rowDen =
      ∑ i : Fin m, ((c.numerators[i] : ℚ)/((c.denominator:ℚ)*T)) * A i j := by
  have hp : c.denominator*(T:ℤ) ≠ 0 := (mul_pos hd (by exact_mod_cast ht)).ne'
  simpa only [arrays,fraction,op_value,eval,Int.cast_mul,Int.cast_natCast] using
    row_value (fun j i => A i j) (fun i => c.numerators[i]) (c.denominator*T) hp j

private theorem abs_nat (a : ℤ) (b : ℕ) (ha : |a| ≤ (2:ℤ)^b) : a.natAbs ≤ 2^b := by
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

theorem arrays_ticks (A : Fin m → Fin n → ℚ) (c : Cache m n) (T d b K : ℕ)
    (hA : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (h : Within c K b) :
    (arrays A c T).ticks ≤ m*(5*n*(width n d b+2)^2) +
      n*(5*m*(width m d b+2)^2)+(b+T+2)^2 := by
  have hb i j := And.intro (hA i j).2 (abs_nat _ _ (hA i j).1)
  have h1 := table_cost A (fun j => c.counts[j]) d b hb (fun j => abs_nat _ _ (h.count j))
  have h2 := table_cost (fun j i => A i j) (fun i => c.numerators[i]) d b
    (fun j i => hb i j) (fun i => abs_nat _ _ (h.numerator i))
  have hD := (abs_nat _ _ h.denominator).trans (Nat.pow_le_pow_right (by decide) (show b ≤ b+T by omega))
  have hT := T.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (show T ≤ b+T by omega))
  have hc := costBound .mul c.denominator (T:ℤ) (b+T) hD hT
  exact Nat.add_le_add (Nat.add_le_add h1 h2) hc

theorem row_size_pow {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (d b : ℕ)
    (ha : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (hw : ∀ j, (w j).natAbs ≤ 2^b) (i : Fin m) :
    let q := ((rows A w)[i]).1
    0 < q.2 ∧ q.1.natAbs ≤ 2^width n d b ∧ q.2 ≤ 2^width n d b := by
  obtain ⟨hp,hd,hn⟩ := row_size A w d b (fun i j => ⟨(ha i j).2,abs_nat _ _ (ha i j).1⟩) hw i
  refine ⟨hp,hn.trans ?_,hd.trans ?_⟩
  · calc
      _ ≤ (2:ℕ)^n*2^b*(2^d)^n := by gcongr; exact n.lt_two_pow_self.le
      _ = (2:ℕ)^(n+b+d*n) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold width; rw [Nat.mul_succ]; omega)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold width; rw [Nat.mul_succ]; omega)

#print axioms rowPay_value
#print axioms colPay_value
#print axioms arrays_ticks
#print axioms row_size_pow

end Feedback.ApproximateReadback

