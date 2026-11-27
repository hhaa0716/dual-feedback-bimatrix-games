import OracleCost.ApproximateOracleKernel
import OracleCost.ApproximateReadback
import OracleCost.EncodedExtremaCost

/-! Encoded output of an operand-metered two-sided matrix-game oracle.
Pairs are unreduced; their second coordinate is a strictly positive common
denominator on the admissible inputs. -/
namespace Feedback.ApproximateEncodedOracle
open ApproximateCache ApproximateMeter ApproximatePrimitives ApproximateReadback
variable {m n : ℕ} [NeZero m] [NeZero n]

structure Output (m n : ℕ) where
  rowNumerators : Vector ℤ m
  colNumerators : Vector ℤ n
  rowDen : ℤ
  colDen : ℤ
  lower : ℤ × ℤ
  upper : ℤ × ℤ

def rat (q : ℤ × ℤ) : ℚ := (q.1 : ℚ)/(q.2 : ℚ)

def finish (A : Fin m → Fin n → ℚ) (c : Cache m n) (T : ℕ) : Charged (Output m n) :=
  let a := arrays A c T
  let hi := EncodedExtremaCost.runPos .maximum (fun i : Fin m => (a.value.rowPay[i]).1)
  let lo := EncodedExtremaCost.runPos .minimum (fun j : Fin n => (a.value.colPay[j]).1)
  let hd := op .mul hi.winner.2 a.value.colDen
  let ld := op .mul lo.winner.2 a.value.rowDen
  ⟨⟨c.numerators,c.counts,a.value.rowDen,a.value.colDen,(lo.winner.1,ld.value),(hi.winner.1,hd.value)⟩,
    a.ticks+traceCost hi.trace+traceCost lo.trace+hd.ticks+ld.ticks⟩

def solve (A : Fin m → Fin n → ℚ) (N : ℕ) : Charged (Output m n) :=
  let h := ApproximateOracleKernel.launch A N
  let f := finish A h.value.1 h.value.2
  ⟨f.value,h.ticks+f.ticks⟩

theorem solve_value (A : Fin m → Fin n → ℚ) (N : ℕ) :
    (solve A N).value = (finish A (finalCache A N) (m*(6*N)^2)).value := by
  have hc := ApproximateOracleKernel.run_value A N
  change (ApproximateOracleKernel.launch A N).value.1 = finalCache A N at hc
  simp only [solve,hc,ApproximateOracleKernel.launch_clock]

end Feedback.ApproximateEncodedOracle

