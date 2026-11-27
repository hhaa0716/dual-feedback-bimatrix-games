import ResourceAudit.GridTransitionEncoding
import Feedback.ApproximateMeterBasic

/-! The ten integer instructions of one grid coordinate. The Euclidean
remainder is recovered from the already computed quotient. The numerator,
quotient and remainder are retained for the subsequent comparison pass. -/
namespace Feedback.HostGridCells
open ApproximateMeter ApproximatePrimitives GridTransitionEncoding

private def natOp (o : Op) (a b : ℕ) : Charged ℕ :=
  let z := op o a b
  ⟨z.value.toNat, z.ticks⟩

private theorem natOp_sub (a b : ℕ) : (natOp .sub a b).value = a-b :=
  Int.toNat_sub _ _

private theorem natOp_add (a b : ℕ) : (natOp .add a b).value = a+b := rfl
private theorem natOp_mul (a b : ℕ) : (natOp .mul a b).value = a*b := rfl
private theorem natOp_div (a b : ℕ) : (natOp .floorDiv a b).value = a/b := by
  change ((a:ℤ) / (b:ℤ)).toNat = _
  rw [← Int.natCast_ediv]
  rfl

private theorem natOp_ticks (o : Op) (a b : ℕ) : (natOp o a b).ticks = cost o a b := rfl

/-- Coordinates are returned as numerator, floor, remainder in that order. -/
def cell (D Q P w u v : ℕ) : Charged (ℕ × ℕ × ℕ) :=
  let oldWeight := natOp .sub P w
  let oldProduct := natOp .mul oldWeight.value u
  let oldTerm := natOp .mul oldProduct.value Q
  let feedbackProduct := natOp .mul w v
  let feedbackTerm := natOp .mul feedbackProduct.value D
  let numerator := natOp .add oldTerm.value feedbackTerm.value
  let denominator := natOp .mul P Q
  let floor := natOp .floorDiv numerator.value denominator.value
  let whole := natOp .mul floor.value denominator.value
  let remainder := natOp .sub numerator.value whole.value
  ⟨(numerator.value, floor.value, remainder.value),
   oldWeight.ticks+oldProduct.ticks+oldTerm.ticks+feedbackProduct.ticks+
     feedbackTerm.ticks+numerator.ticks+denominator.ticks+floor.ticks+whole.ticks+remainder.ticks⟩

theorem cell_value (D Q P w u v : ℕ) :
    (cell D Q P w u v).value =
      (stepNumer D Q P w u v, stepNumer D Q P w u v / (P*Q), stepNumer D Q P w u v % (P*Q)) := by
  simp only [cell, stepNumer, natOp_sub, natOp_add, natOp_mul, natOp_div,
    Nat.mod_eq_sub_div_mul]

/-- P D Q bounds the input operands and the intermediates, independently of
the number of branches or of previous updates. -/
theorem cell_ticks (D Q P w u v B : ℕ) (hD : 0<D) (hQ : 0<Q) (hP : 0<P)
    (hw : w≤P) (hu : u≤D) (hv : v≤Q) (hB : P*D*Q ≤ 2^B) :
    (cell D Q P w u v).ticks ≤ 10*(B+2)^2 := by
  let N := stepNumer D Q P w u v
  let cap := P*D*Q
  have hN : N ≤ cap := stepNumer_le hw hu hv
  have pD : P*D ≤ cap := Nat.le_mul_of_pos_right _ hQ
  have pQ : P*Q ≤ cap := by
    dsimp [cap]
    calc
      _ ≤ P*Q*D := Nat.le_mul_of_pos_right _ hD
      _ = _ := by ring
  have hp : P ≤ cap := (Nat.le_mul_of_pos_right P hD).trans pD
  have hd : D ≤ cap := (Nat.le_mul_of_pos_left D hP).trans pD
  have hq : Q ≤ cap := (Nat.le_mul_of_pos_left Q hP).trans pQ
  have how : P-w ≤ cap := (Nat.sub_le ..).trans hp
  have hop : (P-w)*u ≤ cap := (Nat.mul_le_mul (Nat.sub_le ..) hu).trans pD
  have hfp : w*v ≤ cap := (Nat.mul_le_mul hw hv).trans pQ
  have hot : (P-w)*u*Q ≤ cap := (Nat.le_add_right _ _).trans hN
  have hft : w*v*D ≤ cap := (Nat.le_add_left _ _).trans hN
  have hfl : N/(P*Q) ≤ cap := (Nat.div_le_self ..).trans hN
  have hwh : N/(P*Q)*(P*Q) ≤ cap := (Nat.div_mul_le_self ..).trans hN
  have instruction (o : Op) (a b : ℕ) (ha : a ≤ cap) (hb : b ≤ cap) :
      cost o a b ≤ (B+2)^2 :=
    costBound o (a:ℤ) (b:ℤ) B (by simpa using ha.trans hB) (by simpa using hb.trans hB)
  simp only [cell, natOp_add, natOp_mul, natOp_sub, natOp_div, natOp_ticks]
  change cost .sub (P:ℤ) w + cost .mul (↑(P-w):ℤ) u + cost .mul (↑((P-w)*u):ℤ) Q +
    cost .mul (w:ℤ) v + cost .mul (↑(w*v):ℤ) D + cost .add (↑((P-w)*u*Q):ℤ) (↑(w*v*D):ℤ) +
    cost .mul (P:ℤ) Q + cost .floorDiv (N:ℤ) (↑(P*Q):ℤ) +
    cost .mul (↑(N/(P*Q)):ℤ) (↑(P*Q):ℤ) + cost .sub (N:ℤ) (↑(N/(P*Q)*(P*Q)):ℤ) ≤ _
  have c₁ := instruction .sub _ _ hp (hw.trans hp)
  have c₂ := instruction .mul _ _ how (hu.trans hd)
  have c₃ := instruction .mul _ _ hop hq
  have c₄ := instruction .mul _ _ (hw.trans hp) (hv.trans hq)
  have c₅ := instruction .mul _ _ hfp hd
  have c₆ := instruction .add _ _ hot hft
  have c₇ := instruction .mul _ _ hp hq
  have c₈ := instruction .floorDiv _ _ hN pQ
  have c₉ := instruction .mul _ _ hfl pQ
  have c₁₀ := instruction .sub _ _ hN hwh
  omega

end Feedback.HostGridCells
