import HostCost.HostCandidateSide

/-! Write the final rational strategies in two common-denominator arrays.
Each integer coordinate and each denominator is copied by an operand-metered
addition of zero before the caller receives the output. -/
namespace Feedback.HostOutput
open HostEndpointCost HostCandidateCost ApproximateMeter ApproximatePrimitives

abbrev Pair (m n : ℕ) := Strategy m × Strategy n

def copy {m : ℕ} (x : Strategy m) : Charged (Strategy m) :=
  let v := vector (fun i : Fin m => op .add x.nums[i] 0)
  let w := op .add x.den 0
  ⟨⟨v.value,w.value⟩,v.ticks+w.ticks⟩

@[simp] theorem copy_value {m : ℕ} (x : Strategy m) : (copy x).value = x := by
  cases x with
  | mk nums den =>
    unfold copy
    dsimp only
    congr 1
    · ext i hi
      have h := vector_value (fun j : Fin m => op .add nums[j] 0) ⟨i,hi⟩
      simpa only [Fin.getElem_fin,op_value,eval,add_zero] using h
    · simp [op,eval]

def pack {m n : ℕ} (p : Pair m n) : Charged (Pair m n) :=
  let x := copy p.1
  let y := copy p.2
  ⟨(x.value,y.value),x.ticks+y.ticks⟩

@[simp] theorem pack_value {m n : ℕ} (p : Pair m n) : (pack p).value = p := by
  simp [pack]

def finish {m n : ℕ} : Option (Pair m n) → Charged (Option (Pair m n))
  | none => ⟨none,1⟩
  | some p => let z := pack p; ⟨some z.value,z.ticks+1⟩

@[simp] theorem finish_value {m n : ℕ} (p : Option (Pair m n)) : (finish p).value = p := by
  cases p <;> simp [finish]

def Fits {m : ℕ} (x : Strategy m) (B : ℕ) : Prop := Valid x ∧ x.den ≤ (2:ℤ)^B

def Between {m n : ℕ} (p : Pair m n) (B : ℕ) := Fits p.1 B ∧ Fits p.2 B

theorem copy_ticks {m : ℕ} (x : Strategy m) (B : ℕ) (hx : Fits x B) :
    (copy x).ticks ≤ (m+1)*(B+2)^2 := by
  have hzero : |(0:ℤ)| ≤ (2:ℤ)^B := by positivity
  have hprice (a : ℤ) (h : |a| ≤ (2:ℤ)^B) :
      (op .add a 0).ticks ≤ (B+2)^2 := costBound_of_abs .add _ _ _ h hzero
  have hv := vector_ticks_le (fun i : Fin m => op .add x.nums[i] 0) ((B+2)^2)
    (fun i => hprice _ (by rw [abs_of_nonneg (hx.1.nonneg i)]; exact (hx.1.coord_le i).trans hx.2))
  have hd := hprice x.den (by rw [abs_of_pos hx.1.den_pos]; exact hx.2)
  change _+_ ≤ _
  calc
    _ ≤ m*(B+2)^2+(B+2)^2 := Nat.add_le_add hv hd
    _ = _ := by ring

theorem pack_ticks {m n : ℕ} (p : Pair m n) (B : ℕ) (hp : Between p B) :
    (pack p).ticks ≤ (m+n+2)*(B+2)^2 := by
  exact (Nat.add_le_add (copy_ticks _ _ hp.1) (copy_ticks _ _ hp.2)).trans_eq (by ring)

theorem finish_ticks {m n : ℕ} (p : Option (Pair m n)) (B : ℕ)
    (hp : ∀ z, p=some z → Between z B) :
    (finish p).ticks ≤ (m+n+2)*(B+2)^2+1 := by
  cases p with
  | none => simp [finish]
  | some z => exact Nat.add_le_add_right (pack_ticks _ _ (hp _ rfl)) _

end Feedback.HostOutput

