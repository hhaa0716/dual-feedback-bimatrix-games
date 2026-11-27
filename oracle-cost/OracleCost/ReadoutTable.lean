import OracleCost.ReadoutCost

/-! Materialize all pure-payoff fractions from the cached common-denominator
strategies. The same scan applies to the transposed table for the other player. -/
namespace Feedback.EncodedReadout
open Finset

def terms {n : ℕ} (a : Fin n → ℚ) (w : Fin n → ℤ) : List Term :=
  List.ofFn (fun j => Term.mk (a j).num (a j).den (w j))

def rows {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) :
    Vector ((ℤ × ℕ) × ℕ) m :=
  Vector.ofFn fun i => metered (terms (A i) w)

theorem row_value {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (W : ℤ)
    (hW : W ≠ 0) (i : Fin m) :
    ((rows A w)[i].1.1 : ℚ) / (((rows A w)[i].1.2 : ℚ)*W) = ∑ j, ((w j:ℚ)/W)*A i j := by
  simpa only [Fin.getElem_fin,rows,Vector.getElem_ofFn,Fin.eta,terms,metered_value,dot] using dot_correct (A i) w W hW

theorem row_cost {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (d b : ℕ)
    (hA : ∀ i j, (A i j).den ≤ 2^d ∧ (A i j).num.natAbs ≤ 2^d)
    (hw : ∀ j, (w j).natAbs ≤ 2^b) (i : Fin m) :
    ((rows A w)[i]).2 ≤ 5*n*(width n d b+2)^2 := by
  have h := metered_cost (terms (A i) w) d b (by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨(hA i j).1,(hA i j).2,hw j⟩)
  simpa only [Fin.getElem_fin,rows,Vector.getElem_ofFn,Fin.eta,terms,List.length_ofFn] using h

theorem table_cost {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (d b : ℕ)
    (hA : ∀ i j, (A i j).den ≤ 2^d ∧ (A i j).num.natAbs ≤ 2^d)
    (hw : ∀ j, (w j).natAbs ≤ 2^b) :
    (∑ i : Fin m, ((rows A w)[i]).2) ≤ m*(5*n*(width n d b+2)^2) := by
  simpa using sum_le_sum (s := univ) (fun i _ => row_cost A w d b hA hw i)

theorem row_size {m n : ℕ} (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (d b : ℕ)
    (hA : ∀ i j, (A i j).den ≤ 2^d ∧ (A i j).num.natAbs ≤ 2^d)
    (hw : ∀ j, (w j).natAbs ≤ 2^b) (i : Fin m) :
    0 < ((rows A w)[i]).1.2 ∧ ((rows A w)[i]).1.2 ≤ (2^d)^n ∧
      ((rows A w)[i]).1.1.natAbs ≤ n*2^b*(2^d)^n := by
  have h := read_size (terms (A i) w) (2^d) (2^b) (by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨(hA i j).1,(hA i j).2,hw j⟩)
  have hp := read_den_pos (terms (A i) w) (by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact (A i j).den_pos)
  simpa only [Fin.getElem_fin,rows,Vector.getElem_ofFn,Fin.eta,terms,metered_value,List.length_ofFn] using And.intro hp h

end Feedback.EncodedReadout

