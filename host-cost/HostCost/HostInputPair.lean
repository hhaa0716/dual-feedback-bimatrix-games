import HostCost.HostInputCost

/-! The argument passed to the initial two games has one common positive
denominator. Both original table orientations read exactly the input payoffs. -/
namespace Feedback.HostInputCost

def flatten {m n : ℕ} (R C : Fin m → Fin n → ℚ) : Fin (m*n+m*n) → ℚ :=
  Fin.addCases (fun k => let ij := finProdFinEquiv.symm k; R ij.1 ij.2)
    (fun k => let ij := finProdFinEquiv.symm k; C ij.1 ij.2)

def rowIndex {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m*n+m*n) :=
  Fin.castAdd (m*n) (finProdFinEquiv (i,j))

def colIndex {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m*n+m*n) :=
  Fin.natAdd (m*n) (finProdFinEquiv (i,j))

@[simp] theorem flatten_row {m n : ℕ} (R C : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    flatten R C (rowIndex i j) = R i j := by simp only [flatten,rowIndex,Fin.addCases_left,Equiv.symm_apply_apply]

@[simp] theorem flatten_col {m n : ℕ} (R C : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    flatten R C (colIndex i j) = C i j := by simp only [flatten,colIndex,Fin.addCases_right,Equiv.symm_apply_apply]

theorem pair_budget {m n : ℕ} (R C : Fin m → Fin n → ℚ) (b : ℕ)
    (hr : ∀ i j, (R i j).num.natAbs ≤ 2^b ∧ (R i j).den ≤ 2^b)
    (hc : ∀ i j, (C i j).num.natAbs ≤ 2^b ∧ (C i j).den ≤ 2^b) :
    let p := encode (flatten R C)
    let N := m*n+m*n
    p.ticks ≤ 3*N*(b*(N+1)+2)^2 ∧ 0 < p.value.1 ∧ p.value.1 ≤ 2^(b*N) ∧
      (∀ k : Fin (m*n+m*n), (p.value.2[k]).natAbs ≤ 2^(b*(N+1))) ∧
      (∀ i j, (p.value.2[rowIndex i j]:ℚ)/p.value.1 = R i j) ∧
      (∀ i j, (p.value.2[colIndex i j]:ℚ)/p.value.1 = C i j) := by
  dsimp only
  have h (k : Fin (m*n+m*n)) : (flatten R C k).num.natAbs ≤ 2^b ∧ (flatten R C k).den ≤ 2^b := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [flatten,Fin.addCases_left] using hr (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    · simpa only [flatten,Fin.addCases_right] using hc (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨hcost,hden,hnum⟩ := encode_budget (flatten R C) b h
  exact ⟨hcost,denominator_positive _,hden,hnum,
    fun i j => (coordinate_exact _ (rowIndex i j)).trans (flatten_row R C i j),
    fun i j => (coordinate_exact _ (colIndex i j)).trans (flatten_col R C i j)⟩

theorem integer_unit {k : ℕ} (X : Fin k → ℚ) (h : ∀ i, 0 ≤ X i ∧ X i ≤ 1) (i : Fin k) :
    0 ≤ (encode X).value.2[i] ∧ (encode X).value.2[i] ≤ ((encode X).value.1:ℤ) := by
  have pos : (0:ℚ) < (encode X).value.1 := by exact_mod_cast denominator_positive X
  have key := coordinate_exact X i
  obtain ⟨hl,hu⟩ := h i
  rw [← key] at hl hu
  have hlo := (le_div_iff₀ pos).mp hl
  have hup := (div_le_iff₀ pos).mp hu
  simp only [zero_mul,one_mul] at hlo hup
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hup⟩

end Feedback.HostInputCost

