import Feedback.ApproximateCache
import Feedback.ApproximateDigitCost
import Feedback.ApproximateRoundMeter

/-! Cached implementation of the rational oracle. Construct both output
strategies by reading its single final cache. -/
namespace Feedback.ApproximateCache
open ApproximateLP Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

def finalCache (A : Fin m → Fin n → ℚ) (N : ℕ) : Cache m n :=
  let K := 6*N
  let table := ApproximateDigitCost.compile A K
  (ApproximateRoundMeter.execute (ApproximateDigitCost.read table) (m*K^2)).value

theorem finalCache_eq (A : Fin m → Fin n → ℚ) (N : ℕ) :
    finalCache A N = run (digits A (6*N)) (m*(6*N)^2) := by
  unfold finalCache
  rw [ApproximateRoundMeter.execute_value,
    show ApproximateDigitCost.read (ApproximateDigitCost.compile A (6*N)) =
      digits A (6*N) from funext (fun i => funext (fun j => ApproximateDigitCost.digits_correct A _ i j))]

def readX (c : Cache m n) (T : ℕ) : Vector ℚ m :=
  let d := c.denominator * T
  Vector.ofFn (fun i => (c.numerators[i] : ℚ)/d)

def readY (c : Cache m n) (T : ℕ) : Vector ℚ n :=
  Vector.ofFn (fun j => (c.counts[j] : ℚ)/T)

theorem read_final (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N) :
    let c := finalCache A N
    let T := m*(6*N)^2
    let g := digits A (6*N)
    (fun i : Fin m => (readX c T)[i]) = meanRow g T ∧
    (fun j : Fin n => (readY c T)[j]) = meanCol g T := by
  dsimp only
  rw [finalCache_eq]
  have hm : 0 < m := NeZero.pos m
  have hT : 0 < m*(6*N)^2 := by positivity
  obtain ⟨hx,hy⟩ := readout_equivalent (digits A (6*N)) hT
  exact ⟨funext fun i => by simpa [readX] using hx i, funext fun j => by simpa [readY] using hy j⟩

private theorem andRec_apply {a b : Prop} {D : Sort*} (f : a → b → D) (h : a ∧ b) :
    And.rec (motive := fun _ => D) f h = f h.1 h.2 := by
  cases h
  rfl

/-- Expose the four data fields of the reference certificate after
eliminating its simplex proof. -/
private theorem solve_fields (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    let g := digits A (6*N)
    let T := m*(6*N)^2
    let z := solve A N hN ha
    z.x = meanRow g T ∧ z.y = meanCol g T ∧
    z.lower = univ.inf' univ_nonempty (fun j => ∑ i, meanRow g T i * A i j) ∧
    z.upper = univ.sup' univ_nonempty (fun i => ∑ j, A i j * meanCol g T j) := by
  dsimp only
  simp [solve, andRec_apply]

def solveCached (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : Certificate A (1/(N:ℚ)) := by
  let c := finalCache A N
  let T := m*(6*N)^2
  let xv := readX c T
  let yv := readY c T
  let x := fun i : Fin m => xv[i]
  let y := fun j : Fin n => yv[j]
  let r := fun i => ∑ j, A i j * y j
  let v := fun j => ∑ i, x i * A i j
  have H := read_final A N hN
  have hx : x = meanRow (digits A (6*N)) T := H.1
  have hy : y = meanCol (digits A (6*N)) T := H.2
  let z := solve A N hN ha
  have fields := solve_fields A N hN ha
  have eqx : x = z.x := hx.trans fields.1.symm
  have eqy : y = z.y := hy.trans fields.2.1.symm
  refine ⟨x, y, ?_, ?_, ?_, ?_, univ.inf' univ_nonempty v, univ.sup' univ_nonempty r,
    fun i => le_sup' r (mem_univ i), fun j => inf'_le v (mem_univ j), ?_⟩
  · rw [eqx]; exact z.x_nonneg
  · rw [eqx]; exact z.x_sum
  · rw [eqy]; exact z.y_nonneg
  · rw [eqy]; exact z.y_sum
  · dsimp only [r,v]
    rw [hx,hy,← fields.2.2.2,← fields.2.2.1]
    exact z.gap

private theorem certificate_ext {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → κ → ℚ} {ε : ℚ} (z w : Certificate A ε) (hx : z.x = w.x) (hy : z.y = w.y)
    (hl : z.lower = w.lower) (hu : z.upper = w.upper) : z = w := by
  cases z
  cases w
  simp_all

theorem solveCached_eq_solve (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : solveCached A N hN ha = solve A N hN ha := by
  obtain ⟨hx,hy⟩ := read_final A N hN
  obtain ⟨h₁,h₂,hl,hu⟩ := solve_fields A N hN ha
  apply certificate_ext
  · exact hx.trans h₁.symm
  · exact hy.trans h₂.symm
  · change univ.inf' univ_nonempty
      (fun j => ∑ i, (fun k : Fin m => (readX (finalCache A N) (m*(6*N)^2))[k]) i * A i j) = _
    rw [hx]
    exact hl.symm
  · change univ.sup' univ_nonempty
      (fun i => ∑ j, A i j * (fun k : Fin n => (readY (finalCache A N) (m*(6*N)^2))[k]) j) = _
    rw [hy]
    exact hu.symm

#print axioms solveCached_eq_solve

end Feedback.ApproximateCache

