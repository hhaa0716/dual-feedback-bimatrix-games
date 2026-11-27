import Feedback.RationalStage

/-! A bounded-coefficient linear formulation of the joint saddle problem.
Its variable vector includes both mixed strategies and their common value. -/
noncomputable section
open scoped BigOperators
namespace Feedback.BasicSaddle

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Var (ι κ : Type*) := ι ⊕ κ ⊕ Unit
abbrev Constraint (ι κ : Type*) := (ι ⊕ κ) ⊕ ((Bool ⊕ Bool) ⊕ (ι ⊕ κ))

def coeff [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ) :
    Constraint ι κ → Var ι κ → ℚ
  | .inl (.inl i) => Sum.elim (fun k => if k = i then -1 else 0) (fun _ => 0)
  | .inl (.inr j) => Sum.elim (fun _ => 0) (Sum.elim (fun k => if k = j then -1 else 0) (fun _ => 0))
  | .inr (.inl (.inl t)) => Sum.elim (fun _ => if t then 1 else -1) (fun _ => 0)
  | .inr (.inl (.inr t)) => Sum.elim (fun _ => 0) (Sum.elim (fun _ => if t then 1 else -1) (fun _ => 0))
  | .inr (.inr (.inl i)) => Sum.elim (fun _ => 0) (Sum.elim (M i) (fun _ => -1))
  | .inr (.inr (.inr j)) => Sum.elim (fun i => -(M i j)) (Sum.elim (fun _ => 0) (fun _ => 1))

def rhs : Constraint ι κ → ℚ
  | .inr (.inl (.inl t)) | .inr (.inl (.inr t)) => if t then 1 else -1
  | _ => 0

def Fits (b : ℕ) (q : ℚ) : Prop := |q.num| ≤ (2:ℤ)^b ∧ q.den ≤ 2^b

private theorem fits_zero (b : ℕ) : Fits b 0 := by
  constructor
  · change 0 ≤ (2:ℤ)^b
    positivity
  · change 1 ≤ (2:ℕ)^b
    exact one_le_pow₀ (by norm_num)

private theorem fits_one (b : ℕ) : Fits b 1 := by
  constructor
  · change 1 ≤ (2:ℤ)^b
    exact one_le_pow₀ (by norm_num)
  · change 1 ≤ (2:ℕ)^b
    exact one_le_pow₀ (by norm_num)

private theorem fits_neg {b : ℕ} {q : ℚ} (hq : Fits b q) : Fits b (-q) := by
  simpa only [Fits, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, abs_neg] using hq

omit [Fintype ι] [Fintype κ] in
theorem coeff_fits [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ) (b : ℕ)
    (hM : ∀ i j, Fits b (M i j)) (r : Constraint ι κ) (c : Var ι κ) : Fits b (coeff M r c) := by
  rcases r with ((i|j)|((u|v)|(i|j))) <;> rcases c with (k|(l|w)) <;>
    simp only [coeff, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
    first | exact fits_zero b | exact fits_one b | exact hM _ _ | exact fits_neg (fits_one b) | exact fits_neg (hM _ _)

omit [Fintype ι] [Fintype κ] in
theorem rhs_fits (b : ℕ) (r : Constraint ι κ) : Fits b (rhs r) := by
  rcases r with ((i|j)|((u|v)|(i|j))) <;> simp only [rhs] <;> (try split_ifs) <;>
    first | exact fits_zero b | exact fits_one b

theorem inequalities_iff [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ) (z : Var ι κ → ℝ) :
    ((fun i => z (.inl i)) ∈ stdSimplex ℝ ι ∧
      (fun j => z (.inr (.inl j))) ∈ stdSimplex ℝ κ ∧
      (∀ i, (∑ j, (M i j : ℝ) * z (.inr (.inl j))) ≤ z (.inr (.inr ()))) ∧
      ∀ j, z (.inr (.inr ())) ≤ ∑ i, z (.inl i) * (M i j : ℝ)) ↔
      ∀ r, (∑ c, (coeff M r c : ℝ) * z c) ≤ (rhs r : ℝ) := by
  let ok (r : Constraint ι κ) := (∑ c, (coeff M r c : ℝ) * z c) ≤ (rhs r : ℝ)
  have x0 (i : ι) : ok (.inl (.inl i)) ↔ 0 ≤ z (.inl i) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, apply_ite (fun q : ℚ => (q:ℝ)), ite_mul]
  have y0 (j : κ) : ok (.inl (.inr j)) ↔ 0 ≤ z (.inr (.inl j)) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, apply_ite (fun q : ℚ => (q:ℝ)), ite_mul]
  have xU : ok (.inr (.inl (.inl true))) ↔ (∑ i, z (.inl i)) ≤ 1 := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type]
  have xL : ok (.inr (.inl (.inl false))) ↔ 1 ≤ (∑ i, z (.inl i)) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have yU : ok (.inr (.inl (.inr true))) ↔ (∑ j, z (.inr (.inl j))) ≤ 1 := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type]
  have yL : ok (.inr (.inl (.inr false))) ↔ 1 ≤ (∑ j, z (.inr (.inl j))) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have primal (i : ι) : ok (.inr (.inr (.inl i))) ↔
      (∑ j, (M i j : ℝ) * z (.inr (.inl j))) ≤ z (.inr (.inr ())) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, ← sub_eq_add_neg]
  have dual (j : κ) : ok (.inr (.inr (.inr j))) ↔
      z (.inr (.inr ())) ≤ ∑ i, z (.inl i) * (M i j : ℝ) := by
    simp [ok, coeff, rhs, Fintype.sum_sum_type, Finset.sum_neg_distrib, mul_comm,
      ← sub_eq_neg_add]
  constructor
  · rintro ⟨hx,hy,hp,hd⟩ ((i|j)|((u|v)|(i|j)))
    · exact (x0 i).2 (hx.1 i)
    · exact (y0 j).2 (hy.1 j)
    · cases u
      · exact xL.2 hx.2.ge
      · exact xU.2 hx.2.le
    · cases v
      · exact yL.2 hy.2.ge
      · exact yU.2 hy.2.le
    · exact (primal i).2 (hp i)
    · exact (dual j).2 (hd j)
  · intro all
    exact ⟨⟨fun i => (x0 i).1 (all _), le_antisymm (xU.1 (all _)) (xL.1 (all _))⟩,
      ⟨fun j => (y0 j).1 (all _), le_antisymm (yU.1 (all _)) (yL.1 (all _))⟩,
      fun i => (primal i).1 (all _), fun j => (dual j).1 (all _)⟩

end Feedback.BasicSaddle


