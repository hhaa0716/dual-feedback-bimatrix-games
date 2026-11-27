import ResourceAudit.BasicLexSaddle

/-! The finite rational data of the ordinary LP queries used to recover a
basic saddle. At stage k there are two new inequalities for each one of
the k preceding rational answers. The objective is minimized. -/
open scoped BigOperators
namespace Feedback.ValueOraclePrefix

open BasicSaddle

variable {ι κ : Type*} {d : ℕ}

abbrev Row (ι κ : Type*) (t : ℕ) := Constraint ι κ ⊕ (Fin t × Bool)

def prefixIndex (k : Fin d) (l : Fin k.val) : Fin d := ⟨l.val, l.isLt.trans k.isLt⟩

private def unitRow {δ : Type*} [DecidableEq δ] (j : δ) (positive : Bool) (c : δ) : ℚ :=
  if c = j then (if positive then 1 else -1) else 0

def coeff [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ)
    (e : Fin d ≃ Var ι κ) (k : Fin d) : Row ι κ k.val → Var ι κ → ℚ
  | .inl r => BasicSaddle.coeff M r
  | .inr (l,t) => unitRow (e (prefixIndex k l)) t

def rhs {t : ℕ} (q : Fin t → ℚ) : Row ι κ t → ℚ
  | .inl r => BasicSaddle.rhs r
  | .inr (l,positive) => if positive then q l else -q l

def objective [DecidableEq ι] [DecidableEq κ] (e : Fin d ≃ Var ι κ) (k : Fin d) :
    Var ι κ → ℚ :=
  unitRow (e k) true

/-- A maximization-only solver is given the negative unit objective. -/
def directionObjective [DecidableEq ι] [DecidableEq κ] (maximize : Bool)
    (e : Fin d ≃ Var ι κ) (k : Fin d) : Var ι κ → ℚ :=
  unitRow (e k) (!maximize)

private theorem unit_dot {δ : Type*} [Fintype δ] [DecidableEq δ] (j : δ) (pos : Bool)
    (x : δ → ℝ) : (∑ c, (unitRow j pos c : ℝ)*x c) = if pos then x j else -x j := by
  cases pos <;> simp [unitRow, apply_ite (fun q : ℚ => (q:ℝ)), ite_mul]

theorem objective_dot [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : Fin d ≃ Var ι κ) (k : Fin d) (x : Var ι κ → ℝ) :
    (∑ c, (objective e k c : ℝ)*x c) = x (e k) := unit_dot (e k) true x

theorem direction_dot [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (maximize : Bool) (e : Fin d ≃ Var ι κ) (k : Fin d) (x : Var ι κ → ℝ) :
    (∑ c, (directionObjective maximize e k c : ℝ)*x c) =
      if maximize then -x (e k) else x (e k) := by
  cases maximize <;> exact unit_dot _ _ _

/-- Under either convention, comparisons between two objective values rank
the candidates by the same original coordinate. -/
theorem direction_order [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (maximize : Bool) (e : Fin d ≃ Var ι κ) (k : Fin d) (x y : Var ι κ → ℝ) :
    let f := fun z : Var ι κ → ℝ => ∑ c, (directionObjective maximize e k c : ℝ)*z c
    (if maximize then f y ≤ f x else f x ≤ f y) ↔ x (e k) ≤ y (e k) := by
  dsimp only
  rw [direction_dot maximize e k y, direction_dot maximize e k x]
  cases maximize <;> simp

private theorem unit_fits {δ : Type*} [DecidableEq δ] (j : δ) (t : Bool) (b : ℕ) (c : δ) :
    Fits b (unitRow j t c) := by
  have h0 : Fits b 0 := by
    constructor
    · change 0 ≤ (2:ℤ)^b
      positivity
    · exact one_le_pow₀ (by norm_num)
  have h1 : Fits b 1 := ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  by_cases h : c = j
  · cases t <;> simpa [unitRow, h, Fits] using h1
  · simpa [unitRow, h] using h0

theorem coeff_fits [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ)
    (e : Fin d ≃ Var ι κ) (k : Fin d) (b : ℕ) (hM : ∀ i j, Fits b (M i j))
    (r : Row ι κ k.val) (c : Var ι κ) : Fits b (coeff M e k r c) := by
  rcases r with r | ⟨l,t⟩
  · exact BasicSaddle.coeff_fits M b hM r c
  · exact unit_fits _ _ _ _

theorem rhs_fits {t : ℕ} (q : Fin t → ℚ) (E : ℕ) (hq : ∀ l, Fits E (q l))
    (r : Row ι κ t) : Fits E (rhs q r) := by
  rcases r with r | ⟨l,t⟩
  · exact BasicSaddle.rhs_fits E r
  · cases t
    · simpa only [rhs, Bool.false_eq_true, if_false, Fits,
        Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, abs_neg] using hq l
    · exact hq l

theorem objective_fits [DecidableEq ι] [DecidableEq κ]
    (e : Fin d ≃ Var ι κ) (k : Fin d) (B : ℕ) (c : Var ι κ) : Fits B (objective e k c) :=
  unit_fits _ _ _ _

theorem direction_fits [DecidableEq ι] [DecidableEq κ] (maximize : Bool)
    (e : Fin d ≃ Var ι κ) (k : Fin d) (B : ℕ) (c : Var ι κ) :
    Fits B (directionObjective maximize e k c) := unit_fits _ _ _ _

private theorem fits_mono {x : ℚ} {a b : ℕ} (hab : a ≤ b) (hx : Fits a x) : Fits b x :=
  ⟨hx.1.trans (pow_le_pow_right₀ (by norm_num) hab),
    hx.2.trans (pow_le_pow_right₀ (by norm_num) hab)⟩

/-- All fields of the data sent at this stage admit the same advertised bit width. -/
theorem data_fits [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ)
    (e : Fin d ≃ Var ι κ) (k : Fin d) (q : Fin k.val → ℚ) (b E : ℕ)
    (hM : ∀ i j, Fits b (M i j)) (hq : ∀ l, Fits E (q l)) :
    (∀ r c, Fits (max b E) (coeff M e k r c)) ∧
    (∀ r : Row ι κ k.val, Fits (max b E) (rhs q r)) ∧
    (∀ c, Fits (max b E) (objective e k c)) :=
  ⟨fun r c => fits_mono (le_max_left b E) (coeff_fits M e k b hM r c),
   fun r => fits_mono (le_max_right b E) (rhs_fits q E hq r), objective_fits e k _⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem real_feasible_iff (M : ι → κ → ℚ) (e : Fin d ≃ Var ι κ) (k : Fin d)
    (q : Fin k.val → ℚ) (x : Var ι κ → ℝ) :
    (∀ r : Row ι κ k.val, (∑ c, (coeff M e k r c : ℝ)*x c) ≤ (rhs q r : ℝ)) ↔
    x ∈ feasibleSet M ∧ ∀ l, x (e (prefixIndex k l)) = (q l : ℝ) := by
  constructor
  · intro hall
    constructor
    · exact (inequalities_iff M x).2 (fun r => hall (.inl r))
    · intro l
      have hi := hall (.inr (l,true))
      have lo := hall (.inr (l,false))
      change (∑ c, (unitRow (e (prefixIndex k l)) true c : ℝ) * x c) ≤ (q l:ℝ) at hi
      change (∑ c, (unitRow (e (prefixIndex k l)) false c : ℝ) * x c) ≤ ((-q l : ℚ):ℝ) at lo
      rw [unit_dot] at hi lo
      exact le_antisymm hi (by simpa using lo)
  · rintro ⟨hx,hq⟩ (r | ⟨l,t⟩)
    · exact (inequalities_iff M x).1 hx r
    · change (∑ c, (unitRow (e (prefixIndex k l)) t c : ℝ) * x c) ≤
          ((if t then q l else -q l : ℚ):ℝ)
      rw [unit_dot, hq l]
      cases t <;> simp

/-- For rational answers representing the earlier exact minima, this dense
system presents exactly the prefix feasible domain of the value oracle. -/
theorem real_face_iff (M : ι → κ → ℚ) (e : Fin d ≃ Var ι κ)
    (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ) (k : Fin d) (q : Fin k.val → ℚ)
    (hq : ∀ l, (q l : ℝ) = LexBasic.answer (feasibleSet M) e v (prefixIndex k l))
    (x : Var ι κ → ℝ) :
    (∀ r : Row ι κ k.val, (∑ c, (coeff M e k r c : ℝ)*x c) ≤ (rhs q r : ℝ)) ↔
    x ∈ LexBasic.face (feasibleSet M) e v k.val := by
  rw [real_feasible_iff, LexBasic.mem_face_iff]
  constructor
  · rintro ⟨hx,hs⟩
    refine ⟨hx,fun i hi => ?_⟩
    exact (hs ⟨i.val,hi⟩).trans (hq _)
  · rintro ⟨hx,hs⟩
    exact ⟨hx,fun l => (hs (prefixIndex k l) l.isLt).trans (hq l).symm⟩

#print axioms real_face_iff
#print axioms data_fits
#print axioms objective_dot

end Feedback.ValueOraclePrefix



