import ResourceAudit.BasicSaddle
import ResourceAudit.LexBasic

/-! Exact LP value queries can recover a basic saddle by coordinate
minimization. All constraint right-hand sides introduced during this
recovery are coordinates of the same extreme point of the original LP. -/
noncomputable section
open scoped BigOperators
open Set Fintype
namespace Feedback.BasicSaddle

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

def feasibleSet (M : ι → κ → ℚ) : Set (Var ι κ → ℝ) :=
  {z | Feasible (fun i j => (M i j : ℝ)) z}

omit [Nonempty ι] [Nonempty κ] in
/-- Each value query uses the original saddle LP rows plus one coordinate
equality per previous answer. An equality is two scalar inequalities. -/
theorem query_constraints [DecidableEq ι] [DecidableEq κ] (M : ι → κ → ℚ)
    {d : ℕ} (e : Fin d ≃ Var ι κ) (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ)
    (k : Fin d) (x : Var ι κ → ℝ) :
    x ∈ LexBasic.face (feasibleSet M) e v k.val ↔
    (∀ r, (∑ c, (coeff M r c : ℝ) * x c) ≤ (rhs r : ℝ)) ∧
    ∀ i : Fin d, i.val < k.val → x (e i) = LexBasic.answer (feasibleSet M) e v i := by
  rw [LexBasic.mem_face_iff]
  exact and_congr (inequalities_iff M x) Iff.rfl

/-- For any correct stream of exact coordinate minima, all replies share a
common bounded denominator with the returned primal/dual pair and value.
Here the i-th feasible domain fixes precisely the first i coordinates. -/
theorem lex_saddle_encoding (M : ι → κ → ℚ) (b : ℕ) (hM : ∀ i j, Fits b (M i j))
    {d : ℕ} (e : Fin d ≃ Var ι κ)
    (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ)
    (hv : LexBasic.Correct (feasibleSet M) e v) :
    let E := exponent (card ι) (card κ) b
    ∃ s : RationalStage.Saddle M, IsBasic s ∧ Encoded E s ∧
      ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2:ℤ)^E ∧ ∃ N : Var ι κ → ℤ,
      (∀ c, |N c| ≤ (2:ℤ)^E) ∧
      (∀ c, realCoords s c = (N c:ℝ)/D) ∧
      ∀ i : Fin d, LexBasic.answer (feasibleSet M) e v i = (N (e i):ℝ)/D := by
  let P := feasibleSet M
  let z := LexBasic.result P e v
  have hz : z ∈ P.extremePoints ℝ :=
    LexBasic.result_extreme P e v (feasible_nonempty _) hv
  obtain ⟨s,hs,hbasic⟩ := saddle_of_extreme M z hz
  obtain ⟨D,hD,hd,N,hN,he⟩ := extreme_encoding M b hM hz
  refine ⟨s,hbasic,basic_encoding M b hM s hbasic,D,hD,hd,N,hN,?_,?_⟩
  · intro c
    rw [hs]
    exact (congrFun he c).symm
  · intro i
    change LexBasic.answer P e v i = _
    rw [← LexBasic.result_apply P e v i]
    exact (congrFun he (e i)).symm

theorem exists_lex_output {d : ℕ} (e : Fin d ≃ Var ι κ) (M : ι → κ → ℚ) :
    ∃ s : RationalStage.Saddle M, IsBasic s ∧
      ∀ v, LexBasic.Correct (feasibleSet M) e v →
        realCoords s = LexBasic.result (feasibleSet M) e v := by
  let P := feasibleSet M
  have hn : P.Nonempty := feasible_nonempty _
  obtain ⟨w,hw⟩ := LexBasic.exists_correct P e (feasible_isCompact _) hn
  have hx := LexBasic.result_extreme P e w hn hw
  obtain ⟨s,hs,hb⟩ := saddle_of_extreme M _ hx
  exact ⟨s,hb, fun v hv => hs.trans (LexBasic.result_independent P e w v hn hw hv)⟩

/-- The exact selector implemented by coordinate minimization in the given
order. This permits a fixed concrete ordering of rows, columns, and value. -/
def lexSelectWith {d : ℕ} (e : Fin d ≃ Var ι κ) (M : ι → κ → ℚ) : RationalStage.Saddle M :=
  Classical.choose (exists_lex_output e M)

theorem lexSelectWith_spec {d : ℕ} (e : Fin d ≃ Var ι κ) (M : ι → κ → ℚ) :
    IsBasic (lexSelectWith e M) ∧
    ∀ v, LexBasic.Correct (feasibleSet M) e v →
        realCoords (lexSelectWith e M) = LexBasic.result (feasibleSet M) e v :=
  Classical.choose_spec (exists_lex_output e M)

theorem lexSelectWith_encoding {d : ℕ} (e : Fin d ≃ Var ι κ) (M : ι → κ → ℚ)
    (b : ℕ) (hM : ∀ i j, Fits b (M i j)) :
    Encoded (exponent (card ι) (card κ) b) (lexSelectWith e M) :=
  basic_encoding M b hM _ (lexSelectWith_spec e M).1

/-- Explicit concatenation of the row block, column block and scalar value.
For a kite LP take the row enumeration to be finSumFinEquiv.symm. -/
def coordinateOrder {m n : ℕ} (rows : Fin m ≃ ι) (cols : Fin n ≃ κ) :
    Fin (m+(n+1)) ≃ Var ι κ :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr rows
    (finSumFinEquiv.symm.trans (Equiv.sumCongr cols finOneEquiv)))

/-- One fixed ordering can be used for all matrices of the same shape. -/
def lexSelect (M : ι → κ → ℚ) : RationalStage.Saddle M :=
  lexSelectWith (Fintype.equivFin (Var ι κ)).symm M

theorem lexSelect_encoding (M : ι → κ → ℚ) (b : ℕ) (hM : ∀ i j, Fits b (M i j)) :
    Encoded (exponent (card ι) (card κ) b) (lexSelect M) :=
  lexSelectWith_encoding _ M b hM

#print axioms lexSelectWith_spec
#print axioms lexSelect_encoding
#print axioms lex_saddle_encoding

end Feedback.BasicSaddle





