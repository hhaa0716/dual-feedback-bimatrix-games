import ResourceAudit.BasicLexSaddle
import Mathlib.Data.Nat.Log

/-! A scalar oracle sees only the previously returned rational coordinates.
All computed data are rational and the prefix is stored once per query. -/
namespace Feedback.ScalarTranscript
open BasicSaddle

abbrev Ask (d : ℕ) := (k : Fin d) → (Fin k.val → ℚ) → ℚ

def recover {d : ℕ} (ask : Ask d) (k : ℕ) (hk : k ≤ d) : ℕ × Vector ℚ k :=
  match k with
  | 0 => (0,#v[])
  | t+1 =>
    let old := recover ask t (by omega)
    let value := ask ⟨t,by omega⟩ old.2.get
    (old.1+1,old.2.push value)

def history {d : ℕ} (ask : Ask d) (k : ℕ) (hk : k ≤ d) : Vector ℚ k :=
  (recover ask k hk).2

theorem recover_calls {d : ℕ} (ask : Ask d) (k : ℕ) (hk : k ≤ d) :
    (recover ask k hk).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (recover ask k (by omega)).1+1=k+1
    rw [ih]

theorem history_eq {d : ℕ} (ask : Ask d) (z : Fin d → ℝ)
    (ok : ∀ (k : Fin d) (q : Fin k.val → ℚ), (∀ i, (q i:ℝ) = z ⟨i.val,by omega⟩) →
      (ask k q:ℝ) = z k) (t : ℕ) (ht : t ≤ d) (i : Fin t) :
    ((history ask t ht).get i : ℝ) = z ⟨i.val,by omega⟩ := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    have htd : t < d := by omega
    change (((history ask t (by omega)).push (ask ⟨t,htd⟩ (history ask t (by omega)).get))[i.val] : ℝ) = _
    by_cases h : i.val < t
    · rw [Vector.getElem_push_lt h]
      exact ih (by omega) ⟨i.val,h⟩
    · obtain ⟨j,hj⟩ := i
      change ¬j<t at h
      have eq : j=t := by omega
      subst j
      simp only [Vector.getElem_push_eq]
      exact ok _ _ (fun i => ih (by omega) i)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {d : ℕ}
variable (M : ι → κ → ℚ) (e : Fin d ≃ Var ι κ)

/-- Correctness is required on prefixes produced by exact earlier replies. -/
def Correct (ask : Ask d) : Prop :=
  ∀ v, LexBasic.Correct (feasibleSet M) e v → ∀ (k : Fin d) (q : Fin k.val → ℚ),
    (∀ i, (q i : ℝ) = LexBasic.answer (feasibleSet M) e v ⟨i.val,by omega⟩) →
    ∃ x ∈ LexBasic.face (feasibleSet M) e v k.val, x (e k) = (ask k q : ℝ) ∧
      ∀ y ∈ LexBasic.face (feasibleSet M) e v k.val, (ask k q : ℝ) ≤ y (e k)

theorem history_spec (ask : Ask d) (h : Correct M e ask) :
    let out := history ask d le_rfl
    ∀ i, (out.get i : ℝ) = realCoords (lexSelectWith e M) (e i) := by
  let P := feasibleSet M
  obtain ⟨v,hv⟩ := LexBasic.exists_correct P e (feasible_isCompact _) (feasible_nonempty _)
  have he := (lexSelectWith_spec e M).2 v hv
  have step (k : Fin d) (q : Fin k.val → ℚ)
      (hq : ∀ j, (q j : ℝ) = LexBasic.answer P e v ⟨j.val,by omega⟩) :
      (ask k q : ℝ) = LexBasic.answer P e v k := by
    obtain ⟨y,hy,ey,lo⟩ := hv k
    obtain ⟨x,hx,ex,lo'⟩ := h v hv k q hq
    exact le_antisymm ((lo' y hy).trans_eq ey) ((lo x hx).trans_eq ex)
  dsimp only
  intro i
  rw [he,LexBasic.result_apply]
  exact history_eq ask (LexBasic.answer P e v) step d le_rfl i

/-- Read the two strategy blocks and the value from the computed vector.
References to the abstract saddle occur only in proof fields erased at run time. -/
def solve (ask : Ask d) (h : Correct M e ask) : RationalStage.Saddle M :=
  let out := history ask d le_rfl
  let a := fun j => out.get (e.symm j)
  let x := fun i => a (.inl i)
  let y := fun j => a (.inr (.inl j))
  let v := a (.inr (.inr ()))
  have he (j : Var ι κ) : (a j : ℝ) = realCoords (lexSelectWith e M) j := by
    simpa only [Equiv.apply_symm_apply] using history_spec M e ask h (e.symm j)
  have hx : x = (lexSelectWith e M).x := by
    funext i
    exact Rat.cast_injective (α:=ℝ) (he (.inl i))
  have hy : y = (lexSelectWith e M).y := by
    funext i
    exact Rat.cast_injective (α:=ℝ) (he (.inr (.inl i)))
  have hv : v = (lexSelectWith e M).v := by exact Rat.cast_injective (α:=ℝ) (he (.inr (.inr ())))
  { x := x, y := y, v := v,
    simplex_x := hx.symm ▸ (lexSelectWith e M).simplex_x,
    simplex_y := hy.symm ▸ (lexSelectWith e M).simplex_y,
    primal := by rw [hy,hv]; exact (lexSelectWith e M).primal,
    dual := by rw [hx,hv]; exact (lexSelectWith e M).dual }

theorem solve_eq (ask : Ask d) (h : Correct M e ask) :
    solve M e ask h = lexSelectWith e M := by
  have he (j : Var ι κ) : ((history ask d le_rfl).get (e.symm j) : ℝ) =
      realCoords (lexSelectWith e M) j := by
    simpa only [Equiv.apply_symm_apply] using history_spec M e ask h (e.symm j)
  have hx : (solve M e ask h).x = (lexSelectWith e M).x := by
    funext i
    exact Rat.cast_injective (α:=ℝ) (he (.inl i))
  have hy : (solve M e ask h).y = (lexSelectWith e M).y := by
    funext j
    exact Rat.cast_injective (α:=ℝ) (he (.inr (.inl j)))
  have hv : (solve M e ask h).v = (lexSelectWith e M).v := by
    exact Rat.cast_injective (α:=ℝ) (he (.inr (.inr ())))
  generalize hp : solve M e ask h = p at *
  generalize hz : lexSelectWith e M = z at *
  cases p
  cases z
  simp_all

end Feedback.ScalarTranscript
