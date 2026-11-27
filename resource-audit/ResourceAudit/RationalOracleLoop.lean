import Feedback.ExecutableQuery
import ResourceAudit.RationalGridState
import ResourceAudit.DeterministicExit
import ResourceAudit.OracleLift

/-! Executable sequential rational client of a paired saddle LP oracle.
The answer branch calls the deterministic rational repair. A continuation
carries the feedback from the same first LP into precisely one grid update.
The mathematical solver argument may be instantiated by any exact LP
implementation supplying the rational certificate fields. -/
namespace Feedback.RationalOracleLoop

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
abbrev Profile (m n : ℕ) := (Fin m → ℚ) × (Fin n → ℚ)
abbrev Query (m n : ℕ) := OracleLift.Solve (Fin m ⊕ Fin m) (Fin n)
variable (R C : Fin m → Fin n → ℚ) (O : Query m n)

omit [Nonempty (Fin m)] in
def reply (p : ℚ) (x : Fin m → ℚ) :=
  O (ExecutableQuery.raw p R C x)

omit [Nonempty (Fin m)] in
def firstRow (s : ℚ) (x : Fin m → ℚ) : Fin m → ℚ :=
  ExecutableQuery.feedback s (reply R C O s x).x

/-- The reference query is evaluated only when the earlier two tests failed. -/
def gates (s : ℚ) (x : Fin m → ℚ) : ℕ × (Profile m n ⊕ (Fin m → ℚ)) :=
  let first := reply R C O s x
  if first.v ≤ s then (1,.inl (DeterministicExit.repair s R C x first.y))
  else
    let q := ExecutableQuery.feedback s first.x
    match DeterministicExit.firstPure s R C q with
    | some j => (1,.inl (DeterministicExit.repair s R C q (AlgorithmExit.pureAt j)))
    | none =>
      let second := reply R C O (1/5) q
      if second.v ≤ s*(1-1/5)/(1-s) then (2,.inl (DeterministicExit.repair s R C q second.y))
      else (2,.inr q)

/-- Compute and charge one gate selection per round, with one materialized bank. -/
def scan (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) :
    ℕ → RationalGridState.Bank c m → ℕ × Option (Profile m n)
  | 0, _ => (0,none)
  | fuel+1, bank =>
    let step := gates R C O s (RationalGridState.center c anchor bank)
    match step.2 with
    | .inl xy => (step.1,some xy)
    | .inr q =>
      let next := RationalGridState.update c bank q
      let rest := scan c s anchor fuel next
      (step.1+rest.1,rest.2)

def run (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) :=
  scan R C O c s anchor (ClockRational.stepCount c) (RationalGridState.initial c m)

theorem gates_calls (s : ℚ) (x : Fin m → ℚ) : (gates R C O s x).1 ≤ 2 := by
  dsimp only [gates]
  split
  · norm_num
  · split
    · norm_num
    · split <;> norm_num

theorem scan_calls (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) (fuel : ℕ)
    (b : RationalGridState.Bank c m) : (scan R C O c s anchor fuel b).1 ≤ 2*fuel := by
  induction fuel generalizing b with
  | zero => simp [scan]
  | succ fuel ih =>
    have hb := gates_calls R C O s (RationalGridState.center c anchor b)
    simp only [scan]
    split <;> rename_i xy h
    · exact hb.trans (by omega)
    · exact (Nat.add_le_add hb (ih _)).trans (by omega)

theorem run_calls (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) :
    (run R C O c s anchor).1 ≤ 2*c.T := by
  simpa only [run,ClockRational.stepCount_eq] using
    scan_calls R C O c s anchor (ClockRational.stepCount c) (RationalGridState.initial c m)

end Feedback.RationalOracleLoop


