import HostCost.HostGridBridge
import HostCost.HostClockTable

/-! Initialization of the persistent grid bank. The returned pair retains
the denominator computed from the clock table. The count row is constructed
once from metered index comparisons, then shared among all K branches. -/
namespace Feedback.HostInitialGrid
open ApproximateMeter ApproximatePrimitives HostGridBridge
open scoped BigOperators
set_option compiler.extract_closed false

private def coordinate {m : ℕ} (D : ℕ) (i : Fin m) : Charged ℕ :=
  let flag := op .eq i.val 0
  let value := match flag.value with
    | .ofNat 0 => 0
    | _ => D
  ⟨value,flag.ticks⟩

private theorem coordinate_value {m : ℕ} (D : ℕ) (i : Fin m) :
    (coordinate D i).value = if i.val=0 then D else 0 := by
  by_cases h : i.val=0
  · simp [coordinate, op, eval, h]
  · simp [coordinate, op, eval, h]
    rfl

/-- Initialize with a denominator already present in the host state. -/
def start (c : Clock) (m D : ℕ) : Charged (Counts c m) :=
  let row := HostGridCost.collect (fun i : Fin m => coordinate D i)
  ⟨Vector.replicate c.K row.value, row.ticks⟩

theorem start_get (c : Clock) (m D : ℕ) (k : Fin c.K) (i : Fin m) :
    (start c m D).value[k][i] = if i.val=0 then D else 0 := by
  simp [start, HostGridCost.collect, coordinate_value]

theorem start_eq (c : Clock) (m D : ℕ) (hD : D=ApproximateGrid.qD c m) :
    (start c m D).value = startCounts c m := by
  subst D
  apply Vector.ext
  intro k hk
  apply Vector.ext
  intro i hi
  have hv := start_get c m (ApproximateGrid.qD c m) ⟨k,hk⟩ ⟨i,hi⟩
  simpa [startCounts] using hv

theorem start_rep (c : Clock) (m D : ℕ) [NeZero m] (hD : D=ApproximateGrid.qD c m) :
    Represents c (start c m D).value ApproximateRun.initialBank := by
  rw [start_eq c m D hD]
  exact initial_rep c

theorem start_ticks_eq (c : Clock) (m D : ℕ) :
    (start c m D).ticks = ∑ i : Fin m, cost .eq (i.val : ℤ) 0 := by
  simp [start, HostGridCost.collect, coordinate, op, Vector.map_ofFn, Vector.toList_ofFn,
    List.sum_ofFn, Function.comp_def]

theorem start_ticks (c : Clock) (m D b : ℕ) (hm : m ≤ 2^b) :
    (start c m D).ticks ≤ m*(b+2) := by
  rw [start_ticks_eq]
  calc
    _ ≤ ∑ _i : Fin m, (b+2) := Finset.sum_le_sum (fun (i : Fin m) _ => by
      change max (bits (i.val:ℤ)) (bits 0) ≤ b+2
      exact max_le (bitsBound _ _ (i.isLt.le.trans hm)) (bitsBound _ _ (Nat.zero_le _)))
    _ = _ := by simp

theorem start_width (c : Clock) (m D b : ℕ) (hd : D ≤ 2^b)
    (k : Fin c.K) (i : Fin m) :
    bits ((start c m D).value[k][i] : ℤ) ≤ b+2 := by
  rw [start_get]
  split
  · exact bitsBound _ _ hd
  · exact bitsBound _ _ (Nat.zero_le _)

/-- Optional combined path: compute D once, returning it with the state for
later updates. Constructing the fixed clock table is charged by its producer. -/
def prepare {c : Clock} (table : HostClockTable.Table c) (m : ℕ) :
    Charged (ℕ × Counts c m) :=
  let d := HostClockTable.grid table m
  let bank := start c m d.value
  ⟨(d.value,bank.value), d.ticks+bank.ticks⟩

theorem initialize_correct (c : Clock) (m : ℕ) [NeZero m] :
    (prepare (HostClockTable.build c).value m).value.1 = ApproximateGrid.qD c m ∧
    (prepare (HostClockTable.build c).value m).value.2 = startCounts c m ∧
    Represents c (prepare (HostClockTable.build c).value m).value.2 ApproximateRun.initialBank := by
  have hd := HostClockTable.grid_value c m
  exact ⟨hd, start_eq c m _ hd, start_rep c m _ hd⟩

theorem initialize_budget (c : Clock) (m b : ℕ) (hm : m ≤ 2^b) :
    (prepare (HostClockTable.build c).value m).ticks ≤
      (max (HostClockTable.fixedBits c) b+2)^2+m*(b+2) ∧
    bits ((prepare (HostClockTable.build c).value m).value.1 : ℤ) ≤ HostClockTable.fixedBits c+b+2 ∧
    ∀ (k : Fin c.K) (i : Fin m), bits ((prepare (HostClockTable.build c).value m).value.2[k][i] : ℤ)
      ≤ HostClockTable.fixedBits c+b+2 := by
  have hd := HostClockTable.grid_bound c m b hm
  exact ⟨Nat.add_le_add (HostClockTable.grid_ticks c m b hm) (start_ticks c m _ b hm),
    bitsBound _ _ hd, fun k i => start_width c m _ _ hd k i⟩

end Feedback.HostInitialGrid
