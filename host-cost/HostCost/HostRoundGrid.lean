import HostCost.HostRoundCenter
import HostCost.HostInitialGrid
import HostCost.HostControl
import HostCost.HostGridWidths

/-! Controller-facing center and bank-update kernels. The stored grid denominator
and clock table are supplied once by setup. Every subsequent update reads their
cached values and the first LP's common-denominator feedback. -/
namespace Feedback.HostRoundGrid
open ApproximateGrid ApproximateRun HostEndpointCost HostGridBridge ApproximateMeter
open scoped BigOperators

variable {m : ℕ}

def carry {c : Clock} (tab : HostClockTable.Table c) (D : ℕ)
    (u : Counts c m) (q : Strategy m) : Charged (Counts c m) :=
  let result := HostGridCost.round D q.den.toNat tab.steps tab.rates u (q.nums.map Int.toNat)
  ⟨naturalBank result.value,result.ticks⟩

theorem carry_correct [NeZero m] (c : Clock) {D : ℕ} {tab : HostClockTable.Table c}
    (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (u : Counts c m) (q : Strategy m) (hq : HostCandidateCost.Valid q) (b : Bank m)
    (hu : Represents c u b) :
    Represents c (carry tab D u q).value (update c b (mixedRow q hq)) := by
  subst tab
  rw [show qD c m = _ from (HostClockTable.grid_value c m).symm] at hD
  subst D
  have pos := hq.den_pos
  exact (scheduled_round_correct c q.den.toNat (by omega) u (q.nums.map Int.toNat) b
    (mixedRow q hq) hu (natural_rep q hq)).1

theorem carry_spec [NeZero m] (c : Clock) (d f : ℕ) (hm : m ≤ 2^d)
    {D : ℕ} {tab : HostClockTable.Table c}
    (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (u : Counts c m) (hu : BankOK c u) (q : Strategy m)
    (hq : HostCandidateCost.Valid q) (hf : q.den ≤ (2:ℤ)^f) :
    HostControl.Spec (BankOK c)
      (c.K*((6*m*m+13*m+1)*(2*HostClockTable.fixedBits c+2*d+f+2)^2)) (carry tab D u q) := by
  obtain ⟨b,hb⟩ := hu
  refine ⟨⟨_,carry_correct c hD htab u q hq b hb⟩, ?_⟩
  subst tab
  rw [show qD c m = _ from (HostClockTable.grid_value c m).symm] at hD
  subst D
  have pos := hq.den_pos
  have hn : q.den.toNat ≤ 2^f := by
    have h : (q.den.toNat : ℤ) ≤ (2:ℤ)^f := by
      rwa [Int.toNat_of_nonneg pos.le]
    exact_mod_cast h
  exact scheduled_round_charge c q.den.toNat d f (by omega) hm hn u (q.nums.map Int.toNat)
    b (mixedRow q hq) hb (natural_rep q hq)

theorem initialize_bankOK [NeZero m] (c : Clock) (D : ℕ) (hd : D = qD c m) :
    BankOK c (HostInitialGrid.start c m D).value :=
  ⟨initialBank,HostInitialGrid.start_rep c m D hd⟩

theorem bank_storage_width [NeZero m] (c : Clock) (d : ℕ) (hm : m ≤ 2^d)
    (u : Counts c m) (hu : BankOK c u) (k : Fin c.K) (i : Fin m) :
    ApproximatePrimitives.bits (u[k][i] : ℤ) ≤ HostClockTable.fixedBits c+d+2 := by
  obtain ⟨b,hb⟩ := hu
  have hd : 0 < qD c m := qD_eq c m ▸ c.D_pos (NeZero.pos m)
  have h := (counts_invariant hd _ _ (hb k)).2 i
  have bound := HostClockTable.grid_bound c m d hm
  rw [HostClockTable.grid_value] at bound
  exact ApproximatePrimitives.bitsBound _ _ (h.trans bound)

end Feedback.HostRoundGrid
