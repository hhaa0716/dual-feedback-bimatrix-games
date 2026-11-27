import HostCost.HostPhysicalRoundRefine
import HostCost.HostPhysicalBounds
import HostCost.HostOutput

/-! Execute a filter from its public arguments, including the one-time clock
and grid initialization. All round counts and return values come from the
same execution that supplies the operand charges. -/
namespace Feedback.HostFilterExecution
open ApproximateRun ApproximateGrid HostEndpointCost HostClockTable HostPhysicalRound

set_option compiler.extract_closed false
variable {m n : ℕ} [NeZero m] [NeZero n]

def run (c : Clock) (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m) :
    HostControl.Run (Strategy m × Strategy n) :=
  let tab := build c
  let z := HostInitialGrid.prepare tab.value m
  let k := kernels c tab.value z.value.1 R C H anchor
  let b := HostControl.loop k tab.value.steps z.value.2
  { b with ticks := tab.ticks + z.ticks + b.ticks }

theorem correct (c : Clock) (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m)
    (g : Game m n) (ha : HostCandidateCost.Valid anchor) (hH : 0 < H)
    (hR : HostCandidateCost.table R H = g.R) (hC : HostCandidateCost.table C H = g.C) :
    (run c R C H anchor).result.map HostPhysicalRoundRefine.readPair =
      ApproximateRun.filter g c (HostRoundGrid.mixedRow anchor ha) := by
  let tab := (build c).value
  let z := HostInitialGrid.prepare tab m
  change (HostControl.loop (kernels c tab z.value.1 R C H anchor) tab.steps z.value.2).result.map _ = _
  have hsteps : tab.steps = qT c := build_steps c
  rw [hsteps]
  exact HostPhysicalRoundRefine.filter_refines c tab z.value.1 R C H anchor g
    (HostInitialGrid.initialize_correct c m).1 rfl ha hH hR hC

def setup (c : Clock) (m d : ℕ) : ℕ :=
  (c.K+5)*(fixedBits c+2)^2+(fixedBits c+d+2)^2+m*(d+2)

theorem resources (c : Clock) (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m)
    (L B d : ℕ) (hm : m+m ≤ L) (hn : n ≤ L) (hm' : m ≤ 2^d) (hK : c.K ≤ 2^B)
    (bd : qD c m ≤ 2^B) (hA : StrategyOK B anchor) (hH : 0 < H) (bH : H ≤ (2:ℤ)^B)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H) :
    let b := run c R C H anchor
    (∀ p, b.result = some p → HostOutput.Between p (5*rowWidth L B)) ∧
      b.visits ≤ c.T ∧ b.ticks ≤ setup c m d+1+b.visits*((limits c m n L B d).round+1) := by
  let tab := build c
  let z := HostInitialGrid.prepare tab.value m
  let k := kernels c tab.value z.value.1 R C H anchor
  let b := HostControl.loop k tab.value.steps z.value.2
  have hD : z.value.1 = qD c m := (HostInitialGrid.initialize_correct c m).1
  have Hk := localBounds c tab.value z.value.1 R C H anchor L B d rfl hD
    hm hn hm' hK (by rwa [hD]) hA hH bH hR hC
  have hb : (valid c m n L B).bank z.value.2 :=
    ⟨initialBank,(HostInitialGrid.initialize_correct c m).2.2⟩
  obtain ⟨hout,hvis,_,_,_,_,ht⟩ := HostControl.loop_bounds k (valid c m n L B)
    (limits c m n L B d) Hk tab.value.steps z.value.2 hb
  have hsteps : tab.value.steps = c.T := (build_steps c).trans (qT_eq c)
  have init := (HostInitialGrid.initialize_budget c m d hm').1
  have small : max (fixedBits c) d + 2 ≤ fixedBits c+d+2 := by omega
  have init' : z.ticks ≤ (fixedBits c+d+2)^2+m*(d+2) :=
    init.trans (Nat.add_le_add_right (Nat.pow_le_pow_left small 2) _)
  have hh : tab.ticks + z.ticks ≤ setup c m d := by
    simpa only [setup,Nat.add_assoc] using Nat.add_le_add (build_ticks c) init'
  change (∀ p, b.result = some p → _) ∧ b.visits ≤ _ ∧ tab.ticks+z.ticks+b.ticks ≤ _
  exact ⟨hout,hvis.trans hsteps.le,(Nat.add_le_add hh ht).trans_eq (Nat.add_assoc _ _ _).symm⟩

end Feedback.HostFilterExecution
