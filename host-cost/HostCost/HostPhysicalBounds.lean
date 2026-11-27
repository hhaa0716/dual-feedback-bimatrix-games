import HostCost.HostPhysicalRound
import HostCost.HostPhysicalEndpoint
import HostCost.HostPhysicalLimits

/-! Widths and work of the concrete filter round. Oracle strategy widths
depend only on the listed dimensions at fixed precision. The center width
depends on the original anchor and the persistent grid. -/
namespace Feedback.HostPhysicalRound
open HostEndpointCost HostEndpointOracle HostGridBridge HostRoundGrid
open scoped BigOperators
variable {m n : ℕ}

def StrategyOK {k : ℕ} (b : ℕ) (x : Strategy k) : Prop :=
  HostCandidateCost.Valid x ∧ x.den ≤ (2:ℤ)^b

structure ReplyOK (L B : ℕ) (a : Reply m n) : Prop where
  rowPos : 0 < a.rowDen
  rowDen : a.rowDen ≤ (2:ℤ)^(strategyWidth L)
  low : ∀ i : Fin m, 0 ≤ (lo a)[i]
  high : ∀ i : Fin m, 0 ≤ (hi a)[i]
  mass : (∑ i : Fin m, ((lo a)[i]+(hi a)[i])) = a.rowDen
  col : StrategyOK (strategyWidth L) (column a)
  upper : HostComparison.Bound a.upper (upperWidth L B)

def valid (c : Clock) (m n L B : ℕ) : HostControl.Valid
    (Counts c m) (Strategy m) (Strategy n) (Table m n) (Reply m n) (Strategy m × Strategy n) where
  bank := BankOK c
  row := StrategyOK (rowWidth L B)
  col := StrategyOK (rowWidth L B)
  table v := RawWidth v (endpointWidth L B) ∧ ∀ i j, -1 ≤ flat v i j ∧ flat v i j ≤ 1
  reply := ReplyOK L B
  pair z := StrategyOK (5*rowWidth L B) z.1 ∧ StrategyOK (5*rowWidth L B) z.2

private theorem up {u v : ℕ} (h : u ≤ v) : (2:ℤ)^u ≤ 2^v :=
  pow_le_pow_right₀ (by decide) h

private theorem natAbs_upper {x : ℤ} {W : ℕ} (h : x.natAbs ≤ 2^W) : x ≤ (2:ℤ)^W := by
  have hh : (x.natAbs:ℤ) ≤ (2:ℤ)^W := by exact_mod_cast h
  rw [Int.natCast_natAbs] at hh
  exact (le_abs_self x).trans hh

private theorem weightBounds (j : Bool) :
    0 ≤ (weight j).num ∧ (weight j).num ≤ (weight j).den ∧
    0 < ((weight j).den : ℤ) ∧ ((weight j).den : ℤ) ≤ (2:ℤ)^80 := by
  cases j <;> norm_num [weight,ApproximateGates.p,ApproximateGates.r,ApproximateGates.s]

private theorem thresholdBound (j : Bool) : HostComparison.Bound (HostComparison.fixed (threshold j)) 256 := by
  cases j <;> norm_num [HostComparison.Bound,HostComparison.fixed,threshold,
    ApproximateGates.b,ApproximateGates.p,ApproximateGates.r,ApproximateGates.s,ApproximateGates.δ,
    ApproximateGateData.tol]

theorem localBounds [NeZero m] [NeZero n] (c : Clock) (tab : HostClockTable.Table c) (D : ℕ)
    (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m) (L B d : ℕ)
    (htab : tab = (HostClockTable.build c).value) (hD : D = ApproximateGrid.qD c m)
    (hm : m+m ≤ L) (hn : n ≤ L) (hm' : m ≤ 2^d) (hK : c.K ≤ 2^B)
    (bd : D ≤ 2^B) (hA : StrategyOK B anchor) (hH : 0 < H) (bH : H ≤ (2:ℤ)^B)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H) :
    HostControl.LocalBounds (kernels c tab D R C H anchor) (valid c m n L B)
      (limits c m n L B d) := by
  let X := rowWidth L B
  have small : 80 ≤ X := by dsimp [X,rowWidth]; omega
  have centerSmall : 3*B+2 ≤ X := by dsimp [X,rowWidth]; omega
  have feedSmall : 80+strategyWidth L ≤ X := by dsimp [X,rowWidth]; omega
  have Hsmall : H ≤ (2:ℤ)^X := bH.trans (up (by omega))
  have bweight (j : Bool) := weightBounds j
  have pp : 0 < ApproximateGates.p.num := by rw [HostPhysicalScan.p_parts.1]; norm_num
  have pc : ApproximateGates.p.num < (ApproximateGates.p.den:ℤ) := by
    rw [HostPhysicalScan.p_parts.1,HostPhysicalScan.p_parts.2]; norm_num
  have pd : (ApproximateGates.p.den:ℤ) ≤ (2:ℤ)^80 := by rw [HostPhysicalScan.p_parts.2]; norm_num
  have s0 : 0 ≤ ApproximateGates.s.num := by norm_num [ApproximateGates.s]
  have sd : 0 < (ApproximateGates.s.den:ℤ) := by norm_num [ApproximateGates.s]
  have sc : ApproximateGates.s.num ≤ (ApproximateGates.s.den:ℤ) := by norm_num [ApproximateGates.s]
  have sb : (ApproximateGates.s.den:ℤ) ≤ (2:ℤ)^80 := by norm_num [ApproximateGates.s]
  constructor
  · intro u hu
    subst D
    obtain ⟨hv,hw,ht⟩ := makeCenter_spec c anchor hA.1 u hu B hK bd hA.2
    exact ⟨⟨hv,hw.trans (up centerSmall)⟩,ht⟩
  · intro j x hx
    obtain ⟨hp,hpd,hd,bp⟩ := bweight j
    obtain ⟨hw,ha,ht⟩ := HostPhysicalEndpoint.spec R C H (weight j).num (weight j).den x X
      hH hR hC hx.1 hp hd hpd Hsmall (bp.trans (up small)) hx.2
    exact ⟨⟨hw,ha⟩,ht⟩
  · intro v hv
    obtain ⟨ht,hw,hup⟩ := run_resources v (2^49) L (endpointWidth L B) 52
      (by decide) hv.1 hv.2 (by decide) hm hn
    obtain ⟨hpos,hrow,hcol⟩ := run_counts v (2^49) (by decide) hv.1.den_pos hv.2
    exact ⟨⟨hpos.1,natAbs_upper hw.row_den,hrow.1,hrow.2.1,hrow.2.2,
      ⟨⟨hpos.2.1,hcol.1,hcol.2⟩,natAbs_upper hw.col_den⟩,hup⟩,ht⟩
  · intro a ha
    have hv := feedback_valid _ _ a.rowDen _ _ pp pc ha.rowPos ha.low ha.high ha.mass
    have hr := feedback_resources _ _ a.rowDen _ _ pp.le pc.le pd ha.rowDen ha.low ha.high ha.mass
    exact ⟨⟨hv,hr.2.1.trans (up feedSmall)⟩,hr.1⟩
  · intro j a ha
    exact gate_ticks a (threshold j) _ _ ha.upper (thresholdBound j)
  · intro a ha
    exact ⟨ha.col.1,ha.col.2.trans (up (by omega))⟩
  · intro x hx
    obtain ⟨hv,hd,ht⟩ := HostPhysicalScan.budget R C H x X hR hC hH hx.1 Hsmall hx.2 small
    exact ⟨⟨hv,hd ▸ one_le_pow₀ (by decide)⟩,ht⟩
  · intro x y hx hy
    obtain ⟨ht,hx',hy',bx',by'⟩ := HostCandidateCost.repair_resources R C H
      ApproximateGates.s.num ApproximateGates.s.den x y X hR hC hH sd s0 sc hx.1 hy.1 Hsmall
      (sb.trans (up small)) hx.2 hy.2
    exact ⟨⟨⟨hx',bx'⟩,⟨hy',by'⟩⟩,ht⟩
  · intro u x hu hx
    exact carry_spec c d X hm' hD htab u hu x hx.1 hx.2

end Feedback.HostPhysicalRound
