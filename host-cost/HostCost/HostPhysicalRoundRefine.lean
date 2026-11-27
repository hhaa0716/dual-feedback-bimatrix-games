import HostCost.HostPhysicalRound
import HostCost.HostRoundRefine

/-! Simulation of the charged integer round by the rational controller.  Both endpoint
programs read the matrices materialized at the common input denominator. -/
namespace Feedback.HostPhysicalRoundRefine

open ApproximateRun ApproximateGrid ApproximateGates HostEndpointCost
open HostCandidateCost HostPhysicalRound HostRoundRefine

variable {m n : ℕ} [NeZero m] [NeZero n]

def rowRep (v : Strategy m) (x : Row m) : Prop :=
  Valid v ∧ decode v = x.1

def colRep (w : Strategy n) (y : Fin n → ℚ) : Prop :=
  Valid w ∧ decode w = y

def readPair (o : Strategy m × Strategy n) : Pair m n :=
  (decode o.1, decode o.2)

private theorem rat_self (w : ℚ) : rat w.num w.den = w := by
  simpa only [rat,Int.cast_natCast] using Rat.num_div_den w

private theorem same_weight (j : Bool) : HostPhysicalRound.weight j = HostRoundRefine.weight j := by
  cases j <;> rfl

variable (c : Clock) (tab : HostClockTable.Table c) (D : ℕ)
variable (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m) (g : Game m n)

local notation "K" => kernels c tab D R C H anchor

private theorem endpoint_rep (hH : 0 < H) (hR : table R H = g.R) (hC : table C H = g.C)
    (j : Bool) (v : Strategy m) (x : Row m) (hx : rowRep v x) :
    HostEndpointOracle.Represents (reply K j v) (solveQ j g x) := by
  let w := HostPhysicalRound.weight j
  have hd : 0 < (w.den:ℤ) := by exact_mod_cast w.den_pos
  have hn (i : Fin m) (l : Fin n) : 0 ≤ C i l := by
    have h0 := (g.hC i l).1
    rw [← hC] at h0
    have h1 := (le_div_iff₀ (show (0:ℚ)<H by exact_mod_cast hH)).mp h0
    rw [zero_mul] at h1
    exact_mod_cast h1
  apply HostEndpointOracle.run_correct (endpointTable R C H v w.num w.den).value
      (show 0 < v.den * H * (w.den:ℤ) from mul_pos (mul_pos hx.1.den_pos hH) hd)
  intro a l
  have ht := endpoint_correct R C H v w.num w.den hH hx.1.den_pos hd.ne' hx.1.nonneg hn a l
  change _ = RationalStage.endpoint (rat w.num w.den) (table R H)
    (ApproximateGateData.baseQ (table R H) (decode v))
    (ApproximateGateData.gapQ (table C H) (decode v)) a l at ht
  simpa only [rat_self,w,same_weight,hR,hC,hx.2] using ht

omit [NeZero m] [NeZero n] in
private theorem column_rep {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    {a : HostEndpointOracle.Reply m n} {z : ApproximateLP.Certificate U ε}
    (hz : HostEndpointOracle.Represents a z) :
    colRep (HostEndpointOracle.column a) z.y := by
  obtain ⟨hd,hn,hm⟩ := hz.column_counts
  exact ⟨⟨hd,hn,hm⟩,funext hz.col⟩

theorem semantics (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (ha : Valid anchor) (hH : 0 < H) (hR : table R H = g.R) (hC : table C H = g.C) :
    Semantics K g c (HostRoundGrid.mixedRow anchor ha) (HostGridBridge.Represents c)
      rowRep colRep readPair := by
  constructor
  · intro u b hu
    subst D
    exact ⟨HostRoundGrid.makeCenter_valid c anchor ha u ⟨b,hu⟩,
      funext (HostRoundGrid.makeCenter_correct c anchor ha u b hu)⟩
  · intro v x hx
    have hz := endpoint_rep c tab D R C H anchor g hH hR hC false v x hx
    obtain ⟨hl,hh,hm⟩ := hz.row_counts
    have hp : 0 < p.num := by rw [HostPhysicalScan.p_parts.1]; decide
    have hpd : p.num < (p.den:ℤ) := by rw [HostPhysicalScan.p_parts.1,HostPhysicalScan.p_parts.2]; decide
    refine ⟨⟨HostRoundGrid.feedback_valid p.num p.den _ _ _ hp hpd hz.rowDen_pos hl hh hm,
      funext fun i => ?_⟩, column_rep hz, hz.gate_eq _⟩
    exact hz.mix_eq p.num p.den (by exact_mod_cast p.den_pos.ne') (rat_self p).symm i
  · intro v x hx
    have hs := HostPhysicalScan.correct R C H v hH hx.1
    refine ⟨⟨HostCandidateCost.pure_valid _, ?_⟩, ?_⟩
    · simpa only [kernels,pureColumn,hR,hC,hx.2] using hs.1
    · change (HostPhysicalScan.run R C H v).value.2 = _
      rw [hs.2]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,pureColumn,hR,hC,hx.2]
      exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  · intro v x hx
    have hz := endpoint_rep c tab D R C H anchor g hH hR hC true v x hx
    exact ⟨column_rep hz,hz.gate_eq _⟩
  · intro v x w y hx hy
    have hr := repair_correct R C H s.num s.den v w hH
      (by exact_mod_cast s.den_pos) (Rat.num_nonneg.mpr (by norm_num [s])) hx.1 hy.1
    simpa only [kernels,readPair,rat_self,hR,hC,hx.2,hy.2] using hr
  · intro u b v x hu hv
    have he : HostRoundGrid.mixedRow v hv.1 = x := Subtype.ext hv.2
    rw [←he]
    exact HostRoundGrid.carry_correct c hD htab u v hv.1 b hu

theorem round_refines (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (ha : Valid anchor) (hH : 0 < H) (hR : table R H = g.R) (hC : table C H = g.C)
    (u : HostGridBridge.Counts c m) (b₀ : Bank m) (hu : HostGridBridge.Represents c u b₀) :
    let x := center c (HostRoundGrid.mixedRow anchor ha) b₀
    match (HostControl.round K u).outcome with
    | .stop o => (stage g x).output = some (readPair o)
    | .next v => (stage g x).output = none ∧
        HostGridBridge.Represents c v (update c b₀ (ApproximateRun.feedback g x)) := by
  have hr := HostRoundRefine.round_refines _ _ _ _ _ _ _ _
    (semantics c tab D R C H anchor g hD htab ha hH hR hC) u b₀ hu
  cases he : (HostControl.round K u).outcome <;> simpa only [he] using hr

theorem loop_refines (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (ha : Valid anchor) (hH : 0 < H) (hR : table R H = g.R) (hC : table C H = g.C)
    (fuel : ℕ) (u : HostGridBridge.Counts c m) (b₀ : Bank m)
    (hu : HostGridBridge.Represents c u b₀) :
    (HostControl.loop K fuel u).result.map readPair =
      ApproximateRun.loop g c (HostRoundGrid.mixedRow anchor ha) fuel b₀ :=
  HostRoundRefine.loop_refines _ _ _ _ _ _ _ _
    (semantics c tab D R C H anchor g hD htab ha hH hR hC) fuel u b₀ hu

/-- The initialized bank and the scheduled number of rounds give the public rational filter. -/
theorem filter_refines (hD : D = qD c m) (htab : tab = (HostClockTable.build c).value)
    (ha : Valid anchor) (hH : 0 < H) (hR : table R H = g.R) (hC : table C H = g.C) :
    (HostControl.loop K (qT c) (HostInitialGrid.start c m D).value).result.map readPair =
      ApproximateRun.filter g c (HostRoundGrid.mixedRow anchor ha) :=
  loop_refines c tab D R C H anchor g hD htab ha hH hR hC _ _ _
    (HostInitialGrid.start_rep c m D hD)

end Feedback.HostPhysicalRoundRefine

