import Feedback.ApproximateRun
import ResourceAudit.RationalGridState
import HostCost.HostGridCost
import HostCost.HostClockTable

/-! A persistent bank stores nonnegative integer counts on the prescribed
grid. A feedback row can be supplied on any positive common denominator.
Both components are decoded against the actual rational execution. -/
namespace Feedback.HostGridBridge
open ApproximateGrid ApproximateRun
open scoped BigOperators

set_option compiler.extract_closed false

variable {m : ℕ}

abbrev Counts (c : Clock) (m : ℕ) := Vector (Vector ℕ m) c.K

def Represents (c : Clock) (u : Counts c m) (b : Bank m) : Prop :=
  ∀ (k : Fin c.K) (i : Fin m), (u[k][i] : ℚ)/qD c m = (b k.val).1 i

def RepresentsRow (Q : ℕ) (v : Vector ℕ m) (q : Row m) : Prop :=
  ∀ i : Fin m, (v[i] : ℚ)/Q = q.1 i

/-- Grid counts of the first basis vector, shared by every initial branch. -/
def startCounts (c : Clock) (m : ℕ) : Counts c m :=
  Vector.replicate c.K (Vector.ofFn (fun i : Fin m => if i.val = 0 then qD c m else 0))

theorem initial_rep [NeZero m] (c : Clock) :
    Represents c (startCounts c m) initialBank := by
  intro k i
  have hD : (qD c m : ℚ) ≠ 0 := by
    exact_mod_cast (qD_eq c m ▸ c.D_pos (NeZero.pos m)).ne'
  by_cases h : i = 0
  · subst i
    simp [startCounts, initialBank, AlgorithmExit.pureAt, hD]
  · simp [startCounts, initialBank, AlgorithmExit.pureAt, h]

/-- The product-of-denominators conversion also represents the row
materialized by the ordinary execution, including zero coordinates. -/
theorem feedback_rep (q : Row m) :
    RepresentsRow (RationalGridState.feedbackDen q.1)
      (Vector.ofFn (RationalGridState.feedbackNumer q.1 (RationalGridState.feedbackDen q.1)))
      (storedRow q) := by
  intro i
  rw [storedRow_eq]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_div, Rat.cast_natCast] using
    (RationalGridState.feedbackNumer_eq q.1 q.2.1 i).symm

def code (c : Clock) (Q : ℕ) (u : Counts c m) (v : Vector ℕ m) (k : Fin c.K) (i : Fin m) : ℕ :=
  GridTransitionEncoding.integerStep (qD c m) Q (qT c) (ClockRational.rateNum c k)
    (fun j => u[k][j]) (fun j => v[j]) i

theorem code_eq_qstep [NeZero m] (c : Clock) (Q : ℕ) (hQ : 0 < Q)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) (k : Fin c.K) (i : Fin m) :
    (code c Q u v k i : ℚ)/qD c m = qstep c k.val (b k.val).1 q.1 i := by
  have hh (j : Fin m) : ((b k.val).1 j : ℝ) = (u[k][j] : ℝ)/c.D m := by
    rw [← qD_eq]
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun t : ℚ => (t : ℝ)) (hu k j).symm
  have hq (j : Fin m) : (q.1 j : ℝ) = (v[j] : ℝ)/Q := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun t : ℚ => (t : ℝ)) (hv j).symm
  have hs := GridTransitionEncoding.integerStep_eq (c.D_pos (NeZero.pos m)) hQ c.T_pos
    (ClockRational.rateNum_le_T c k) hh hq i
  have hcast := congrFun (qstep_cast c k.val (b k.val).1 q.1) i
  rw [((ClockRational.rate_encoding c).2 k).2.1] at hcast
  apply Rat.cast_injective (α := ℝ)
  simpa only [code, Rat.cast_div, Rat.cast_natCast, qD_eq, qT_eq] using hs.symm.trans hcast.symm

theorem code_eq_update [NeZero m] (c : Clock) (Q : ℕ) (hQ : 0 < Q)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) (k : Fin c.K) (i : Fin m) :
    (code c Q u v k i : ℚ)/qD c m = (update c b q k.val).1 i := by
  simpa [ApproximateRun.update, k.isLt, storedRow_eq] using code_eq_qstep c Q hQ u v b q hu hv k i

/-- An exact rational row on a positive grid has the prescribed total
count and cannot contain a count exceeding its denominator. -/
theorem counts_invariant {D : ℕ} (hD : 0 < D) (a : Fin m → ℕ) (x : Row m)
    (h : ∀ i, (a i : ℚ)/D = x.1 i) :
    (∑ i, a i) = D ∧ ∀ i, a i ≤ D := by
  have e : (∑ i : Fin m, ((a i : ℚ)/D)) = 1 := by simpa only [h] using x.2.2
  rw [← Finset.sum_div, div_eq_iff (Nat.cast_ne_zero.mpr hD.ne'), one_mul, ← Nat.cast_sum] at e
  have es : (∑ i, a i) = D := by exact_mod_cast e
  exact ⟨es, fun i => (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans es.le⟩

/-- Conversion from signed operation results to the persistent array of
natural grid counts. The equality below proves that conversion is lossless. -/
def naturalBank {K m : ℕ} (out : Vector (Vector ℤ m) K) : Vector (Vector ℕ m) K :=
  out.map (fun x => x.map Int.toNat)

@[simp] theorem naturalBank_get {K m : ℕ} (out : Vector (Vector ℤ m) K)
    (k : Fin K) (i : Fin m) :
    (naturalBank out)[k][i] = out[k][i].toNat := by simp [naturalBank]

theorem bank_after [NeZero m] (c : Clock) (Q : ℕ) (hQ : 0 < Q)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) (out : Vector (Vector ℤ m) c.K)
    (correct : ∀ (k : Fin c.K) (i : Fin m), out[k][i] = (code c Q u v k i : ℤ)) :
    Represents c (naturalBank out) (update c b q) ∧
      ∀ k : Fin c.K, (∑ i : Fin m, (naturalBank out)[k][i]) = qD c m ∧
        ∀ i : Fin m, 0 ≤ out[k][i] ∧ out[k][i] ≤ (qD c m : ℤ) := by
  have rep : Represents c (naturalBank out) (update c b q) := by
    intro k i
    rw [naturalBank_get, correct, Int.toNat_natCast]
    exact code_eq_update c Q hQ u v b q hu hv k i
  refine ⟨rep, fun k => ?_⟩
  have hD : 0 < qD c m := qD_eq c m ▸ c.D_pos (NeZero.pos m)
  obtain ⟨total,hi⟩ := counts_invariant hD _ _ (rep k)
  refine ⟨total,fun i => ?_⟩
  rw [correct]
  have bound := hi i
  rw [naturalBank_get, correct, Int.toNat_natCast] at bound
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast bound⟩

/-- The metered bank accepts a cached rate table. It implements every
coordinate of the ordinary stored update, and its signed output can be
fed into the next round as a bank of grid counts. -/
theorem round_correct [NeZero m] (c : Clock) (Q : ℕ) (hQ : 0 < Q)
    (w : Vector ℕ c.K) (hw : ∀ k : Fin c.K, w[k] = ClockRational.rateNum c k)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) :
    let result := (HostGridCost.round (qD c m) Q (qT c) w u v).value
    Represents c (naturalBank result) (update c b q) ∧
      ∀ k : Fin c.K, (∑ i : Fin m, (naturalBank result)[k][i]) = qD c m ∧
        ∀ i : Fin m, 0 ≤ result[k][i] ∧ result[k][i] ≤ (qD c m : ℤ) := by
  dsimp only
  apply bank_after c Q hQ u v b q hu hv
  intro k i
  rw [HostGridCost.round_value, hw]
  rfl

/-- No additional operand-size hypotheses on the bank or feedback entries
are needed once they represent mixed rows on their announced grids. -/
theorem round_charge [NeZero m] (c : Clock) (Q B : ℕ) (hQ : 0 < Q)
    (w : Vector ℕ c.K) (hw : ∀ k : Fin c.K, w[k] = ClockRational.rateNum c k)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q)
    (hcap : qT c * qD c m * Q ≤ 2^B) (hmD : m * qD c m ≤ 2^B) :
    (HostGridCost.round (qD c m) Q (qT c) w u v).ticks ≤
      c.K * ((6*m*m+13*m+1)*(B+2)^2) := by
  have hd : 0 < qD c m := qD_eq c m ▸ c.D_pos (NeZero.pos m)
  apply HostGridCost.round_ticks _ _ _ _ _ _ _ hd hQ (qT_eq c ▸ c.T_pos) _ _ _ hcap hmD
  · intro k
    rw [hw, qT_eq]
    exact ClockRational.rateNum_le_T c k
  · intro k
    exact (counts_invariant hd _ _ (hu k)).2
  · exact (counts_invariant hQ _ _ hv).2

/-- One invocation on the cached clock table. Apart from the fixed clock,
only the dimension and common feedback-denominator widths enter the cost. -/
theorem scheduled_round_charge [NeZero m] (c : Clock) (Q d f : ℕ) (hQ : 0 < Q)
    (hm : m ≤ 2^d) (hf : Q ≤ 2^f)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) :
    let tab := (HostClockTable.build c).value
    (HostGridCost.round (HostClockTable.grid tab m).value Q tab.steps tab.rates u v).ticks ≤
      c.K * ((6*m*m+13*m+1)*(2*HostClockTable.fixedBits c+2*d+f+2)^2) := by
  dsimp only
  have cap := HostClockTable.branch_cap c m Q d f hm hf
  have width := HostClockTable.grid_bound c m d hm
  rw [HostClockTable.grid_value, HostClockTable.build_steps] at cap ⊢
  rw [HostClockTable.grid_value] at width
  apply round_charge c Q (2*HostClockTable.fixedBits c+2*d+f) hQ _
    (HostClockTable.build_rate c) u v b q hu hv
  · exact cap.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have h := Nat.mul_le_mul hm width
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem scheduled_round_correct [NeZero m] (c : Clock) (Q : ℕ) (hQ : 0 < Q)
    (u : Counts c m) (v : Vector ℕ m) (b : Bank m) (q : Row m)
    (hu : Represents c u b) (hv : RepresentsRow Q v q) :
    let tab := (HostClockTable.build c).value
    let result := (HostGridCost.round (HostClockTable.grid tab m).value Q tab.steps tab.rates u v).value
    Represents c (naturalBank result) (update c b q) ∧
      ∀ k : Fin c.K, (∑ i : Fin m, (naturalBank result)[k][i]) = qD c m ∧
        ∀ i : Fin m, 0 ≤ result[k][i] ∧ result[k][i] ≤ (qD c m : ℤ) := by
  dsimp only
  rw [HostClockTable.grid_value, HostClockTable.build_steps]
  exact round_correct c Q hQ _ (HostClockTable.build_rate c) u v b q hu hv

end Feedback.HostGridBridge
