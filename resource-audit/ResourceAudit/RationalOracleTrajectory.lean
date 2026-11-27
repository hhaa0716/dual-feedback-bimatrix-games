import ResourceAudit.RationalOracleLoop

/-! On rational inputs, the gate decisions agree with the predicates used in
the real analytic proof. The particular repaired profile may depend on the
tie selection. The executable client uses its least-index selectors. -/
noncomputable section
namespace Feedback.RationalOracleTrajectory
open RationalOracleLoop RationalGateOutput RationalStage
variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ) (O : Query m n)

theorem row_cast (p : ℚ) (x : Fin m → ℚ) :
    lit (firstRow R C O p x) = feedbackRow p (OracleLift.selector R C O p (lit x)).π := by
  rw [OracleLift.selector_feedback]
  unfold firstRow reply
  rw [ExecutableQuery.raw_eq]
  exact congrArg lit (ExecutableQuery.feedback_eq _)

theorem value_cast (p : ℚ) (x : Fin m → ℚ) :
    ((reply R C O p x).v : ℝ) = (OracleLift.selector R C O p (lit x)).value := by
  rw [OracleLift.selector_value]
  unfold reply
  rw [ExecutableQuery.raw_eq]

def PointPass (s : ℚ) (x : Fin m → ℚ) : Prop :=
  (reply R C O s x).v ≤ s ∨ DeterministicExit.firstPure s R C (firstRow R C O s x) ≠ none ∨
    (reply R C O (1/5) (firstRow R C O s x)).v ≤ s*(1-1/5)/(1-s)

/-- The data returned on the continuing branch are the actual first LP
feedback, before any update or reference query. -/
theorem gates_continue (s : ℚ) (x q : Fin m → ℚ) :
    (gates R C O s x).2 = .inr q ↔
      ¬PointPass R C O s x ∧ firstRow R C O s x = q := by
  by_cases h : (reply R C O s x).v ≤ s
  · simp [gates, PointPass, h]
  · cases hp : DeterministicExit.firstPure s R C (ExecutableQuery.feedback s (reply R C O s x).x) with
    | some j => simp [gates, PointPass, firstRow, hp, h]
    | none =>
      by_cases h2 : (reply R C O (1/5) (ExecutableQuery.feedback s (reply R C O s x).x)).v ≤ s*(1-1/5)/(1-s)
      <;> simp only [gates,PointPass,firstRow,hp,h,h2] <;> simp

abbrev BankAt (c : Clock) (s : ℚ) (a : Fin m → ℚ) (t : ℕ) (b : RationalGridState.Bank c m) : Prop :=
  RationalGridState.Rep c b (fun k =>
    FilterAlgorithm.bank (castMatrix R) (castMatrix C) (OracleLift.selector R C O) c s (lit a) t k.val)

abbrev Passing (c : Clock) (s : ℚ) (a : Fin m → ℚ) (t : ℕ) : Prop :=
  FilterAlgorithm.Pass (castMatrix R) (castMatrix C) (OracleLift.selector R C O) c s (lit a) t

theorem center_cast (c : Clock) (s : ℚ) (a : Fin m → ℚ) {t : ℕ} {b : RationalGridState.Bank c m}
    (h : BankAt R C O c s a t b) :
    lit (RationalGridState.center c a b) =
      FilterAlgorithm.center (castMatrix R) (castMatrix C) (OracleLift.selector R C O) c s (lit a) t :=
  RationalGridState.center_rep c a b h

theorem pass_iff (c : Clock) (s : ℚ) (a : Fin m → ℚ) {t : ℕ} {b : RationalGridState.Bank c m}
    (hb : BankAt R C O c s a t b) :
    Passing R C O c s a t ↔ PointPass R C O s (RationalGridState.center c a b) := by
  classical
  let x := RationalGridState.center c a b
  let q := firstRow R C O s x
  have hc := center_cast R C O c s a hb
  have hq := row_cast R C O s x
  have h1 := value_cast R C O s x
  have h2 := value_cast R C O (1/5) q
  have wt : ((1/5 : ℚ):ℝ) = 1/5 := by norm_num
  rw [wt] at h2
  have pure := DeterministicExit.firstPure_none_iff s R C q
  have hp : (∃ j : Fin n, WeightedTest.psi (s:ℝ)
      (WeightedTest.rowRegret (castMatrix R) (lit q) (AlgorithmExit.pureAt j))
      (WeightedTest.colRegret (castMatrix C) (lit q) (AlgorithmExit.pureAt j)) ≤ (s:ℝ)) ↔
      DeterministicExit.firstPure s R C q ≠ none := by
    change _ ↔ ¬_ at pure
    exact ⟨fun e h => pure.mp h e, fun h => Classical.byContradiction (fun e => h (pure.mpr e))⟩
  change lit x = _ at hc
  change lit q = _ at hq
  dsimp only [Passing, FilterAlgorithm.Pass]
  rw [← hc,← hq,← h1,← h2]
  unfold PointPass
  apply or_congr Rat.cast_le
  apply or_congr hp
  have e : ((s*(1-1/5)/(1-s):ℚ):ℝ) = (s:ℝ)*(1-1/5)/(1-(s:ℝ)) := by push_cast; rfl
  rw [← e]
  exact Rat.cast_le

theorem continue_round (c : Clock) (s : ℚ) (a : Fin m → ℚ) (hs : 0 < s) (hs' : s ≤ 1/2)
    {t : ℕ} {b : RationalGridState.Bank c m} {q : Fin m → ℚ}
    (hb : BankAt R C O c s a t b)
    (he : (gates R C O s (RationalGridState.center c a b)).2 = .inr q) :
    ¬Passing R C O c s a t ∧ BankAt R C O c s a (t+1) (RationalGridState.update c b q) := by
  obtain ⟨hn,hq⟩ := (gates_continue R C O _ _ _).mp he
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  have hx := center_cast R C O c s a hb
  have hi := row_cast R C O s (RationalGridState.center c a b)
  rw [hq,hx] at hi
  have hmix : isRowMix (lit q) := by
    rw [hi]
    exact feedbackRow_mix _ _ (by exact_mod_cast hs) (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hs')
  refine ⟨fun h => hn ((pass_iff R C O c s a hb).mp h), ?_⟩
  apply RationalGridState.update_bank _ _ _ _ _ _ hm hb _ hi
  intro i
  have hnon := hmix.1 i
  change (0:ℝ) ≤ (q i : ℝ) at hnon
  exact_mod_cast hnon

/-- The bounded scan runs out of fuel exactly when all corresponding paper
rounds fail, independently of any ties in the repaired profile. -/
theorem scan_none_iff (c : Clock) (s : ℚ) (a : Fin m → ℚ) (hs : 0 < s) (hs' : s ≤ 1/2)
    (fuel start : ℕ) (b : RationalGridState.Bank c m) (hb : BankAt R C O c s a start b) :
    (scan R C O c s a fuel b).2 = none ↔ ∀ j < fuel, ¬Passing R C O c s a (start+j) := by
  classical
  induction fuel generalizing start b with
  | zero => simp [scan]
  | succ fuel ih =>
    cases hz : (gates R C O s (RationalGridState.center c a b)).2 with
    | inl xy =>
      have hpass : Passing R C O c s a start := by
        by_contra h
        have hpoint := fun p => h ((pass_iff R C O c s a hb).mpr p)
        have hf := (gates_continue R C O s (RationalGridState.center c a b) _).mpr ⟨hpoint,rfl⟩
        simp [hz] at hf
      simp only [scan,hz,Option.some_ne_none,false_iff]
      exact fun all => (all 0 (Nat.succ_pos _) (by simpa using hpass))
    | inr q =>
      obtain ⟨hf, hb'⟩ := continue_round R C O c s a hs hs' hb hz
      simp only [scan,hz]
      rw [ih (start+1) _ hb']
      constructor
      · intro foll j hj
        cases j with
        | zero => simpa using hf
        | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using foll j (by omega)
      · intro all j hj
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all (j+1) (by omega)

theorem run_none_iff (c : Clock) (s : ℚ) (a : Fin m → ℚ) (hs : 0 < s) (hs' : s ≤ 1/2) :
    (run R C O c s a).2 = none ↔ ∀ j < c.T, ¬Passing R C O c s a j := by
  unfold run
  rw [ClockRational.stepCount_eq]
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  simpa only [Nat.zero_add] using scan_none_iff R C O c s a hs hs' c.T 0
    (RationalGridState.initial c m) (RationalGridState.initial_rep _ _ _ _ _ _ hm)

#print axioms run_none_iff
end Feedback.RationalOracleTrajectory






