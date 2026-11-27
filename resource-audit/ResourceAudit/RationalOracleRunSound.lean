import ResourceAudit.RationalOracleSound
import ResourceAudit.RationalOracleTrajectory

/-! Certificates for the profile actually returned by the bounded sequential
scan. All comparisons and output coordinates belong to the rational client. -/
namespace Feedback.RationalOracleRunSound
open AlgorithmExit RationalGateOutput RationalOracleLoop RationalOracleTrajectory
open RationalOracleSound EndpointEncoding

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ) (O : Query m n)

/-- Lift an arbitrary invariant of outputs at represented rounds to the
profile returned by the first successful scan iteration. -/
theorem scan_of_gates (c : Clock) (s : ℚ) (a : Fin m → ℚ) (hs : 0 < s) (hs' : s ≤ 1/2)
    {P : Profile m n → Prop}
    (step : ∀ t b, BankAt R C O c s a t b → ∀ xy,
      (gates R C O s (RationalGridState.center c a b)).2 = .inl xy → P xy)
    {fuel start : ℕ} {b : RationalGridState.Bank c m} (hb : BankAt R C O c s a start b)
    {xy : Profile m n} (hout : (scan R C O c s a fuel b).2 = some xy) : P xy := by
  induction fuel generalizing start b with
  | zero => simp [scan] at hout
  | succ fuel ih =>
    cases he : (gates R C O s (RationalGridState.center c a b)).2 with
    | inl v =>
      have eq : v = xy := by simpa [scan,he] using hout
      exact eq ▸ step start b hb v he
    | inr q =>
      obtain ⟨_,hn⟩ := continue_round R C O c s a hs hs' hb he
      exact ih hn (by simpa [scan,he] using hout)

/-- Soundness for the exact rational host started from any mixed anchor. -/
theorem run_sound (c : Clock) (s : ℚ) (a : Fin m → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (ha : mixed a) (hs : 0 < s) (hsr : s ≤ 1/5)
    {xy : Profile m n} (hout : (run R C O c s a).2 = some xy) : Good R C s xy := by
  have half : s ≤ 1/2 := hsr.trans (by norm_num)
  have hh : (s:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr half
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  apply scan_of_gates R C O c s a hs half _ (RationalGridState.initial_rep _ _ _ _ _ _ hm) hout
  intro t b hb xy hp
  apply gates_sound R C O _ _ hR hC _ hs hsr hp
  apply (mixed_cast_iff _).mp
  rw [center_cast R C O c s a hb]
  exact FilterAlgorithm.center_mix _ _ _ _ _ _ hm (by exact_mod_cast hs) hh ((mixed_cast_iff a).mpr ha) t

/-- A successful run of a basic-saddle oracle returns polynomially bounded
coordinates in both rational profiles, uniformly in the selected round. -/
theorem run_bits (c : Clock) (s : ℚ) {p b : ℕ} (hsbits : Bits p s)
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (row : RationalStage.Saddle R) (hrow : BasicSaddle.IsBasic row)
    (hO : ∀ M, BasicSaddle.IsBasic (O M))
    (hs : 0 < s) (hs' : s ≤ 1/2) {xy : Profile m n}
    (hout : (run R C O c s row.x).2 = some xy) :
    let E := ExactRoundBudget.exitSize m n p b (ExactRoundBudget.sizes c m n p b)
    (∀ i, Bits E (xy.1 i)) ∧ (∀ j, Bits E (xy.2 j)) := by
  have hh : (s:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hs'
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  apply scan_of_gates R C O c s row.x hs hs' _ (RationalGridState.initial_rep _ _ _ _ _ _ hm) hout
  intro t bank hb v hv
  obtain ⟨rec⟩ := ExactRoundBudget.actual_round hsbits (by exact_mod_cast hs) hh c R C hR hC row hrow O hO t
  have he : rec.x = RationalGridState.center c row.x bank := by
    have heq := rec.x_eq.trans (center_cast R C O c s row.x hb).symm
    funext i
    exact Rat.cast_injective (α:=ℝ) (congrFun heq i)
  apply gates_record_bits R C O rec hsbits hR hC
  rw [he]
  exact hv

#print axioms run_sound
#print axioms run_bits
end Feedback.RationalOracleRunSound
