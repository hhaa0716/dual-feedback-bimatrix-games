import ResourceAudit.RationalOracleLoop
import ResourceAudit.ExactRoundBudget

/-! Soundness of the sequential rational gates. The selected columns, dual
feedback and values come from the same oracle calls as the executable host. -/
namespace Feedback.RationalOracleSound
open AlgorithmExit RationalGateOutput WeightedTest RationalOracleLoop DeterministicExit

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ) (O : Query m n)

/-- Soundness for a rational profile, including the two original real regrets. -/
abbrev Good (s : ℚ) (xy : Profile m n) : Prop :=
  eqm s R C xy.1 xy.2 ∧ rowRegret (table R) (lit xy.1) (lit xy.2) ≤ (s:ℝ) ∧
    colRegret (table C) (lit xy.1) (lit xy.2) ≤ (s:ℝ)

private theorem reply_bound (p : ℚ) (x : Fin m → ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    score p R C x (reply R C O p x).y ≤ (reply R C O p x).v := by
  unfold reply
  rw [ExecutableQuery.raw_eq]
  exact primal_bound (OracleLift.atInput R C O p x) hp hp' rfl rfl

private theorem firstRow_mixed (p : ℚ) (x : Fin m → ℚ) (hp : 0 < p) (hp' : p ≤ 1/2) :
    mixed (firstRow R C O p x) := by
  apply (mixed_cast_iff _).mp
  have h : lit (firstRow R C O p x) = feedbackRow p (OracleLift.selector R C O p (lit x)).π := by
    rw [OracleLift.selector_feedback]
    unfold firstRow reply
    rw [ExecutableQuery.raw_eq]
    exact congrArg lit (ExecutableQuery.feedback_eq _)
  rw [h]
  apply feedbackRow_mix
  · exact_mod_cast hp
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp'

/-- Every successful branch returns a rational equilibrium at the stated
target. This also covers the least index among tied passing pure columns. -/
theorem gates_sound (s : ℚ) (x : Fin m → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hx : mixed x) (hs : 0 < s) (hsr : s ≤ 1/5) {xy : Profile m n}
    (hout : (gates R C O s x).2 = .inl xy) : Good R C s xy := by
  have half : s ≤ 1/2 := hsr.trans (by norm_num)
  have cancel : s*(1-s)/(1-s) = s := by
    apply mul_div_cancel_right₀
    linarith
  by_cases h₁ : (reply R C O s x).v ≤ s
  · have he : repair s R C x (reply R C O s x).y = xy := by simpa [gates,h₁] using hout
    rw [←he]
    apply repair_sound s s R C hR hC x _ hx (reply R C O s x).simplex_y hs le_rfl half
    rw [cancel]
    exact (reply_bound R C O s x hs.le half).trans h₁
  · let q := firstRow R C O s x
    have hdef : ExecutableQuery.feedback s (reply R C O s x).x = q := rfl
    have hq : mixed q := firstRow_mixed R C O s x hs half
    cases hj : firstPure s R C q with
    | some j =>
      have he : repair s R C q (pureAt j) = xy := by simpa only [gates,if_neg h₁,hdef,hj,Sum.inl.injEq] using hout
      rw [←he]
      apply repair_sound s s R C hR hC q _ hq (pure_mixed _) hs le_rfl half
      rw [cancel]
      exact (firstPure_some hj).1
    | none =>
      simp only [gates,if_neg h₁,hdef,hj] at hout
      change (if (reply R C O (1/5) q).v ≤ s*(1-1/5)/(1-s) then
        ((2, .inl (repair s R C q (reply R C O (1/5) q).y)) : ℕ × (Profile m n ⊕ (Fin m → ℚ)))
        else (2,.inr q)).2 = .inl xy at hout
      by_cases h₂ : (reply R C O (1/5) q).v ≤ s*(1-1/5)/(1-s)
      · have he : repair s R C q (reply R C O (1/5) q).y = xy := by
          simpa only [if_pos h₂,Sum.inl.injEq] using hout
        rw [←he]
        apply repair_sound s (1/5) R C hR hC q _ hq (reply R C O (1/5) q).simplex_y hs hsr (by norm_num)
        exact (reply_bound R C O (1/5) q (by norm_num) (by norm_num)).trans h₂
      · simp only [if_neg h₂,reduceCtorEq] at hout

/-- The output and its enclosing computation use the deterministic repairs
bounded in ExitEncoding, even when the two oracle solutions differ. -/
theorem gates_bits {s : ℚ} {x : Fin m → ℚ} {xy : Profile m n} {S B X Y : ℕ}
    (hs : EndpointEncoding.Bits S s)
    (hR : ∀ i j, EndpointEncoding.Bits B (R i j)) (hC : ∀ i j, EndpointEncoding.Bits B (C i j))
    (hx : ∀ i, EndpointEncoding.Bits X (x i))
    (hq : ∀ i, EndpointEncoding.Bits X (firstRow R C O s x i))
    (hy : ∀ j, EndpointEncoding.Bits Y ((reply R C O s x).y j))
    (hz : ∀ j, EndpointEncoding.Bits Y ((reply R C O (1/5) (firstRow R C O s x)).y j))
    (hout : (gates R C O s x).2 = .inl xy) :
    (∀ i, EndpointEncoding.Bits (ExitEncoding.outputExp m n S B X Y) (xy.1 i)) ∧
      (∀ j, EndpointEncoding.Bits (ExitEncoding.outputExp m n S B X Y) (xy.2 j)) := by
  by_cases h₁ : (reply R C O s x).v ≤ s
  · have he : repair s R C x (reply R C O s x).y = xy := by simpa [gates,h₁] using hout
    rw [←he]
    exact repair_bits hs hR hC hx hy
  · let q := firstRow R C O s x
    have hdef : ExecutableQuery.feedback s (reply R C O s x).x = q := rfl
    cases hj : firstPure s R C q with
    | some j =>
      have he : repair s R C q (pureAt j) = xy := by simpa only [gates,if_neg h₁,hdef,hj,Sum.inl.injEq] using hout
      rw [←he]
      exact repair_bits hs hR hC hq (fun k => (ExitEncoding.pure_bits j k).mono (Nat.zero_le _))
    | none =>
      simp only [gates,if_neg h₁,hdef,hj] at hout
      change (if (reply R C O (1/5) q).v ≤ s*(1-1/5)/(1-s) then
        ((2, .inl (repair s R C q (reply R C O (1/5) q).y)) : ℕ × (Profile m n ⊕ (Fin m → ℚ)))
        else (2,.inr q)).2 = .inl xy at hout
      by_cases h₂ : (reply R C O (1/5) q).v ≤ s*(1-1/5)/(1-s)
      · have he : repair s R C q (reply R C O (1/5) q).y = xy := by
          simpa only [if_pos h₂,Sum.inl.injEq] using hout
        rw [←he]
        exact repair_bits hs hR hC hq hz
      · simp only [if_neg h₂,reduceCtorEq] at hout

/-- Apply the uniform coefficient bounds for an actual basic-oracle round to
the profile selected by the executable rational tie rules. -/
theorem gates_record_bits {s : ℚ} {p b t : ℕ} {c : Clock} {anchor : Fin m → ℚ}
    {f : ExactRoundBudget.Sizes} (rec : ExactRoundBudget.Record R C O c s anchor t f)
    (hs : EndpointEncoding.Bits p s)
    (hR : ∀ i j, EndpointEncoding.Bits b (R i j)) (hC : ∀ i j, EndpointEncoding.Bits b (C i j))
    {xy : Profile m n} (hout : (gates R C O s rec.x).2 = .inl xy) :
    (∀ i, EndpointEncoding.Bits (ExactRoundBudget.exitSize m n p b f) (xy.1 i)) ∧
      (∀ j, EndpointEncoding.Bits (ExactRoundBudget.exitSize m n p b f) (xy.2 j)) := by
  have hq : firstRow R C O s rec.x = RationalStage.feedback (O (OracleLift.raw s R C rec.x)) := by
    unfold firstRow reply
    rw [ExecutableQuery.raw_eq]
    exact ExecutableQuery.feedback_eq _
  apply gates_bits R C O hs hR hC
    (fun i => (rec.x_bits i).mono (Nat.le_add_right _ _)) _ _ _ hout
  · rw [hq]
    exact fun i => (rec.next_row i).mono (Nat.le_add_left _ _)
  · unfold reply
    rw [ExecutableQuery.raw_eq]
    exact fun j => (rec.first_answer.2.1 j).mono (Nat.le_add_right _ _)
  · rw [hq]
    unfold reply
    rw [ExecutableQuery.raw_eq]
    exact fun j => (rec.second_answer.2.1 j).mono (Nat.le_add_left _ _)

#print axioms gates_sound
#print axioms gates_bits
#print axioms gates_record_bits
end Feedback.RationalOracleSound
