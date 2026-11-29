import Feedback.RationalRun

/-! The bounded 03A algorithm from its two rational security equilibria.
The proof identifies the actual return value, including transposition back
to the input orientation. The analytic obligation is separated as a precise
finite-horizon statement for the rational selector and its high anchor. -/

noncomputable section
namespace Feedback.PaperAlgorithm
open AlgorithmExit WeightedTest RationalStage FilterAlgorithm RationalGateOutput

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ) (c : Clock) (s : ℚ)

abbrev bounded (anchor : Fin m → ℚ) :=
  FilterAlgorithm.output (castMatrix R) (castMatrix C) (selector R C) c s (lit anchor)

abbrev HasPass (anchor : Fin m → ℚ) :=
  ∃ t, t < c.T ∧ Pass (castMatrix R) (castMatrix C) (selector R C) c s (lit anchor) t

/-- The row player wins a tie between above-target security values. -/
def fromSecurity (row : Saddle R) (col : Saddle (swap C)) :
    Option ((Fin m → ℝ) × (Fin n → ℝ)) :=
  if row.v ≤ s ∧ col.v ≤ s then some (lit col.y, lit row.y)
  else if col.v ≤ row.v then bounded R C c s row.x
  else (bounded (swap C) (swap R) c s col.x).map Prod.swap

/-- Choosing once from the rational optimizers gives a fixed mathematical
selector. The computational implementation uses polynomial-time rational LP. -/
def paperOutput := fromSecurity R C c s (Classical.choice (saddle_nonempty R))
  (Classical.choice (saddle_nonempty (swap C)))

def Certified (out : Option ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∃ (a : Fin m → ℚ) (b : Fin n → ℚ), out = some (lit a,lit b) ∧ eqm s R C a b ∧
    rowRegret (castMatrix R) (lit a) (lit b) ≤ (s : ℝ) ∧
    colRegret (castMatrix C) (lit a) (lit b) ≤ (s : ℝ)

private theorem certify {out : Option ((Fin m → ℝ) × (Fin n → ℝ))}
    (a : Fin m → ℚ) (b : Fin n → ℚ) (ho : out = some (lit a,lit b))
    (he : eqm (s : ℝ) (castMatrix R) (castMatrix C) (lit a) (lit b)) : Certified R C s out :=
  ⟨a,b,ho,(eqm_cast_iff s R C a b).mp he,
    ((eqm_iff_regrets (castMatrix R) (castMatrix C) _ _).mp he).2.2⟩

/-- Uniformly for every pair of rational security saddles, two implications
state the exact termination obligations of the initialization branches. -/
theorem fromSecurity_correct (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (row : Saddle R) (col : Saddle (swap C))
    (ifRow : col.v ≤ row.v → s < row.v → HasPass R C c s row.x)
    (ifCol : row.v < col.v → s < col.v → HasPass (swap C) (swap R) c s col.x) :
    Certified R C s (fromSecurity R C c s row col) := by
  unfold fromSecurity
  by_cases hc : row.v ≤ s ∧ col.v ≤ s
  · rw [if_pos hc]
    apply certify R C s col.y row.y rfl
    apply init_low_sound row.toSecurity col.toSecurity
    · intro i j
      change 0 ≤ (R i j : ℝ)
      exact_mod_cast (hR i j).1
    · intro i j
      change 0 ≤ (C i j : ℝ)
      exact_mod_cast (hC i j).1
    · change (row.v : ℝ) ≤ s
      exact_mod_cast hc.1
    · change (col.v : ℝ) ≤ s
      exact_mod_cast hc.2
  · rw [if_neg hc]
    by_cases hle : col.v ≤ row.v
    · rw [if_pos hle]
      have hv : s < row.v := lt_of_not_ge (fun hh => hc ⟨hh,hle.trans hh⟩)
      exact RationalRun.first_pass_returns_rational R C c s hs hs' hR hC row.x
        row.toSecurity.maxMix (ifRow hle hv)
    · rw [if_neg hle]
      have hlt := lt_of_not_ge hle
      have hv : s < col.v := lt_of_not_ge (fun hh => hc ⟨hlt.le.trans hh,hh⟩)
      obtain ⟨a,b,hout,he,_,_⟩ :=
        RationalRun.first_pass_returns_rational (swap C) (swap R) c s hs hs'
          (fun i j => hC j i) (fun i j => hR j i) col.x col.toSecurity.maxMix (ifCol hlt hv)
      apply certify R C s b a
      · exact congrArg (Option.map Prod.swap) hout
      · exact swap_output ((eqm_cast_iff s (swap C) (swap R) a b).mpr he)

/-- The paper algorithm gives its actual rational output once sufficiently
high safety anchors have a passing round in their chosen orientation. -/
theorem paperOutput_of_high_termination (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (ifRow : ∀ (row : Saddle R) (col : Saddle (swap C)),
      col.v ≤ row.v → s < row.v → HasPass R C c s row.x)
    (ifCol : ∀ (row : Saddle R) (col : Saddle (swap C)),
      row.v < col.v → s < col.v → HasPass (swap C) (swap R) c s col.x) :
    Certified R C s (paperOutput R C c s) :=
  fromSecurity_correct R C c s hs hs' hR hC _ _ (ifRow _ _) (ifCol _ _)

private theorem hasPass_of_return {a : Fin m → ℚ} (h : bounded R C c s a ≠ none) :
    HasPass R C c s a := by
  by_contra hn
  exact h ((output_none_iff _ _ _ _ _ _).mpr (fun t ht hp => hn ⟨t,ht,hp⟩))

/-- Soundness for every game on which this bounded algorithm returns. -/
theorem paperOutput_sound_of_return (hs : 0 < s) (hs' : (s : ℝ) ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (h : paperOutput R C c s ≠ none) : Certified R C s (paperOutput R C c s) := by
  let r := Classical.choice (saddle_nonempty R)
  let d := Classical.choice (saddle_nonempty (swap C))
  change fromSecurity R C c s r d ≠ none at h
  apply fromSecurity_correct R C c s hs hs' hR hC r d
  · intro hle hv
    have hn : ¬ (r.v ≤ s ∧ d.v ≤ s) := fun hc => (not_le.mpr hv) hc.1
    exact hasPass_of_return R C c s (by simpa only [fromSecurity, if_neg hn, if_pos hle] using h)
  · intro hlt hv
    have hn : ¬ (r.v ≤ s ∧ d.v ≤ s) := fun hc => (not_le.mpr hv) hc.2
    apply hasPass_of_return
    intro hnone
    apply h
    simp only [fromSecurity, if_neg hn, if_neg (not_le.mpr hlt), hnone, Option.map_none]

/-- Exact full-failure exclusion consumed by the long-clock theorem: every
high rational safety anchor is tested with the actual rational LP selector. -/
def NoHighFailure : Prop :=
  ∀ (a : Fin m → ℚ) (v : ℝ), isRowMix (lit a) → (s : ℝ) < v →
    (∀ j, v ≤ base (castMatrix R) (lit a) j) →
    (∀ t < c.T, ¬ Pass (castMatrix R) (castMatrix C) (selector R C) c s (lit a) t) → False

private theorem pass_of_no_high_failure (hh : NoHighFailure R C c s)
    (z : Saddle R) (hv : s < z.v) : HasPass R C c s z.x := by
  by_contra hn
  exact hh z.x z.v z.toSecurity.maxMix (by exact_mod_cast hv) z.toSecurity.maxBound
    (fun t ht hp => hn ⟨t,ht,hp⟩)

theorem long_clock_if_excluded
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hr : NoHighFailure R C Clock.long (39703/200000))
    (hc : NoHighFailure (swap C) (swap R) Clock.long (39703/200000)) :
    Certified R C (39703/200000) (paperOutput R C Clock.long (39703/200000)) :=
  paperOutput_of_high_termination R C _ _ (by norm_num) (by norm_num) hR hC
    (fun row _ _ hv => pass_of_no_high_failure R C _ _ hr row hv)
    (fun _ col _ hv => pass_of_no_high_failure (swap C) (swap R) _ _ hc col hv)

#print axioms fromSecurity_correct
#print axioms paperOutput_of_high_termination
#print axioms paperOutput_sound_of_return
#print axioms long_clock_if_excluded

end Feedback.PaperAlgorithm
