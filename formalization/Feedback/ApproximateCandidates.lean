import Feedback.RationalGateOutput
import Mathlib.Data.List.MinMax

/-! Deterministic rational selection and repair for the three exit tests.
The scan visits the finite action indices in increasing order. A tie keeps
the action seen first. -/

namespace Feedback.ApproximateCandidates
open AlgorithmExit RationalGateOutput WeightedTest
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- A single scan of a nonempty finite action set. -/
def maximumIndex (f : Fin m → ℚ) : Fin m :=
  ((List.finRange m).argmax f).getD 0

theorem maximumIndex_le (f : Fin m → ℚ) (i : Fin m) : f i ≤ f (maximumIndex f) := by
  cases h : (List.finRange m).argmax f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmax_eq_none.mp h] at hm
    contradiction
  | some k =>
    simpa only [maximumIndex, h, Option.getD_some] using
      List.le_of_mem_argmax (List.mem_finRange i) h

def bestIndex (R : Fin m → Fin n → ℚ) (y : Fin n → ℚ) : Fin m :=
  maximumIndex (fun i => pay y (R i))

omit [NeZero n] in
theorem bestIndex_spec (R : Fin m → Fin n → ℚ) (y : Fin n → ℚ) :
    best R y (bestIndex R y) := fun i => maximumIndex_le (fun k => pay y (R k)) i

def score (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) : ℚ :=
  let a := dev R x y (bestIndex R y)
  let b := dev (swap C) y x (bestIndex (swap C) x)
  (1-w) * max a b + w * min a b

def fixPair (s : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  corrected s R C x y (bestIndex R y) (bestIndex (swap C) x)

def pureMinimum (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) : Fin n :=
  maximumIndex (fun j => -score w R C x (pureAt j))

theorem pureMinimum_le (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (j : Fin n) :
    score w R C x (pureAt (pureMinimum w R C x)) ≤ score w R C x (pureAt j) :=
  neg_le_neg_iff.mp (maximumIndex_le (fun k => -score w R C x (pureAt k)) j)

theorem score_cast (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (score w R C x y : ℝ) = psi w (rowRegret (table R) (lit x) (lit y))
      (colRegret (table C) (lit x) (lit y)) := by
  have hi := (best_cast_iff R y _).mpr (bestIndex_spec R y)
  have hj : best (swap (table C)) (lit x) (bestIndex (swap C) x) :=
    (best_cast_iff (swap C) x _).mpr (bestIndex_spec _ _)
  obtain ⟨hr, hc⟩ := regrets_at_best (table R) (table C) (lit x) (lit y) hi hj
  rw [hr, hc, show swap (table C) = table (swap C) from rfl, cast_dev, cast_dev]
  simp [score, psi]

theorem score_antitone {s p : ℚ} (hp : p ≤ s) (R C : Fin m → Fin n → ℚ)
    (x : Fin m → ℚ) (y : Fin n → ℚ) : score s R C x y ≤ score p R C x y := by
  let a := dev R x y (bestIndex R y)
  let b := dev (swap C) y x (bestIndex (swap C) x)
  have h : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  change (1-s)*max a b + s*min a b ≤ (1-p)*max a b + p*min a b
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)]

theorem score_reference {s r : ℚ} (hrs : s ≤ r) (hr : r ≤ 1/2)
    (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ)
    (hx : mixed x) (hy : mixed y) (h : score r R C x y ≤ s*(1-r)/(1-s)) :
    score s R C x y ≤ s := by
  let a := dev R x y (bestIndex R y)
  let b := dev (swap C) y x (bestIndex (swap C) x)
  have hab : 0 ≤ min a b := le_min (best_dev_nonneg hx (bestIndex_spec R y))
    (best_dev_nonneg hy (bestIndex_spec (swap C) x))
  change (1-r)*max a b + r*min a b ≤ s*(1-r)/(1-s) at h
  change (1-s)*max a b + s*min a b ≤ s
  apply le_of_mul_le_mul_right (a := 1-r) _ (by linarith)
  nlinarith only [(le_div_iff₀ (by linarith : 0 < 1-s)).mp h,
    mul_nonneg (sub_nonneg.mpr hrs) hab]

/-- A smaller reference threshold can be used at a different weight while
the returned repair uses the requested precision. -/
theorem fixed_sound_weighted (s w : ℚ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (y : Fin n → ℚ) (hx : mixed x) (hy : mixed y)
    (hs : 0 < s) (hsw : s ≤ w) (hw : w ≤ 1/2)
    (gate : score w R C x y ≤ s*(1-w)/(1-s)) :
    eqm s R C (fixPair s R C x y).1 (fixPair s R C x y).2 := by
  have hw' : (w : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hw
  norm_num at hw'
  apply (weighted_candidate_output s (w : ℝ) R C hR hC x y hx hy
    _ _ (bestIndex_spec _ _) (bestIndex_spec _ _) hs
    (by exact_mod_cast hsw) hw' ?_).1
  rw [← score_cast]
  exact_mod_cast gate

theorem fixed_sound (s : ℚ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (y : Fin n → ℚ) (hx : mixed x) (hy : mixed y)
    (hs : 0 < s) (hh : s ≤ 1/2) (gate : score s R C x y ≤ s) :
    eqm s R C (fixPair s R C x y).1 (fixPair s R C x y).2 := by
  apply fixed_sound_weighted s s R C hR hC x y hx hy hs le_rfl hh
  rwa [mul_div_cancel_right₀ s (show 1-s ≠ 0 by linarith)]

#print axioms fixed_sound
#print axioms score_cast

end Feedback.ApproximateCandidates
