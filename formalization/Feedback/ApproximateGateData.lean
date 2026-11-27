import Feedback.ApproximateCachedEndpoint
import Feedback.ExecutableQuery
import Feedback.RationalGateOutput

/-! Rational data supplied to each round's endpoint oracle, together with
the interpretation of its unchanged primal and dual data on the real game. -/
open scoped BigOperators
namespace Feedback.ApproximateGateData

open AlgorithmExit RationalGateOutput

variable {m n : ℕ}

def baseQ (M : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (j : Fin n) : ℚ :=
  ∑ i, x i * M i j

def gapQ [NeZero n] (C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (j : Fin n) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (baseQ C x) - baseQ C x j

/-- Hold both column-payoff arrays and the maximum column payoff before
forming the gap array. Only the row payoffs and the gaps enter the LP. -/
def storedColumns [NeZero n] (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    (Fin n → ℚ) × (Fin n → ℚ) :=
  let rowBase := ExecutableQuery.cache (baseQ R x)
  let colBase := ExecutableQuery.cache (baseQ C x)
  let top := Finset.univ.sup' Finset.univ_nonempty colBase
  (rowBase, ExecutableQuery.cache (fun j => top - colBase j))

theorem storedColumns_eq [NeZero n] (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    storedColumns R C x = (baseQ R x, gapQ C x) := by
  have hc (f : Fin n → ℚ) : ExecutableQuery.cache f = f :=
    funext (ExecutableQuery.cache_apply f)
  simp only [storedColumns, hc]
  rfl

def tol : ℚ := 1 / ((2^49 : ℕ) : ℚ)

theorem baseQ_cast (M : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    (fun j => (baseQ M x j : ℝ)) = WeightedTest.base (table M) (lit x) := by
  ext j
  simp [baseQ, WeightedTest.base, rowPay, table, lit]

theorem gapQ_cast [NeZero n] (C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    (fun j => (gapQ C x j : ℝ)) = WeightedTest.gap (table C) (lit x) := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (baseQ C x) Finset.univ_nonempty
  have hj' (k : Fin n) : baseQ C x k ≤ baseQ C x j := hj k (Finset.mem_univ _)
  have hrat : Finset.univ.sup' Finset.univ_nonempty (baseQ C x) = baseQ C x j :=
    le_antisymm (Finset.sup'_le _ _ hj) (Finset.le_sup' _ (Finset.mem_univ _))
  have hreal : WeightedTest.top (WeightedTest.base (table C) (lit x)) =
      (baseQ C x j : ℝ) := by
    rw [← baseQ_cast]
    apply le_antisymm (Finset.sup'_le _ _ (fun k _ => ?_)) (Finset.le_sup' _ (Finset.mem_univ j))
    exact_mod_cast hj' k
  funext k
  rw [gapQ, Rat.cast_sub, hrat, WeightedTest.gap, hreal, ←baseQ_cast]

private theorem base_unit (M : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (hx : mixed x) (j : Fin n) :
    0 ≤ baseQ M x j ∧ baseQ M x j ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (hM i j).1), ?_⟩
  calc
    baseQ M x j ≤ ∑ i, x i * 1 := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hM i j).2 (hx.1 i))
    _ = 1 := by simpa using hx.2

private theorem gap_unit [NeZero n] (C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) (hx : mixed x) (j : Fin n) :
    0 ≤ gapQ C x j ∧ gapQ C x j ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ _)),
    (sub_le_self _ (base_unit C x hC hx j).1).trans
      (Finset.sup'_le _ _ (fun i _ => (base_unit C x hC hx i).2))⟩

variable [NeZero m] [NeZero n]
variable (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
variable (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
variable (hx : mixed x) (hw : 0 ≤ w ∧ w ≤ 1)

private def solveStored (columns : (Fin n → ℚ) × (Fin n → ℚ))
    (hc : columns = (baseQ R x, gapQ C x)) :
    ApproximateLP.Certificate (RationalStage.endpoint w R (baseQ R x) (gapQ C x)) tol :=
  let z := ApproximateEndpoint.oracleCached w R columns.1 columns.2 (2^49)
    (by positivity) hw hR (by rw [hc]; exact base_unit R x hR hx)
    (by rw [hc]; exact gap_unit C x hC hx)
  cast (congrArg (fun a : (Fin n → ℚ) × (Fin n → ℚ) =>
    ApproximateLP.Certificate (RationalStage.endpoint w R a.1 a.2) tol) hc) z

private theorem solveStored_eq (columns : (Fin n → ℚ) × (Fin n → ℚ))
    (hc : columns = (baseQ R x, gapQ C x)) :
    solveStored w R C x hR hC hx hw columns hc =
      ApproximateEndpoint.oracle w R _ _ (2^49) (by positivity) hw hR
        (base_unit R x hR hx) (gap_unit C x hC hx) := by
  subst columns
  exact ApproximateEndpoint.oracleCached_eq_oracle w R _ _ _ _ _ _ _ _

def solveAt : ApproximateLP.Certificate (RationalStage.endpoint w R (baseQ R x) (gapQ C x)) tol :=
  solveStored w R C x hR hC hx hw (storedColumns R C x) (storedColumns_eq R C x)

/-- The cached endpoint routine and the original mathematical oracle
return the identical rational certificate on this center. -/
theorem solveAt_eq_raw : solveAt w R C x hR hC hx hw =
    ApproximateEndpoint.oracle w R _ _ (2^49) (by positivity) hw hR
      (base_unit R x hR hx) (gap_unit C x hC hx) :=
  solveStored_eq w R C x hR hC hx hw _ _

noncomputable def boundsAt : ApproximateEndpoint.Bounds w (table R)
    (WeightedTest.base (table R) (lit x)) (WeightedTest.gap (table C) (lit x)) tol := by
  let a := ApproximateEndpoint.adapt (solveAt w R C x hR hC hx hw)
  exact {
    π := a.π
    y := a.y
    y_mix := a.y_mix
    lower := a.lower
    upper := a.upper
    width := a.width
    primal := by rw [←baseQ_cast, ←gapQ_cast]; exact a.primal
    dual := by rw [←baseQ_cast, ←gapQ_cast]; exact a.dual
  }

theorem boundsAt_y : (boundsAt w R C x hR hC hx hw).y =
    lit (solveAt w R C x hR hC hx hw).y := rfl

theorem boundsAt_upper : (boundsAt w R C x hR hC hx hw).upper =
    ((solveAt w R C x hR hC hx hw).upper : ℝ) := rfl

theorem boundsAt_lower : (boundsAt w R C x hR hC hx hw).lower =
    ((solveAt w R C x hR hC hx hw).lower : ℝ) := rfl

def feedbackAt : Fin m → ℚ :=
  ApproximateEndpoint.feedbackQ (solveAt w R C x hR hC hx hw)

theorem feedbackAt_cast : lit (feedbackAt w R C x hR hC hx hw) =
    feedbackRow w (boundsAt w R C x hR hC hx hw).π :=
  ApproximateEndpoint.feedbackQ_cast _

theorem mixed_feedbackAt (hwpos : 0 < w) (hwhalf : w ≤ 1/2) :
    mixed (feedbackAt w R C x hR hC hx hw) := by
  apply (mixed_cast_iff _).mp
  rw [feedbackAt_cast]
  have hh : (w : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hwhalf
  exact feedbackRow_mix _ _ (by exact_mod_cast hwpos) (by simpa using hh)

#print axioms solveAt
#print axioms boundsAt
#print axioms mixed_feedbackAt

end Feedback.ApproximateGateData
