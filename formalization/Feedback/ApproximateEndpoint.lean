import Feedback.ApproximateLP
import Feedback.RationalStage

/-! The separate inexact subroutine on the two endpoint rows. Its primal and
dual thresholds are kept distinct; failure gives strict separation at the
analysis threshold. -/

open scoped BigOperators
namespace Feedback.ApproximateEndpoint
open ApproximateLP RationalStage
variable {m n : ℕ}

/-- Convolution with a fixed weight preserves the payoff interval. -/
private theorem convex_bound {w a g : ℚ} (hw : 0 ≤ w ∧ w ≤ 1)
    (ha : -1 ≤ a ∧ a ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) :
    -1 ≤ (1-w)*a+w*g ∧ (1-w)*a+w*g ≤ 1 := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (show (-1 : ℚ) ≤ g by linarith [hg.1]) hw.1)
  have hu := add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left hg.2 hw.1)
  constructor <;> linarith

theorem endpoint_bounds (p : ℚ) (R : Fin m → Fin n → ℚ) (base gap : Fin n → ℚ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (hb : ∀ j, 0 ≤ base j ∧ base j ≤ 1) (hg : ∀ j, 0 ≤ gap j ∧ gap j ≤ 1) :
    ∀ i j, -1 ≤ endpoint p R base gap i j ∧ endpoint p R base gap i j ≤ 1 := by
  rintro (i | i) j
  · exact convex_bound hp ⟨by linarith [(hR i j).1, (hb j).2],
      by linarith [(hR i j).2, (hb j).1]⟩ (hg j)
  · have h := convex_bound (w := 1-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
      (a := R i j-base j) ⟨by linarith [(hR i j).1, (hb j).2],
        by linarith [(hR i j).2, (hb j).1]⟩ (hg j)
    simpa only [endpoint, sub_sub_cancel] using h

/-- Preserve both strategies and extremal values while restoring the
two distinct mathematical labels for each input row. -/
def restore {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) {v : ℚ}
    (e : ι ≃ Fin m) (z : Certificate (fun k j => A (e.symm k) j) v) : Certificate A v where
  x := fun i => z.x (e i)
  y := z.y
  lower := z.lower
  upper := z.upper
  x_nonneg := fun i => z.x_nonneg (e i)
  x_sum := (e.sum_comp z.x).trans z.x_sum
  y_nonneg := z.y_nonneg
  y_sum := z.y_sum
  primal i := by simpa using z.primal (e i)
  dual j := by
    have h := e.sum_comp (fun k => z.x k * A (e.symm k) j)
    simpa only [Equiv.symm_apply_apply] using (z.dual j).trans_eq h.symm
  gap := z.gap

/-- The rational endpoint oracle, in the indexing actually used by the LP. -/
def oracle [NeZero m] [NeZero n] (p : ℚ) (R : Fin m → Fin n → ℚ) (base gap : Fin n → ℚ)
    (N : ℕ) (hN : 0 < N) (hp : 0 ≤ p ∧ p ≤ 1)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hb : ∀ j, 0 ≤ base j ∧ base j ≤ 1)
    (hg : ∀ j, 0 ≤ gap j ∧ gap j ≤ 1) : Certificate (endpoint p R base gap) (1/(N : ℚ)) := by
  letI : NeZero (m+m) := ⟨by have := NeZero.pos m; omega⟩
  let e : (Fin m ⊕ Fin m) ≃ Fin (m+m) := finSumFinEquiv
  exact restore (endpoint p R base gap) e (solve _ N hN
    (fun k j => endpoint_bounds _ _ _ _ hp hR hb hg (e.symm k) j))

/-- Both bounds and the common feedback distribution in the real semantics. -/
structure Bounds (p : ℝ) (R : Fin m → Fin n → ℝ) (base gap : Fin n → ℝ) (ε : ℝ) where
  π : DualWeights m
  y : Fin n → ℝ
  y_mix : isRowMix y
  lower : ℝ
  upper : ℝ
  width : upper - lower ≤ ε
  primal : ∀ k, (∑ j, endpointMatrix p R base gap k j * y j) ≤ upper
  dual : ∀ j, lower ≤ dualScore p π (fun i => R i j) (base j) (gap j)

noncomputable def adapt {p ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : Certificate (endpoint p R base gap) ε) :
    Bounds p (castMatrix R) (fun j => base j) (fun j => gap j) ε where
  π := endpointCert (fun k => (z.x k : ℝ)) (simplex_cast ⟨z.x_nonneg, z.x_sum⟩)
  y := fun j => z.y j
  y_mix := simplex_cast ⟨z.y_nonneg, z.y_sum⟩
  lower := z.lower
  upper := z.upper
  width := by exact_mod_cast z.gap
  primal k := by
    change (∑ j, endpointMatrix p (fun i j => (R i j : ℝ)) _ _ k j * (z.y j : ℝ)) ≤ _
    simp_rw [← endpoint_cast]
    exact_mod_cast z.primal k
  dual j := by
    have h : (z.lower : ℝ) ≤ ∑ k, (z.x k : ℝ) * (endpoint p R base gap k j : ℝ) := by
      exact_mod_cast z.dual j
    simpa only [endpoint_cast, Fintype.sum_sum_type, dualScore, endpointCert,
      castMatrix, endpointMatrix, Finset.sum_add_distrib] using h

theorem Bounds.separates {p ε t : ℝ} {R : Fin m → Fin n → ℝ} {base gap : Fin n → ℝ}
    (z : Bounds p R base gap ε) (hf : t + ε < z.upper) :
    ∀ j, t < dualScore p z.π (fun i => R i j) (base j) (gap j) :=
  fun j => (show t < z.lower by linarith [z.width]).trans_le (z.dual j)

theorem Bounds.passes {p ε t : ℝ} {R : Fin m → Fin n → ℝ} {base gap : Fin n → ℝ}
    (z : Bounds p R base gap ε) (hp : z.upper ≤ t) :
    ∀ k, (∑ j, endpointMatrix p R base gap k j*z.y j) ≤ t := fun k => (z.primal k).trans hp

def feedbackQ {p ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : Certificate (endpoint p R base gap) ε) (i : Fin m) : ℚ :=
  ((1-p)*z.x (.inl i) + p*z.x (.inr i)) /
    (1 - ∑ k, (p*z.x (.inl k) + (1-p)*z.x (.inr k)))

theorem feedbackQ_cast {p ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : Certificate (endpoint p R base gap) ε) :
    (fun i => (feedbackQ z i : ℝ)) = feedbackRow p (adapt z).π := by
  funext i
  simp [feedbackQ, feedbackRow, parentMass, dualWeight, adapt, endpointCert]

theorem feedback_rational {p ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : Certificate (endpoint p R base gap) ε) : RatVector (feedbackRow p (adapt z).π) :=
  ⟨feedbackQ z, feedbackQ_cast z⟩

#print axioms oracle
#print axioms adapt
#print axioms Bounds.separates
#print axioms feedback_rational

/-- The center test at the inner weight remains sound at the larger
published target when the two thresholds differ by the oracle tolerance. -/
theorem accepted_center [Nonempty (Fin m)] [Nonempty (Fin n)] {p ε s : ℝ}
    (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (z : Bounds p R (WeightedTest.base R x) (WeightedTest.gap C x) ε)
    (hp : 0 ≤ p) (hh : p ≤ 1/2) (hps : p ≤ s) (hs : p+ε ≤ s) (hU : z.upper ≤ p+ε) :
    WeightedTest.psi s (WeightedTest.rowRegret R x z.y) (WeightedTest.colRegret C x z.y) ≤ s := by
  let a := WeightedTest.rowRegret R x z.y
  let b := WeightedTest.colRegret C x z.y
  have hw : WeightedTest.psi p a b ≤ p+ε :=
    (WeightedTest.psi_le_iff_all_endpoint_rows hp hh R C x z.y z.y_mix _).2 (z.passes hU)
  have hab : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  have hm : WeightedTest.psi s a b ≤ WeightedTest.psi p a b := by
    dsimp only [WeightedTest.psi]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hps) (sub_nonneg.mpr hab)]
  exact hm.trans (hw.trans hs)

/-- A failed reference call supplies one common weight for the entire
feedback payoff table, at the uninflated analysis threshold. -/
theorem failed_reference [Nonempty (Fin n)] {p ε b : ℝ}
    (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (z : Bounds p R (WeightedTest.base R x) (WeightedTest.gap C x) ε)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hp : 0 < p) (hh : p ≤ 1/2) (hx : isRowMix x) (hf : b+ε < z.upper) :
    let η := dualWeight p z.π
    p ≤ η ∧ η ≤ 1-p ∧ ∀ j, (1-η)*WeightedTest.base R x j + η*WeightedTest.base C x j < 1-b := by
  obtain ⟨j, hj⟩ := WeightedTest.top_attained (WeightedTest.base C x)
  obtain ⟨lo, hi⟩ := dualWeight_bounds p z.π hh
  refine ⟨lo, hi, dual_halfplane p b z.π x R C j hp hh hx hR hC ?_⟩
  intro k
  simpa only [WeightedTest.gap, hj, WeightedTest.base] using z.separates hf k

#print axioms accepted_center
#print axioms failed_reference

/-- Approximate initialization. Two small upper bounds certify the cross
pair. A large upper bound yields a genuine security margin at the inner
threshold for that same player's returned maximizing strategy. -/
theorem security_dispatch (R C : Fin m → Fin n → ℚ) {ε p s : ℚ}
    (r : Certificate R ε) (c : Certificate (fun j i => C i j) ε)
    (hR : ∀ i j, 0 ≤ R i j) (hC : ∀ i j, 0 ≤ C i j) (hs : p+ε ≤ s) :
    (r.upper ≤ s ∧ c.upper ≤ s ∧
      AlgorithmInit.RegretsLE s (castMatrix R) (castMatrix C) (fun i => c.y i) (fun j => r.y j)) ∨
    (p < r.lower ∧ ∀ j, r.lower ≤ ∑ i, r.x i * R i j) ∨
    (p < c.lower ∧ ∀ i, c.lower ≤ ∑ j, c.x j * C i j) := by
  by_cases hru : r.upper ≤ s
  · by_cases hcu : c.upper ≤ s
    · refine Or.inl ⟨hru, hcu, ?_, ?_⟩
      · intro i
        have h1 : rowPay (fun j => (r.y j : ℝ)) (castMatrix R i) ≤ (s : ℝ) := by
          have h : (∑ j, (R i j : ℝ) * (r.y j : ℝ)) ≤ (s : ℝ) := by exact_mod_cast (r.primal i).trans hru
          simpa only [rowPay, castMatrix, mul_comm] using h
        have h0 : 0 ≤ rowPay (fun k => (c.y k : ℝ))
            (fun k => rowPay (fun j => (r.y j : ℝ)) (castMatrix R k)) := by
          dsimp only [rowPay, castMatrix]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast c.y_nonneg k)
            (Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast r.y_nonneg j) (by exact_mod_cast hR k j))
        exact (sub_le_self _ h0).trans h1
      · intro j
        have h1 : rowPay (fun i => (c.y i : ℝ)) (fun i => castMatrix C i j) ≤ (s : ℝ) := by
          have h : (∑ i, (C i j : ℝ) * (c.y i : ℝ)) ≤ (s : ℝ) := by exact_mod_cast (c.primal j).trans hcu
          simpa only [rowPay, castMatrix, mul_comm] using h
        have h0 : 0 ≤ rowPay (fun l => (r.y l : ℝ))
            (fun l => rowPay (fun i => (c.y i : ℝ)) (fun i => castMatrix C i l)) := by
          dsimp only [rowPay, castMatrix]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (by exact_mod_cast r.y_nonneg l)
            (Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast c.y_nonneg i) (by exact_mod_cast hC i l))
        exact (sub_le_self _ h0).trans h1
    · exact Or.inr (Or.inr ⟨by linarith [c.gap], c.dual⟩)
  · exact Or.inr (Or.inl ⟨by linarith [r.gap], r.dual⟩)

#print axioms security_dispatch

/-- A strict approximate lower bound excludes every feasible trial column.
Consequently any exact saddle of this same program is a valid analysis
witness, independently of the numerical routine used to obtain the row. -/
theorem Bounds.exact_reference_fails {p ε b : ℝ} {R : Fin m → Fin n → ℝ}
    {base gap : Fin n → ℝ} (z : Bounds p R base gap ε)
    (hf : b+ε < z.upper) (w : EndpointSaddle p R base gap) : b < w.value := by
  have hd (j : Fin n) := z.dual j
  have hl : z.lower ≤ w.value := by
    calc
      z.lower = ∑ j, w.y j * z.lower := by rw [← Finset.sum_mul, w.y_mix.2, one_mul]
      _ ≤ ∑ j, w.y j * dualScore p z.π (fun i => R i j) (base j) (gap j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hd j) (w.y_mix.1 j))
      _ = _ := endpoint_bilinear z.π
      _ ≤ ∑ i, (z.π.low i + z.π.high i) * w.value := Finset.sum_le_sum (fun i _ => by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (w.primal (.inl i)) (z.π.low_nonneg i))
          (mul_le_mul_of_nonneg_left (w.primal (.inr i)) (z.π.high_nonneg i)))
      _ = w.value := by rw [← Finset.sum_mul, z.π.mass, one_mul]
  linarith [z.width]

#print axioms Bounds.exact_reference_fails

theorem Bounds.exact_reference_score [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p ε b : ℝ} (hp : 0 ≤ p) (hh : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (z : Bounds p R (WeightedTest.base R x) (WeightedTest.gap C x) ε)
    (hf : b+ε < z.upper) (w : EndpointSaddle p R (WeightedTest.base R x) (WeightedTest.gap C x)) :
    b < WeightedTest.psi p (WeightedTest.rowRegret R x w.y) (WeightedTest.colRegret C x w.y) := by
  apply lt_of_not_ge
  intro h
  have hd := w.value_le_of_feasible w.y_mix
    ((WeightedTest.psi_le_iff_all_endpoint_rows hp hh R C x w.y w.y_mix b).mp h)
  exact (not_le.mpr (z.exact_reference_fails hf w)) hd

#print axioms Bounds.exact_reference_score





end Feedback.ApproximateEndpoint

