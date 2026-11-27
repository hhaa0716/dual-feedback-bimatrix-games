import ResourceAudit.CenterEncoding
import Feedback.ClockRational
import ResourceAudit.GridIntegerSorting

/-! Exact finite arithmetic for the filter update before the row is reset to
the fixed grid. A common denominator also permits integer comparison of the
fractional remainders, including their deterministic index tie break. -/
open scoped BigOperators
namespace Feedback.GridTransitionEncoding

/-- The numerator of the new unrounded coordinate for step weight w/P,
old mass u/D and feedback mass v/Q. Multiplication by the grid size D
cancels one factor in the common denominator. -/
def stepNumer (D Q P w u v : ℕ) : ℕ := (P-w)*u*Q + w*v*D

theorem stepNumer_le {D Q P w u v : ℕ} (hw : w ≤ P) (hu : u ≤ D) (hv : v ≤ Q) :
    stepNumer D Q P w u v ≤ P*D*Q := by
  calc
    _ ≤ (P-w)*D*Q + w*Q*D := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
    _ = ((P-w)+w)*(D*Q) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hw]; ring

theorem scaled_step {D Q P w u v : ℕ}
    (hD : 0 < D) (hQ : 0 < Q) (hP : 0 < P) (hw : w ≤ P) :
    let val := (1-(w:ℝ)/P)*((u:ℝ)/D) + ((w:ℝ)/P)*((v:ℝ)/Q)
    val = (stepNumer D Q P w u v : ℝ)/(P*D*Q : ℕ) ∧
      (D:ℝ)*val = (stepNumer D Q P w u v : ℝ)/(P*Q : ℕ) := by
  dsimp only
  have d0 : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have q0 : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have p0 : (P:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  simp only [stepNumer, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw]
  constructor <;> field_simp

noncomputable def stepExponent (c : Clock) (m b : ℕ) : ℕ :=
  (c.T.log2+1) + CenterEncoding.centerExponent c m b

/-- Both pre-round common denominators and every old/new partial product
are bounded by T·D·Q. Its binary length is polynomial whenever the first
LP feedback has a polynomial-size common denominator Q. -/
theorem step_size (c : Clock) {m Q b : ℕ} (hb : Q ≤ 2^b) :
    c.T*c.D m*Q ≤ 2^(stepExponent c m b) := by
  have hclock : c.T ≤ 2^(c.T.log2+1) := ((Nat.log2_lt c.T_pos.ne').mp (Nat.lt_succ_self _)).le
  have hk : 1 ≤ 4*c.K := by have := c.K_pos; omega
  have g : c.D m * Q ≤ 4*c.K*c.D m*Q := by
    apply Nat.mul_le_mul_right
    calc
      _ = 1*c.D m := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  calc
    _ = c.T*(c.D m*Q) := Nat.mul_assoc .. 
    _ ≤ 2^(c.T.log2+1) * 2^(CenterEncoding.centerExponent c m b) :=
        Nat.mul_le_mul hclock (g.trans (CenterEncoding.center_den_bound c hb))
    _ = _ := (pow_add ..).symm

/-- A branch update from given integer representations, independent of
the choice of representative. Each coordinate of the returned vector is
the actual next grid numerator. -/
def integerStep {m : ℕ} (D Q P w : ℕ) (u v : Fin m → ℕ) (i : Fin m) : ℕ :=
  GridIntegerSorting.count D (P*Q) (fun j => stepNumer D Q P w (u j) (v j)) i

theorem integerStep_eq {m D Q P w : ℕ} {u v : Fin m → ℕ} {old feedback : Fin m → ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hP : 0 < P) (hw : w ≤ P)
    (hu : ∀ i, old i = (u i : ℝ)/D) (hv : ∀ i, feedback i = (v i : ℝ)/Q) (i : Fin m) :
    gridRow D (mixRows ((w:ℝ)/P) old feedback) i = (integerStep D Q P w u v i : ℝ)/D := by
  let x := mixRows ((w:ℝ)/P) old feedback
  have hs (j : Fin m) : (D:ℝ)*x j =
      (stepNumer D Q P w (u j) (v j) : ℝ)/(P*Q : ℕ) := by
    dsimp only [x,mixRows]
    rw [hu,hv]
    exact (scaled_step hD hQ hP hw).2
  change (gridCount D x (roundedGridIndices D x) i : ℝ)/D = _
  exact congrArg (fun k : ℕ => (k : ℝ)/D) (GridIntegerSorting.count_eq (Nat.mul_pos hP hQ) hs i)

noncomputable section
variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- For the actual first-dual feedback, the physical bank update at every
valid scale is obtained by integer division and the same finite sort.
The integers N are shared by the pre-round coordinate and its scaled
floor/remainder input. The formula holds for every time and tie case. -/
theorem actual_step (R C : Fin m → Fin n → ℝ) (solve : FilterAlgorithm.Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ) (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (k : Fin c.K) {Q b : ℕ} (hQ : 0 < Q) (hb : Q ≤ 2^b)
    (hq : CenterEncoding.OnGrid Q (feedbackRow s (solve s (FilterAlgorithm.center R C solve c s anchor t)).π)) :
    let old := FilterAlgorithm.bank R C solve c s anchor t k.val
    let q := feedbackRow s (solve s (FilterAlgorithm.center R C solve c s anchor t)).π
    let x := mixRows (rate c.h k.val) old q
    ∃ N : Fin m → ℕ,
      c.T*c.D m*Q ≤ 2^(stepExponent c m b) ∧
      (∀ i, N i ≤ c.T*c.D m*Q ∧ x i = (N i : ℝ)/(c.T*c.D m*Q : ℕ) ∧
        (c.D m:ℝ)*x i = (N i:ℝ)/(c.T*Q : ℕ)) ∧
      (∀ i, FilterAlgorithm.bank R C solve c s anchor (t+1) k.val i =
        (GridIntegerSorting.count (c.D m) (c.T*Q) N i : ℝ) / c.D m) := by
  dsimp only
  obtain ⟨u,hu⟩ := CenterEncoding.bank_onGrid R C solve c s anchor hm hs hs' t k.val
  obtain ⟨v,hv⟩ := hq
  obtain ⟨hT,hclock⟩ := ClockRational.rate_encoding c
  obtain ⟨hw,he,_⟩ := hclock k
  let N (i : Fin m) := stepNumer (c.D m) Q c.T (ClockRational.rateNum c k) (u i) (v i)
  let x := mixRows (rate c.h k.val) (FilterAlgorithm.bank R C solve c s anchor t k.val)
    (feedbackRow s (solve s (FilterAlgorithm.center R C solve c s anchor t)).π)
  have rep (i : Fin m) : x i = (N i : ℝ)/(c.T*c.D m*Q : ℕ) ∧
      (c.D m:ℝ)*x i = (N i:ℝ)/(c.T*Q : ℕ) := by
    dsimp only [x, mixRows]
    rw [(hu i).2,(hv i).2,he]
    exact scaled_step (c.D_pos hm) hQ hT hw
  refine ⟨N,step_size c hb,fun i => ⟨stepNumer_le hw (hu i).1 (hv i).1, rep i⟩, fun i => ?_⟩
  change (gridCount (c.D m) x (roundedGridIndices (c.D m) x) i : ℝ) / c.D m = _
  rw [GridIntegerSorting.count_eq (Nat.mul_pos hT hQ) (fun j => (rep j).2) i]

omit [Nonempty (Fin m)] in
/-- Start directly from reduced coordinate bounds for the row that the
first LP actually returned. The common grid used by the integer step
may be taken as the product of the feedback denominators. -/
theorem first_feedback_grid {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (π : DualWeights m) (q : Fin m → ℚ)
    (he : RationalGateOutput.lit q = feedbackRow p π) {f : ℕ}
    (hf : ∀ i, (q i).den ≤ 2^f) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2^(f*m) ∧ CenterEncoding.OnGrid Q (feedbackRow p π) := by
  rw [← he]
  exact CenterEncoding.onGrid_of_rational q (he.symm ▸ feedbackRow_mix p π hp hp') hf

#print axioms actual_step
end
end Feedback.GridTransitionEncoding



