import Feedback.Prefix
import Feedback.AlgorithmExit

/-! Fixed choices in the two endpoint programs determine the branch bank
recursively. The reference program tests the row feedback of the first one.
The continuation below is used only up to the first passing round. -/
noncomputable section
namespace Feedback.FilterAlgorithm
open WeightedTest

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℝ)

abbrev Selector :=
  ∀ (p : ℝ) (x : Fin m → ℝ), EndpointSaddle p R (base R x) (gap C x)

def exactSelector : Selector R C :=
  fun p x => Classical.choice (endpoint_saddle_exists p R (base R x) (gap C x))

variable (solve : Selector R C) (c : Clock) (s : ℝ) (anchor : Fin m → ℝ)

def centerOf (b : ℕ → Fin m → ℝ) : Fin m → ℝ :=
  anchoredRows anchor (fun k : Fin c.K => b k.val)

def bank : ℕ → ℕ → Fin m → ℝ
  | 0 => fun _ => AlgorithmExit.pureAt (⟨0, Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt⟩ : Fin m)
  | t+1 => fun k =>
    let old := bank t
    let q := feedbackRow s (solve s (centerOf c anchor old)).π
    gridRow (c.D m) (mixRows (rate c.h k) (old k) q)

def center (t : ℕ) := centerOf c anchor (bank R C solve c s anchor t)

theorem bank_mix (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2) (t k : ℕ) :
    isRowMix (bank R C solve c s anchor t k) := by
  induction t with
  | zero => exact AlgorithmExit.pure_mixed _
  | succ t ih =>
    have hr := rowMix_mixture (rate c.h k)
      ⟨(rate_pos c.h_pos k).le,rate_le_one c.h_pos c.h_le_one k⟩ ih
      (feedbackRow_mix s (solve s (center R C solve c s anchor t)).π hs hs')
    have hg := largestRemainder_spec _ (c.D_pos hm) hr.1 hr.2
    exact ⟨hg.2.2.1,hg.2.1⟩

theorem center_mix (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2)
    (ha : isRowMix anchor) (t : ℕ) : isRowMix (center R C solve c s anchor t) :=
  rowMix_anchor c.K_pos ha (fun k => bank_mix R C solve c s anchor hm hs hs' t k.val)

def Pass (t : ℕ) : Prop :=
  let x := center R C solve c s anchor t
  let sol := solve s x
  let q := feedbackRow s sol.π
  sol.value ≤ s ∨ (∃ j : Fin n, psi s (rowRegret R q (AlgorithmExit.pureAt j))
      (colRegret C q (AlgorithmExit.pureAt j)) ≤ s)
    ∨ (solve (1/5) q).value ≤ s*(1-1/5)/(1-s)

/-- A bounded simulation returns the repaired pair from the first passing
round. Its value is `none` precisely when every round fails. -/
def output : Option ((Fin m → ℝ) × (Fin n → ℝ)) := by
  classical
  exact if h : ∃ t, t < c.T ∧ Pass R C solve c s anchor t then
    let x := center R C solve c s anchor (Nat.find h)
    let first := solve s x
    let second := solve (1/5) (feedbackRow s first.π)
    some (AlgorithmExit.roundOutput R C x first second)
  else none

theorem output_none_iff : output R C solve c s anchor = none ↔
    ∀ t < c.T, ¬ Pass R C solve c s anchor t := by
  classical
  unfold output
  split_ifs with h
  · obtain ⟨t,ht,hp⟩ := h
    simp only [false_iff]
    exact fun hall => hall t ht hp
  · simp only [true_iff]
    exact fun t ht hp => h ⟨t,ht,hp⟩

theorem output_sound (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/5)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (ha : isRowMix anchor) {pair} (h : output R C solve c s anchor = some pair) :
    AlgorithmExit.eqm s R C pair.1 pair.2 := by
  classical
  unfold output at h
  split_ifs at h with hstop
  · obtain rfl := Option.some.inj h
    let t := Nat.find hstop
    let x := center R C solve c s anchor t
    exact AlgorithmExit.roundOutput_sound R C hR hC x
      (center_mix R C solve c s anchor hm hs (by linarith) ha t) hs hs' (by norm_num)
      (solve s x) (solve (1/5) (feedbackRow s (solve s x).π)) (Nat.find_spec hstop).2

def best (x : Fin m → ℝ) : Fin n := Classical.choose (top_attained (base C x))

omit [Nonempty (Fin m)] in
theorem best_eq (x : Fin m → ℝ) : top (base C x) = base C x (best C x) :=
  Classical.choose_spec (top_attained _)

theorem bank_center_eq (t : ℕ) :
    bankCenter c.K anchor (fun k v => bank R C solve c s anchor v k) t =
      center R C solve c s anchor t := rfl

/-- All three failed gates provide the precise inputs used by the analysis.
The first return value supplies every past first-dual certificate through
weak duality. The reference weight is the one used at this same time. -/
def failedRun (hm : 0 < m) (hs : 0 < s) (hh : s ≤ 1/2) (value : ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) (ha : isRowMix anchor)
    (security : ∀ j, value ≤ base R anchor j)
    (hfail : ∀ t < c.T, ¬ Pass R C solve c s anchor t) :
    MatrixRun m n c.K c.T (c.D m) c.h s value := by
  refine MatrixRun.ofFailedFirstOutputs R C anchor (fun k v => bank R C solve c s anchor v k)
    (fun t => best C (center R C solve c s anchor t))
    (fun t => solve s (center R C solve c s anchor t)) hR hC ha ?_ security
    hs hh c.h_pos c.h_le_one (c.D_pos hm) ?_ ?_ ?_
  · intro k hk
    exact ⟨fun i => by simp only [bank, AlgorithmExit.pureAt]; split <;> norm_num,
      by simp [bank, AlgorithmExit.pureAt]⟩
  · intro t _
    dsimp only
    intro j
    exact (le_top (base C (center R C solve c s anchor t)) j).trans_eq
      (best_eq C (center R C solve c s anchor t))
  · intro t ht
    let x := center R C solve c s anchor t
    let sol := solve s x
    have hv : s < sol.value := lt_of_not_ge fun h => hfail t ht (Or.inl h)
    change s < psi s (rowRegret R x sol.y) (colRegret C x sol.y)
    apply lt_of_not_ge
    intro h
    exact (not_le.mpr hv) <| sol.value_le_of_feasible sol.y_mix
      ((psi_le_iff_all_endpoint_rows hs.le hh R C x sol.y sol.y_mix s).mp h)
  · intro k hk t ht
    rfl

theorem failed_reference (hs : 0 < s) (hs' : s ≤ 1/2)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (t : ℕ) (failed : ¬ Pass R C solve c s anchor t) :
    let q := feedbackRow s (solve s (center R C solve c s anchor t)).π
    let η := dualWeight (1/5) (solve (1/5) q).π
    1/5 ≤ η ∧ η ≤ 1-1/5 ∧
      ∀ j, (1-η)*base R q j + η*base C q j < 1-s*(1-1/5)/(1-s) := by
  let q := feedbackRow s (solve s (center R C solve c s anchor t)).π
  let sol := solve (1/5) q
  let b := s*(1-1/5)/(1-s)
  have hf : b < sol.value := lt_of_not_ge fun h => failed (Or.inr (Or.inr h))
  obtain ⟨lo, hi⟩ := dualWeight_bounds (1/5) sol.π (by norm_num)
  refine ⟨lo, hi, dual_halfplane (1/5) b sol.π q R C (best C q)
    (by norm_num) (by norm_num) (feedbackRow_mix s _ hs hs') hR hC ?_⟩
  intro j
  have hj := hf.trans_le (sol.dual j)
  simpa only [gap, best_eq C q, base] using hj

/-- Even the reference gate on its own enforces the normalized sum constraint.
The proof uses its one common weight and both payoff upper bounds. -/
theorem sum_of_reference {x y η s : ℝ}
    (hη : 1/5 ≤ η) (hη' : η ≤ 1-1/5)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (half : (1-η)*x+η*y < 1-s*(1-1/5)/(1-s)) :
    x+y < 2-s/(1-s) := by
  have h₁ := mul_le_mul_of_nonneg_right (show 1-η ≤ 1-1/5 by linarith) (sub_nonneg.mpr hx)
  have h₂ := mul_le_mul_of_nonneg_right hη' (sub_nonneg.mpr hy)
  have he : s*(1-1/5)/(1-s) = (1-1/5)*(s/(1-s)) := by ring
  rw [he] at half
  linarith only [half,h₁,h₂]

/-- The failed loop supplies one reference weight for all columns at each
source round, on the very matrices and first-LP feedback of its MatrixRun. -/
theorem failedRun_feedback (hm : 0 < m) (hs : 0 < s) (hh : s ≤ 1/2) (value : ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) (ha : isRowMix anchor)
    (security : ∀ j, value ≤ base R anchor j)
    (hfail : ∀ t < c.T, ¬ Pass R C solve c s anchor t) :
    let z := failedRun R C solve c s anchor hm hs hh value hR hC ha security hfail
    ∃ η : ℕ → ℝ, ∀ t < c.T, 1/5 ≤ η t ∧ η t ≤ 1-1/5 ∧
      ∀ j, let q := feedbackRow s (z.firstDual t)
           let X := base z.R q j
           let Y := base z.C q j
           (1-η t)*X+η t*Y < 1-s*(1-1/5)/(1-s) ∧ X+Y < 2-s/(1-s) := by
  let q (t : ℕ) := feedbackRow s (solve s (center R C solve c s anchor t)).π
  refine ⟨fun t => dualWeight (1/5) (solve (1/5) (q t)).π, ?_⟩
  intro t ht
  obtain ⟨hlo,hhi,htab⟩ := failed_reference R C solve c s anchor hs hh hR hC t (hfail t ht)
  refine ⟨hlo,hhi,fun j => ⟨htab j,?_⟩⟩
  have hmix : isRowMix (q t) := feedbackRow_mix s _ hs hh
  exact sum_of_reference hlo hhi (rowPay_bounds _ _ hmix (fun i => hR i j)).2
    (rowPay_bounds _ _ hmix (fun i => hC i j)).2 (htab j)

end Feedback.FilterAlgorithm
