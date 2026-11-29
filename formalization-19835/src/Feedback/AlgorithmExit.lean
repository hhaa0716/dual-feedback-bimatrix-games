import Feedback.Duality
import Feedback.ExitLPBridge
import Feedback.AlgorithmInit

/-! The exit rule for finite bimatrix games, over an arbitrary linear ordered
field. In particular, rational input strategies give rational output
coordinates by the displayed formula. -/

open scoped BigOperators
namespace Feedback.AlgorithmExit

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {m n : ℕ}

def mixed (x : Fin m → F) : Prop := (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1

def pay (x a : Fin m → F) : F := ∑ k, x k * a k

def swap (M : Fin m → Fin n → F) (j : Fin n) (i : Fin m) : F := M i j

def dev (M : Fin m → Fin n → F) (x : Fin m → F) (y : Fin n → F) (i : Fin m) : F :=
  pay y (M i) - pay x (fun k => pay y (M k))

/-- All pure deviations are tested for both players. -/
def eqm (s : F) (R C : Fin m → Fin n → F) (x : Fin m → F) (y : Fin n → F) : Prop :=
  mixed x ∧ mixed y ∧ (∀ i, dev R x y i ≤ s) ∧ (∀ j, dev (swap C) y x j ≤ s)

def best (M : Fin m → Fin n → F) (y : Fin n → F) (i : Fin m) : Prop :=
  ∀ k, pay y (M k) ≤ pay y (M i)

omit [IsStrictOrderedRing F] in
theorem exists_best [Nonempty (Fin m)] (M : Fin m → Fin n → F) (y : Fin n → F) :
    ∃ i, best M y i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => pay y (M k))
    Finset.univ_nonempty
  exact ⟨i, fun k => hi k (Finset.mem_univ _)⟩

def pureAt (i : Fin m) (k : Fin m) : F := if k = i then 1 else 0

theorem pure_mixed (i : Fin m) : mixed (pureAt (F := F) i) := by
  constructor
  · intro k
    by_cases h : k = i <;> simp [pureAt, h]
  · simp [pureAt]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem pay_pure (i : Fin m) (a : Fin m → F) : pay (pureAt i) a = a i := by
  simp [pay, pureAt, ite_mul]

/-- Keep weight w of the old mixed strategy and put the remainder at i. -/
def toward (w : F) (x : Fin m → F) (i : Fin m) (k : Fin m) :=
  w*x k + (1-w)*pureAt i k

private theorem toward_mixed {w : F} (hw : 0 ≤ w ∧ w ≤ 1) {x : Fin m → F}
    (hx : mixed x) (i : Fin m) : mixed (toward w x i) := by
  constructor
  · intro k
    exact add_nonneg (mul_nonneg hw.1 (hx.1 k))
      (mul_nonneg (sub_nonneg.mpr hw.2) ((pure_mixed i).1 k))
  · simp only [toward, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2,
      (pure_mixed (F := F) i).2]
    ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem pay_toward (w : F) (x a : Fin m → F) (i : Fin m) :
    pay (toward w x i) a = w*pay x a + (1-w)*a i := by
  have h : pay (toward w x i) a = w*pay x a + (1-w)*pay (pureAt i) a := by
    simp [pay, toward, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simpa [pay_pure] using h

private theorem pay_le {x : Fin m → F} (hx : mixed x) {a : Fin m → F} {b : F}
    (h : ∀ k, a k ≤ b) : pay x a ≤ b := by
  calc
    _ ≤ ∑ k, x k * b :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (hx.1 k))
    _ = b := by rw [← Finset.sum_mul, hx.2, one_mul]

private theorem pay_nonneg {x : Fin m → F} (hx : mixed x) {a : Fin m → F}
    (h : ∀ k, 0 ≤ a k) : 0 ≤ pay x a :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (hx.1 k) (h k))

theorem best_dev_nonneg {M : Fin m → Fin n → F} {x : Fin m → F} {y : Fin n → F}
    {i : Fin m} (hx : mixed x) (hi : best M y i) : 0 ≤ dev M x y i :=
  sub_nonneg.mpr (pay_le hx hi)

private theorem best_dev_le {M : Fin m → Fin n → F} (x : Fin m → F) {y : Fin n → F}
    {i : Fin m} (hi : best M y i) (k : Fin m) : dev M x y k ≤ dev M x y i :=
  sub_le_sub_right (hi k) _

private theorem dev_unit {M : Fin m → Fin n → F} (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1)
    {x : Fin m → F} {y : Fin n → F} (hx : mixed x) (hy : mixed y) (i : Fin m) :
    dev M x y i ≤ 1 := by
  have h₁ : pay y (M i) ≤ 1 := pay_le hy (fun j => (hM i j).2)
  have h₂ : 0 ≤ pay x (fun k => pay y (M k)) :=
    pay_nonneg hx (fun k => pay_nonneg hy (fun j => (hM k j).1))
  exact (sub_le_self _ h₂).trans h₁

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem dev_other_toward (M : Fin m → Fin n → F) (x : Fin m → F)
    (y : Fin n → F) (w : F) (j : Fin n) (i : Fin m) :
    dev M x (toward w y j) i = w*dev M x y i + (1-w)*dev M x (pureAt j) i := by
  have hadd (a b : Fin m → F) :
      pay x (fun k => w * a k + (1-w)*b k) = w*pay x a + (1-w)*pay x b := by
    simp only [pay, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [dev, pay_toward, pay_pure, hadd]
  ring

/-- The row player is repaired when its best deviation exceeds s. This
lemma applies to either player by transposing and exchanging payoffs. -/
private theorem repair_row {s : F} (R C : Fin m → Fin n → F)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) (x : Fin m → F) (y : Fin n → F)
    (hx : mixed x) (hy : mixed y) {i : Fin m} {j : Fin n}
    (hi : best R y i) (hj : best (swap C) x j) (hs : 0 < s)
    (ha : s < dev R x y i)
    (hab : (1-s)*dev R x y i + s*dev (swap C) y x j ≤ s) :
    eqm s R C (toward (s/dev R x y i) x i) y := by
  let a := dev R x y i
  let b := dev (swap C) y x j
  let w := s/a
  have ha' : 0 < a := hs.trans ha
  have hw : 0 ≤ w ∧ w ≤ 1 :=
    ⟨div_nonneg hs.le ha'.le, (div_le_one ha').mpr ha.le⟩
  have hwa : w*a = s := div_mul_cancel₀ s ha'.ne'
  have hwb : w*b + (1-w)*1 ≤ s := by
    apply (le_of_mul_le_mul_right (a := a) _ ha')
    change (s/a*b + (1-s/a)*1)*a ≤ s*a
    field_simp [ha'.ne']
    change (1-s)*a + s*b ≤ s at hab
    linarith only [hab]
  change eqm s R C (toward w x i) y
  refine ⟨toward_mixed hw hx i, hy, ?_, ?_⟩
  · intro k
    calc
      dev R (toward w x i) y k ≤ dev R (toward w x i) y i :=
        best_dev_le _ hi _
      _ = w*a := by unfold a dev; rw [pay_toward]; ring
      _ = s := hwa
  · intro k
    rw [dev_other_toward]
    apply le_trans _ hwb
    exact add_le_add (mul_le_mul_of_nonneg_left (best_dev_le _ hj k) hw.1)
      (mul_le_mul_of_nonneg_left (dev_unit (fun i' j' => hC j' i') hy (pure_mixed i) k)
        (sub_nonneg.mpr hw.2))

/-- Exact algorithmic output from a passing pair and best pure indices. -/
def corrected (s : F) (R C : Fin m → Fin n → F) (x : Fin m → F) (y : Fin n → F)
    (i : Fin m) (j : Fin n) : (Fin m → F) × (Fin n → F) :=
  if s < dev R x y i then (toward (s/dev R x y i) x i, y)
  else if s < dev (swap C) y x j then (x, toward (s/dev (swap C) y x j) y j)
  else (x,y)

theorem corrected_sound {s : F} (R C : Fin m → Fin n → F)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → F) (y : Fin n → F) (hx : mixed x) (hy : mixed y)
    (i : Fin m) (j : Fin n) (hi : best R y i) (hj : best (swap C) x j) (hs : 0 < s)
    (h₁ : (1-s)*dev R x y i + s*dev (swap C) y x j ≤ s)
    (h₂ : s*dev R x y i + (1-s)*dev (swap C) y x j ≤ s) :
    eqm s R C (corrected s R C x y i j).1 (corrected s R C x y i j).2 := by
  by_cases ha : s < dev R x y i
  · simpa [corrected, ha] using repair_row R C hC x y hx hy hi hj hs ha h₁
  · by_cases hb : s < dev (swap C) y x j
    · have hh := repair_row (swap C) (swap R) (fun k l => hR l k)
        y x hy hx hj hi hs hb (by
          change (1-s)*dev (swap C) y x j + s*dev R x y i ≤ s
          rw [add_comm]
          exact h₂)
      simp only [corrected, if_neg ha, if_pos hb]
      exact ⟨hh.2.1, hh.1, hh.2.2.2, hh.2.2.1⟩
    · simp only [corrected, if_neg ha, if_neg hb]
      exact ⟨hx, hy, fun k => (best_dev_le _ hi k).trans (le_of_not_gt ha),
        fun k => (best_dev_le _ hj k).trans (le_of_not_gt hb)⟩

section RealGates
open WeightedTest

theorem init_low_sound {s : ℝ} {R C : Fin m → Fin n → ℝ}
    (r : AlgorithmInit.Security R) (c : AlgorithmInit.Security (swap C))
    (hR : ∀ i j, 0 ≤ R i j) (hC : ∀ i j, 0 ≤ C i j)
    (hr : r.value ≤ s) (hc : c.value ≤ s) :
    eqm s R C c.minStrategy r.minStrategy :=
  AlgorithmInit.low_values r c hR hC hr hc

theorem swap_output {s : ℝ} {R C : Fin m → Fin n → ℝ}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (h : eqm s (swap C) (swap R) y x) : eqm s R C x y :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private theorem mean_eq_pay (y a : Fin m → ℝ) : meanCol a y = pay y a := by
  simp [meanCol, pay, mul_comm]

private theorem actual_pay (M : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    meanCol (base M x) y = pay x (fun k => pay y (M k)) := by
  simp only [meanCol, base, rowPay, pay, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem top_eq_at {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ)
    (i : Fin k) (hi : ∀ l, a l ≤ a i) : top a = a i := by
  obtain ⟨l, hl⟩ := top_attained a
  exact le_antisymm (hl.trans_le (hi l)) (le_top a i)

variable [Nonempty (Fin m)] [Nonempty (Fin n)]

theorem regrets_at_best (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hi : best R y i) (hj : best (swap C) x j) :
    rowRegret R x y = dev R x y i ∧ colRegret C x y = dev (swap C) y x j := by
  constructor
  · unfold rowRegret
    rw [top_eq_at (fun k => meanCol (R k) y) i (fun k => by
      simpa only [mean_eq_pay] using hi k), actual_pay, mean_eq_pay]
    rfl
  · rw [colRegret, top_eq_at (base C x) j hj, mean_eq_pay]
    rfl

/-- Equivalence to the paper's two maximum unilateral regrets. -/
theorem eqm_iff_regrets {s : ℝ} (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    eqm s R C x y ↔ isRowMix x ∧ isRowMix y ∧ rowRegret R x y ≤ s ∧ colRegret C x y ≤ s := by
  obtain ⟨i, hi⟩ := exists_best R y
  obtain ⟨j, hj⟩ := exists_best (swap C) x
  obtain ⟨a, b⟩ := regrets_at_best R C x y hi hj
  rw [a,b]
  constructor
  · rintro ⟨hx,hy,hrow,hcol⟩
    exact ⟨hx,hy,hrow i,hcol j⟩
  · rintro ⟨hx,hy,hrow,hcol⟩
    exact ⟨hx,hy,fun k => (best_dev_le _ hi k).trans hrow,
      fun k => (best_dev_le _ hj k).trans hcol⟩

noncomputable def repairedPair (s : ℝ) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  corrected s R C x y (Classical.choose (exists_best R y)) (Classical.choose (exists_best (swap C) x))

theorem passed_pair_sound (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hx : isRowMix x) (hy : isRowMix y) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : r ≤ 1/2) (h : psi r (rowRegret R x y) (colRegret C x y) ≤ s*(1-r)/(1-s)) :
    eqm s R C (repairedPair s R C x y).1 (repairedPair s R C x y).2 := by
  have hi := Classical.choose_spec (exists_best R y)
  have hj := Classical.choose_spec (exists_best (swap C) x)
  obtain ⟨a,b⟩ := regrets_at_best R C x y hi hj
  rw [a, b, psi_eq_max_endpoints hr, max_le_iff] at h
  have htest := ExitLP.transfer_endpoints hsr hr (best_dev_nonneg hx hi) (best_dev_nonneg hy hj) h
  exact corrected_sound R C hR hC x y hx hy _ _ hi hj hs htest.1 htest.2

/-- The paper's order of tests. On an unsuccessful round the last expression
is just a total definition; soundness below applies to a passing round. -/
noncomputable def roundOutput {s r : ℝ} (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (first : EndpointSaddle s R (base R x) (gap C x))
    (refsol : EndpointSaddle r R (base R (feedbackRow s first.π)) (gap C (feedbackRow s first.π))) :
    (Fin m → ℝ) × (Fin n → ℝ) := by
  classical
  let q := feedbackRow s first.π
  exact if first.value ≤ s then repairedPair s R C x first.y
    else if hp : ∃ j : Fin n, psi s (rowRegret R q (pureAt j)) (colRegret C q (pureAt j)) ≤ s
    then repairedPair s R C q (pureAt (Classical.choose hp))
    else repairedPair s R C q refsol.y

/-- The two saddle optimizers and all pure-column candidates refer to one
and the same round. The first LP's actual dual fixes the second row. -/
theorem roundOutput_sound {s r : ℝ} (R C : Fin m → Fin n → ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℝ) (hx : isRowMix x) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1/2)
    (first : EndpointSaddle s R (base R x) (gap C x))
    (refsol : EndpointSaddle r R (base R (feedbackRow s first.π)) (gap C (feedbackRow s first.π)))
    (passed : first.value ≤ s ∨ (∃ j : Fin n,
      psi s (rowRegret R (feedbackRow s first.π) (pureAt j))
        (colRegret C (feedbackRow s first.π) (pureAt j)) ≤ s) ∨
      refsol.value ≤ s*(1-r)/(1-s)) :
    eqm s R C (roundOutput R C x first refsol).1 (roundOutput R C x first refsol).2 := by
  classical
  have hs' := hsr.trans hr
  have hd : 1-s ≠ 0 := by linarith
  have hsimp : s*(1-s)/(1-s) = s := by field_simp
  have hq := feedbackRow_mix s first.π hs hs'
  unfold roundOutput
  by_cases h : first.value ≤ s
  · simp only [if_pos h]
    apply passed_pair_sound R C x first.y hR hC hx first.y_mix hs le_rfl hs'
    rw [hsimp]
    exact (psi_le_iff_all_endpoint_rows hs.le hs' R C x first.y first.y_mix s).2
      (fun k => (first.primal k).trans h)
  · simp only [if_neg h]
    let q := feedbackRow s first.π
    by_cases hp : ∃ j : Fin n, psi s (rowRegret R q (pureAt j)) (colRegret C q (pureAt j)) ≤ s
    · dsimp only [q] at hp
      rw [dif_pos hp]
      apply passed_pair_sound R C q _ hR hC hq (pure_mixed _) hs le_rfl hs'
      rw [hsimp]
      exact Classical.choose_spec hp
    · dsimp only [q] at hp
      rw [dif_neg hp]
      apply passed_pair_sound R C q refsol.y hR hC hq refsol.y_mix hs hsr hr
      have hvalue := (passed.resolve_left h).resolve_left hp
      exact (psi_le_iff_all_endpoint_rows (hs.le.trans hsr) hr R C _ refsol.y refsol.y_mix _).2
        (fun k => (refsol.primal k).trans hvalue)

theorem gates_sound {s r : ℝ} (R C : Fin m → Fin n → ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℝ) (hx : isRowMix x) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1/2)
    (first : EndpointSaddle s R (base R x) (gap C x))
    (refsol : EndpointSaddle r R (base R (feedbackRow s first.π)) (gap C (feedbackRow s first.π)))
    (passed : first.value ≤ s ∨ (∃ j : Fin n,
      psi s (rowRegret R (feedbackRow s first.π) (pureAt j))
        (colRegret C (feedbackRow s first.π) (pureAt j)) ≤ s) ∨
      refsol.value ≤ s*(1-r)/(1-s)) : ∃ x' y', eqm s R C x' y' :=
  ⟨_, _, roundOutput_sound R C hR hC x hx hs hsr hr first refsol passed⟩

end RealGates

#print axioms corrected_sound
#print axioms eqm_iff_regrets
#print axioms roundOutput_sound
#print axioms gates_sound

end Feedback.AlgorithmExit
