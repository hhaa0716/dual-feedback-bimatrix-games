import Feedback.Saddle

/-! The weighted test in §2 and the primal LP use exactly the same objective.
This file starts with the two unilateral regrets of the original bimatrix
game. For each fixed mixed column it proves that the weighted regret is the
maximum of the pure endpoint scores. Consequently an unsuccessful test
yields one dual certificate valid simultaneously on all pure columns. -/

noncomputable section
open scoped BigOperators

namespace Feedback.WeightedTest

def top {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem le_top {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι) :
    f i ≤ top f := Finset.le_sup' f (Finset.mem_univ i)

theorem top_attained {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, top f = f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty ι _ _) f
  exact ⟨i, hi⟩

def psi (p a b : ℝ) : ℝ := (1-p)*max a b + p*min a b

theorem psi_eq_max_endpoints {p : ℝ} (hp : p ≤ 1/2) (a b : ℝ) :
    psi p a b = max ((1-p)*a+p*b) (p*a+(1-p)*b) := by
  rcases le_total a b with hab | hba
  · rw [psi, max_eq_right hab, min_eq_left hab, max_eq_right]
    · ring
    · nlinarith [mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr hab)]
  · rw [psi, max_eq_left hba, min_eq_right hba, max_eq_left]
    nlinarith [mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr hba)]

/-- The baseline is the expected payoff on a pure column. -/
def base {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (j : Fin n) : ℝ :=
  rowPay x (fun i => A i j)

def meanCol {n : ℕ} (g y : Fin n → ℝ) : ℝ := ∑ j, g j*y j

def rowRegret {m n : ℕ} [Nonempty (Fin m)] (R : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  top (fun i => meanCol (R i) y) - meanCol (base R x) y

def colRegret {m n : ℕ} [Nonempty (Fin n)] (C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  top (base C x) - meanCol (base C x) y

def gap {m n : ℕ} [Nonempty (Fin n)] (C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (j : Fin n) : ℝ := top (base C x) - base C x j

theorem gap_mean {m n : ℕ} [Nonempty (Fin n)] (C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hy : isRowMix y) :
    meanCol (gap C x) y = colRegret C x y := by
  simp only [gap, meanCol, colRegret, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hy.2, mul_one]

private theorem endpoint_mean {m n : ℕ} (R : Fin m → Fin n → ℝ) (a g y : Fin n → ℝ)
    (i : Fin m) (u v : ℝ) :
    (∑ j, (u*(R i j-a j)+v*g j)*y j) =
      u*(meanCol (R i) y - meanCol a y) + v*meanCol g y := by
  simp only [meanCol, add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Pointwise identity of objectives. No duality or optimizer is assumed here. -/
theorem psi_le_iff_all_endpoint_rows {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hy : isRowMix y) (b : ℝ) :
    psi p (rowRegret R x y) (colRegret C x y) ≤ b ↔
      ∀ k, (∑ j, endpointMatrix p R (base R x) (gap C x) k j*y j) ≤ b := by
  rw [psi_eq_max_endpoints hp1, max_le_iff]
  have hlo (i : Fin m) : (∑ j, endpointMatrix p R (base R x) (gap C x) (.inl i) j*y j) =
      (1-p)*(meanCol (R i) y - meanCol (base R x) y) + p*colRegret C x y := by
    rw [← gap_mean C x y hy]
    exact endpoint_mean R _ _ _ i _ _
  have hhi (i : Fin m) : (∑ j, endpointMatrix p R (base R x) (gap C x) (.inr i) j*y j) =
      p*(meanCol (R i) y - meanCol (base R x) y) + (1-p)*colRegret C x y := by
    rw [← gap_mean C x y hy]
    exact endpoint_mean R _ _ _ i _ _
  have hdev (i : Fin m) : meanCol (R i) y - meanCol (base R x) y ≤ rowRegret R x y :=
    sub_le_sub_right (le_top (fun l => meanCol (R l) y) i) _
  constructor
  · rintro ⟨h₁,h₂⟩ (i | i)
    · rw [hlo]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hdev i) (show 0 ≤ 1-p by linarith))
        (le_refl _)).trans h₁
    · rw [hhi]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hdev i) hp0) (le_refl _)).trans h₂
  · intro h
    obtain ⟨i, hi⟩ := top_attained (fun l => meanCol (R l) y)
    have hl := h (.inl i)
    have hr := h (.inr i)
    rw [hlo] at hl
    rw [hhi] at hr
    simpa [rowRegret, hi] using And.intro hl hr

theorem psi_eq_top_endpoint_rows {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hy : isRowMix y) :
    psi p (rowRegret R x y) (colRegret C x y) =
      top (fun k => ∑ j, endpointMatrix p R (base R x) (gap C x) k j*y j) := by
  apply le_antisymm
  · exact (psi_le_iff_all_endpoint_rows hp0 hp1 R C x y hy _).2 (le_top _)
  · obtain ⟨i, hi⟩ := top_attained (fun k => ∑ j, endpointMatrix p R (base R x) (gap C x) k j*y j)
    rw [hi]
    exact (psi_le_iff_all_endpoint_rows hp0 hp1 R C x y hy _).1 le_rfl i

theorem failed_iff_endpointPrimalFails {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (b : ℝ) :
    (¬ ∃ y, isRowMix y ∧ psi p (rowRegret R x y) (colRegret C x y) ≤ b) ↔
      endpointPrimalFails p b R (base R x) (gap C x) := by
  apply not_congr
  exact exists_congr fun y => and_congr_right (fun hy => psi_le_iff_all_endpoint_rows hp0 hp1 R C x y hy b)

theorem exists_certificate_of_failed_weighted_test {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (b : ℝ)
    (h : ¬ ∃ y, isRowMix y ∧ psi p (rowRegret R x y) (colRegret C x y) ≤ b) :
    ∃ π : DualWeights m, ∀ j, b < dualScore p π (fun i => R i j) (base R x j) (gap C x j) :=
  exists_dual_of_endpoint_failure p b R _ _ ((failed_iff_endpointPrimalFails hp0 hp1 R C x b).1 h)

/-- A single weighted-regret evaluation of the actual returned primal mixture
certifies strict separation by the dual component of the same saddle. -/
theorem actual_dual_of_failed_output {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (b : ℝ) (sol : EndpointSaddle p R (base R x) (gap C x))
    (failed : b < psi p (rowRegret R x sol.y) (colRegret C x sol.y)) :
    ∀ j, b < dualScore p sol.π (fun i => R i j) (base R x j) (gap C x j) := by
  apply sol.strict_of_output_failure
  exact fun h => (not_le.mpr failed)
    ((psi_le_iff_all_endpoint_rows hp0 hp1 R C x sol.y sol.y_mix b).2 h)

end Feedback.WeightedTest
