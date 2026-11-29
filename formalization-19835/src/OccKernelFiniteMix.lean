import OccExpect

/-! A single geometric delay commutes with choosing a uniform inner rank.
The finite-sum identity applies to every bounded linear average. -/

namespace Feedback.OccKernel
open OccFrozen
open scoped BigOperators
noncomputable section

private theorem finite_sums {J : Type*} (S : Finset J) (v : J → Signal)
    (hv : ∀ i, Bounded (v i)) (H : LagKernel) (hH : IsAverage H) (n : ℕ) :
    Bounded (fun t => ∑ i ∈ S, v i t) ∧
    H (fun t => ∑ i ∈ S, v i t) n = ∑ i ∈ S, H (v i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro (b_const (α:=ℕ) 0) (hH.const 0 n)
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨b_add (hv a) ih.1, (hH.add (hv a) ih.1 n).trans (congrArg _ ih.2)⟩

theorem average_meanRank {K : ℕ} (v : Fin K → Signal) (hv : ∀ i, Bounded (v i))
    (H : LagKernel) (hH : IsAverage H) (n : ℕ) :
    H (fun t => meanRank (fun j => v j t)) n = meanRank (fun j => H (v j) n) := by
  have ha := finite_sums Finset.univ v hv H hH n
  unfold meanRank
  simp only [div_eq_inv_mul, hH.smul _ ha.1, ha.2]

theorem physical_meanRank (c : Clock) (i : Fin c.K) (f : Signal) (hf : UnitSignal f) (n : ℕ) :
    G c i (W c f) n = meanRank (fun j => G c i (G c j f) n) :=
  average_meanRank (fun j => G c j f) (fun j => b_unit (G_unit c j f hf))
    (G c i) (G_average c i) n

end
end Feedback.OccKernel
