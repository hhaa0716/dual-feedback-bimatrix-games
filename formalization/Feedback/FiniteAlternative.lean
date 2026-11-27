import Feedback.Minimax

namespace Feedback

/-- Infeasibility of the closed primal target gives one mixed row that
strictly separates every pure column. This uses the finite matrix minimax
theorem on the full row and column simplices. -/
theorem rowCertificate {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (B : I → J → ℝ) (threshold : ℝ)
    (h : ¬ ∃ y ∈ stdSimplex ℝ J, ∀ i, ∑ j, B i j * y j ≤ threshold) :
    ∃ x ∈ stdSimplex ℝ I, ∀ j, threshold < ∑ i, x i * B i j := by
  obtain ⟨x, hx, y, hy, v, upper, lower⟩ := Minimax.exists_saddle B
  have high : threshold < v :=
    lt_of_not_ge (fun low => h ⟨y, hy, fun i => (upper i).trans low⟩)
  exact ⟨x, hx, fun j => high.trans_le (lower j)⟩

#print axioms rowCertificate

end Feedback
