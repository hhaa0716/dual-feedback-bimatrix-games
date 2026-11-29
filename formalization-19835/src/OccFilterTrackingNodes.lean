import OccFilterTrackingBase

noncomputable section
namespace Feedback.OccFilter

/-- Comparison between the exponential convolution and the Euler delay law at
    every physical time. Its error is bounded independently of the horizon. -/
theorem filter_ge_recurrence (α init : ℝ) {h : ℝ} (hh : 0 < h)
    (a : ℕ → ℝ) (ha : ∀ j, 1/4 ≤ a j ∧ a j ≤ 4) (hi : 1/4 ≤ init)
    (hp : 0 ≤ h*α) (hp' : h*α ≤ 1) (S : ℕ → ℝ)
    (hSzero : S 0 = 0)
    (hSS : ∀ j, S (j+1) = (1-h*α)*S j + (h*α)*(a j - 1/4))
    (hS0 : ∀ j, 0 ≤ S j) (hS1 : ∀ j, S j ≤ 15/4)
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1/4 + S n - (15/2)*(h*α) ≤
      filterConvolution α init (cellSignal h a) (((n:ℝ)+θ)*h) := by
  let p := h*α
  have hp0 : 0 ≤ p := hp
  have hp1 : p ≤ 1 := hp'
  have hu (j : ℕ) : 0 ≤ a j - 1/4 := sub_nonneg.mpr (ha j).1
  have hnode (j : ℕ) :
      1/4 + (1-p)*S j ≤ filterConvolution α init (cellSignal h a) ((j:ℝ)*h) := by
    induction j with
    | zero => simpa [hSzero, filterConvolution] using hi
    | succ j ih =>
      rw [Nat.cast_succ, filter_cell_four α init hh a ha j (θ := 1) zero_le_one le_rfl,
        one_mul]
      change 1/4 + (1-p)*S (j+1) ≤
        Real.exp (-p) * filterConvolution α init (cellSignal h a) ((j:ℝ)*h) +
            (1-Real.exp (-p))*a j
      rw [hSS]
      change 1/4 + (1-p)*((1-p)*S j+p*(a j-1/4)) ≤ _
      have h_old := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-p)).le
      have h_decay : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      have h_survive := mul_le_mul_of_nonneg_right h_decay
        (mul_nonneg (sub_nonneg.mpr hp1) (hS0 j))
      have mass := (abs_le.mp (euler_mass_error hp0)).2
      have h_mass : (1-p)*p ≤ 1 - Real.exp (-p) := by
        unfold expMass at mass
        linarith only [mass]
      have h_in := mul_le_mul_of_nonneg_right h_mass (hu j)
      change _ ≤ Real.exp (-p) * ((1-p)*S j) at h_survive
      change _ ≤ (1-Real.exp (-p))*(a j - 1/4) at h_in
      linarith only [h_old, h_survive, h_in]
  rw [filter_cell_four α init hh a ha n hθ hθ']
  change 1/4 + S n - (15/2)*p ≤
    Real.exp (-(θ*p)) * filterConvolution α init (cellSignal h a) ((n:ℝ)*h) +
      (1-Real.exp (-(θ*p)))*a n
  have h_old := mul_le_mul_of_nonneg_left (hnode n) (Real.exp_pos (-(θ*p))).le
  have htp : θ*p ≤ p := by simpa using mul_le_mul_of_nonneg_right hθ' hp0
  have h_decay : 1-p ≤ Real.exp (-(θ*p)) := by linarith [Real.add_one_le_exp (-(θ*p))]
  have h_survive := mul_le_mul_of_nonneg_right h_decay
    (mul_nonneg (sub_nonneg.mpr hp1) (hS0 n))
  have h_mass : 0 ≤ 1 - Real.exp (-(θ*p)) :=
    (expMass_bounds (mul_nonneg hθ hp0)).1
  have h_in := mul_nonneg h_mass (hu n)
  change 0 ≤ (1-Real.exp (-(θ*p)))*(a n-1/4) at h_in
  have h_loss := mul_le_mul_of_nonneg_left (hS1 n) hp0
  have h_quad := mul_nonneg (sq_nonneg p) (hS0 n)
  linarith only [h_old, h_survive, h_in, h_loss, h_quad]

end Feedback.OccFilter
