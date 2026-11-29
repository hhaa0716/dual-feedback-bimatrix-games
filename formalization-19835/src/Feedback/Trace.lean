import Feedback.Drift

/-! A failure prefix of the discrete, rounded filter bank. The scalar signals
are column expectations, so the same recurrence applies separately to the two
payoff matrices. No bound on the old column regret or the retained history is
assumed. The proof allows the best-response column to change every round. -/
namespace Feedback

open scoped BigOperators

noncomputable def anchoredMean (K : ℕ) (anchor : ℝ) (values : ℕ → ℝ) : ℝ :=
  anchor / 4 + (3/4:ℝ) * ((∑ k ∈ Finset.range K, values k) / K)

/-- The center is an expression in the rounded branch states, not separate
data. Time indices outside the prefix require only normalized payoffs. -/
structure HistoryTrace (J : Type*) (K T : ℕ) (h ε s value : ℝ) where
  r : ℕ → ℕ → J → ℝ
  c : ℕ → ℕ → J → ℝ
  qr : ℕ → J → ℝ
  qc : ℕ → J → ℝ
  ar : J → ℝ
  ac : J → ℝ
  best : ℕ → J
  slope : ℕ → ℝ
  r_unit : ∀ k < K, ∀ t j, 0 ≤ r k t j ∧ r k t j ≤ 1
  c_unit : ∀ k < K, ∀ t j, 0 ≤ c k t j ∧ c k t j ≤ 1
  qr_unit : ∀ t j, 0 ≤ qr t j ∧ qr t j ≤ 1
  qc_unit : ∀ t j, 0 ≤ qc t j ∧ qc t j ≤ 1
  security : ∀ j, value ≤ ar j
  r_step : ∀ k < K, ∀ t < T, ∀ j,
    |r k (t+1) j - ((1-rate h k)*r k t j + rate h k*qr t j)| ≤ ε
  c_step : ∀ k < K, ∀ t < T, ∀ j,
    |c k (t+1) j - ((1-rate h k)*c k t j + rate h k*qc t j)| ≤ ε
  best_col : ∀ t < T, ∀ j,
    anchoredMean K (ac j) (fun k => c k t j) ≤
      anchoredMean K (ac (best t)) (fun k => c k t (best t))
  slope_lower : ∀ t < T, s/(1-s) ≤ slope t
  separation : ∀ t < T, ∀ j,
    anchoredMean K (ar j) (fun k => r k t j) + s +
      slope t * (s - (anchoredMean K (ac (best t)) (fun k => c k t (best t)) -
        anchoredMean K (ac j) (fun k => c k t j))) < qr t j

namespace HistoryTrace
variable {J : Type*} {K T : ℕ} {h ε s value : ℝ}
variable (z : HistoryTrace J K T h ε s value)

noncomputable def rowValue (t : ℕ) (j : J) : ℝ :=
  anchoredMean K (z.ar j) (fun k => z.r k t j)
noncomputable def colValue (t : ℕ) (j : J) : ℝ :=
  anchoredMean K (z.ac j) (fun k => z.c k t j)

theorem anchor_floor (t : ℕ) (j : J) : value/4 ≤ z.rowValue t j := by
  have hn : 0 ≤ ∑ k ∈ Finset.range K, z.r k t j :=
    Finset.sum_nonneg fun k hk => (z.r_unit k (Finset.mem_range.mp hk) t j).1
  have hh := z.security j
  unfold rowValue anchoredMean
  linarith [show 0 ≤ (3/4:ℝ)*((∑ k ∈ Finset.range K, z.r k t j)/K) by positivity]

theorem best_separation (t : ℕ) (ht : t < T) :
    z.rowValue t (z.best t) + s*(1 + z.slope t) < z.qr t (z.best t) := by
  have hs := z.separation t ht (z.best t)
  change z.rowValue t (z.best t) + s +
    z.slope t * (s - (z.colValue t (z.best t) - z.colValue t (z.best t))) < _ at hs
  simp only [sub_self, sub_zero] at hs
  linarith

theorem raw_slope_bound (hs : 0 < s) (hv : s < value) (t : ℕ) (ht : t < T) :
    z.slope t ≤ 1/s-5/4 := by
  have hf := z.anchor_floor t (z.best t)
  have hb := z.best_separation t ht
  have hq := (z.qr_unit t (z.best t)).2
  have hle : (z.slope t + 5/4)*s ≤ 1 := by linarith
  have hdiv := (le_div_iff₀ hs).mpr hle
  linarith

end HistoryTrace
end Feedback
