import Feedback.AlgorithmRun

/-! Actual per-round inequalities used by the ancestry bound. The same mixed
opponent is tested at every round, and the same pure column may be followed
back through any number of earlier rounds. -/
noncomputable section
open scoped BigOperators
namespace Feedback.OccTrace

variable {m n K T D : ℕ} {h s value : ℝ}

def colPay (A : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (j : Fin n) : ℝ :=
  rowPay u (fun i => A i j)

def ell (s : ℝ) : ℝ := s/(1-s)

def excess (c : ℝ) : ℝ := max 0 (c-1/4)

variable (z : MatrixRun m n K T D h s value)

def x (t : ℕ) : Fin m → ℝ := bankCenter K z.anchor z.branch t

def q (t : ℕ) : Fin m → ℝ := feedbackRow s (z.firstDual t)

def eta (t : ℕ) : ℝ := 1-colPay z.C (x z t) (z.best t)

theorem x_mix (hK : 0 < K) (t : ℕ) : isRowMix (x z t) :=
  rowMix_anchor hK z.anchorMix (fun k => z.branchMix k.val k.isLt t)

theorem q_mix (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) : isRowMix (q z t) :=
  feedbackRow_mix s (z.firstDual t) hs hs'

theorem ell_mul {s : ℝ} (hs : s < 1) : ell s*(1-s) = s := by
  unfold ell
  exact div_mul_cancel₀ _ (by linarith)

theorem raw_ge_ell (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) :
    ell s ≤ z.rawSlope t :=
  dual_slope_lower s (z.firstDual t) hs hs'

theorem eta_range (hK : 0 < K) (t : ℕ) : 0 ≤ eta z t ∧ eta z t ≤ 1 := by
  have hb := rowPay_bounds _ _ (x_mix z hK t) (fun i => z.Cunit i (z.best t))
  change 0 ≤ 1 - rowPay _ _ ∧ 1 - rowPay _ _ ≤ 1
  constructor <;> linarith

theorem actual_separation (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) (ht : t < T)
    (j : Fin n) :
    s*(1+z.rawSlope t) < colPay z.R (q z t) j - colPay z.R (x z t) j +
      z.rawSlope t * (colPay z.C (x z t) (z.best t)-colPay z.C (x z t) j) :=
  dual_separation s (z.firstDual t) _ _ _ hs hs' (z.first_certificate t ht j)

/-- Project a past first-gate failure on an arbitrary column, including
a best reply selected later in the run. -/
theorem actual_row_lower (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t < T) (j : Fin n) :
    colPay z.R (x z t) j + ell s - (1-colPay z.C (x z t) j)/4 -
      excess (z.rawSlope t) ≤ colPay z.R (q z t) j := by
  let c := z.rawSlope t
  let X := colPay z.C (x z t) j
  let Y := colPay z.C (x z t) (z.best t)
  have hc : ell s ≤ c := raw_ge_ell z hs hs' t
  have hell : 0 ≤ ell s := div_nonneg hs.le (by linarith)
  have hx : 0 ≤ X ∧ X ≤ 1 := rowPay_bounds _ _ (x_mix z hK t) (fun i => z.Cunit i j)
  have hy : Y ≤ 1 := (rowPay_bounds _ _ (x_mix z hK t) (fun i => z.Cunit i (z.best t))).2
  have hb : c-1/4 ≤ excess c := le_max_right _ _
  have hb₀ : 0 ≤ excess c := le_max_left _ _
  have hsep : s*(1+c) < colPay z.R (q z t) j-colPay z.R (x z t) j+c*(Y-X) :=
    actual_separation z hs hs' t ht j
  have hscale := mul_le_mul_of_nonneg_left hc hs.le
  have hgap := mul_le_mul_of_nonneg_left (show Y-X ≤ 1-X by linarith) (hell.trans hc)
  have hsplit := mul_le_mul_of_nonneg_right
    (show c ≤ 1/4+excess c by linarith) (sub_nonneg.mpr hx.2)
  have hcharge := mul_nonneg hb₀ hx.1
  change colPay z.R (x z t) j + ell s - (1-X)/4 - excess c ≤ colPay z.R (q z t) j
  nlinarith only [hsep,hgap,hsplit,hcharge,hscale,ell_mul (show s < 1 by linarith)]

/-- Average the same separation inequality against the fixed security
opponent. Its signed payoff drift must be kept until the lag average. -/
theorem actual_energy (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (t : ℕ) (ht : t < T) :
    ell s * eta z t ≤ (1-s)*(z.rawSlope t-ell s) +
      rowPay y (colPay z.R (q z t)) - rowPay y (colPay z.R (x z t)) := by
  let c := z.rawSlope t
  let Y := colPay z.C (x z t) (z.best t)
  have hell : 0 ≤ ell s := div_nonneg hs.le (by linarith)
  have hc : ell s ≤ c := raw_ge_ell z hs hs' t
  have hunit : 0 ≤ 1-Y :=
    sub_nonneg.mpr (rowPay_bounds _ _ (x_mix z hK t) (fun i => z.Cunit i (z.best t))).2
  have hpoint (j : Fin n) :
      ell s * eta z t ≤ (1-s)*(c-ell s) + colPay z.R (q z t) j - colPay z.R (x z t) j := by
    have hj := actual_separation z hs hs' t ht j
    change s*(1+c) < _ - _ + c*(Y-colPay z.C (x z t) j) at hj
    have hn := mul_nonneg (hell.trans hc)
      (rowPay_bounds _ _ (x_mix z hK t) (fun i => z.Cunit i j)).1
    change 0 ≤ c*colPay z.C (x z t) j at hn
    change ell s*(1-Y) ≤ _
    nlinarith only [hj,hn,mul_nonneg (sub_nonneg.mpr hc) hunit,
      ell_mul (show s < 1 by linarith)]
  have hav := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin n) _ => mul_le_mul_of_nonneg_left (hpoint j) (hy.1 j))
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hy.2, one_mul] at hav
  simpa only [mul_sub, rowPay] using hav

/-- Exchange the order of row/column evaluation. -/
theorem colPay_swap (A : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (y : Fin n → ℝ) :
    rowPay y (colPay A u) = rowPay u (fun i => rowPay y (A i)) := by
  unfold colPay rowPay
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Nonnegativity for the payoff deficit uses the minimizing side of the
security saddle. The anchor realizes the bound exactly. -/
theorem security_bounds (y : Fin n → ℝ) (hy : isRowMix y)
    (hmin : ∀ i, rowPay y (z.R i) ≤ value) :
    (∀ u, isRowMix u → rowPay y (colPay z.R u) ≤ value) ∧
    rowPay y (colPay z.R z.anchor) = value := by
  have hup (u : Fin m → ℝ) (hu : isRowMix u) : rowPay y (colPay z.R u) ≤ value := by
    rw [colPay_swap, rowPay]
    calc
      _ ≤ ∑ i, u i * value := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hmin i) (hu.1 i)
      _ = value := by rw [← Finset.sum_mul,hu.2,one_mul]
  refine ⟨hup, le_antisymm (hup _ z.anchorMix) ?_⟩
  calc
    value = ∑ j, y j*value := by rw [← Finset.sum_mul,hy.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (z.security_cert j) (hy.1 j)

/-- A single bounded payoff column that realizes the minimax deficit.
Applying the filter directly to this column does not require exchanging
an infinite sum with subtraction. -/
def deficitColumn (y : Fin n → ℝ) (i : Fin m) : ℝ :=
  value - rowPay y (z.R i)

include z in
theorem security_value_le_one : value ≤ 1 :=
  (z.security_cert (z.best 0)).trans
    (rowPay_bounds _ _ z.anchorMix (fun i => z.Runit i (z.best 0))).2

theorem deficitColumn_range (y : Fin n → ℝ) (hy : isRowMix y)
    (hmin : ∀ i, rowPay y (z.R i) ≤ value) (hvalue : value ≤ 1) (i : Fin m) :
    0 ≤ deficitColumn z y i ∧ deficitColumn z y i ≤ 1 := by
  unfold deficitColumn
  exact ⟨sub_nonneg.mpr (hmin i),by linarith [(rowPay_bounds _ _ hy (z.Runit i)).1]⟩

theorem deficitColumn_pay (y : Fin n → ℝ) (u : Fin m → ℝ) (hu : isRowMix u) :
    rowPay u (deficitColumn z y) = value - rowPay y (colPay z.R u) := by
  rw [colPay_swap]
  unfold rowPay deficitColumn
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu.2,one_mul]
  rfl

theorem deficitColumn_anchor (y : Fin n → ℝ) (hy : isRowMix y)
    (hmin : ∀ i, rowPay y (z.R i) ≤ value) :
    rowPay z.anchor (deficitColumn z y) = 0 := by
  rw [deficitColumn_pay z y _ z.anchorMix, (security_bounds z y hy hmin).2, sub_self]

theorem actual_energy_deficit (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (t : ℕ) (ht : t < T) :
    ell s * eta z t ≤ (1-s)*(z.rawSlope t-ell s) +
      rowPay (x z t) (deficitColumn z y) - rowPay (q z t) (deficitColumn z y) := by
  rw [deficitColumn_pay z y _ (x_mix z hK t), deficitColumn_pay z y _ (q_mix z hs hs' t)]
  linarith [actual_energy z hK hs hs' y hy t ht]

end Feedback.OccTrace
