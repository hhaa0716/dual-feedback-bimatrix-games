import OccTraceGeomStep
import OccTraceCenterAvg

/-! Track the actual rounded branch starting from its common initial state.
The comparison kernel samples strictly earlier time indices. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel
variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem tracking_step {x x' q B p eps e : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hstep : |x'-((1-p)*x+p*q)| ≤ eps) (hind : |x-B| ≤ e) :
    |x'-(p*q+(1-p)*B)| ≤ e+eps := by
  have hr : (1-p)*x+p*q-(p*q+(1-p)*B) = (1-p)*(x-B) := by ring
  have hs : |(1-p)*x+p*q-(p*q+(1-p)*B)| ≤ e := by
    rw [hr,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp')]
    apply le_trans _ hind
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith only [abs_sub_le x' ((1-p)*x+p*q) (p*q+(1-p)*B),hstep,hs]

theorem branch_tracking_actual (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t < c.T) (hinit : ∀ k < c.K, z.branch k 0 = z.branch 0 0)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (k : Fin c.K) (d : ℕ) :
    |rowPay (z.branch k.val (t-d)) a -
      G c k (fun u => rowPay (pastQ z (z.branch 0 0) t u) a) d| ≤ (c.T:ℝ)*c.eps m := by
  let p := rate c.h k.val
  let init := z.branch 0 0
  let f : Signal := fun u => rowPay (pastQ z init t u) a
  have hp : 0 < p := rate_pos c.h_pos _
  have hp' : p ≤ 1 := rate_le_one c.h_pos c.h_le_one _
  have hnorm : isRowMix init := z.branchMix 0 c.K_pos 0
  have hf : UnitSignal f := fun u => rowPay_bounds _ _ (pastQ_mix z init hnorm hs hs' t u) ha
  have hind (v : ℕ) : ∀ d : ℕ, t-d = v →
      |rowPay (z.branch k.val v) a-geom p f d| ≤ (v:ℝ)*c.eps m := by
    induction v with
    | zero =>
      intro d hd
      have htail (e : ℕ) (he : d < e) : f e = rowPay init a := by
        dsimp only [f,pastQ]
        rw [if_neg (show ¬ e ≤ t by omega)]
      rw [geom_tail_const hp hp' f d (rowPay init a) htail,hinit k.val k.isLt]
      simp [init]
    | succ v ih =>
      intro d hd
      have hd' : t-(d+1) = v := by omega
      have hq : f (d+1) = rowPay (q z v) a := by
        dsimp only [f,pastQ]
        rw [if_pos (show d+1 ≤ t by omega),hd']
      have hst := z.step_projection hs hs' c.h_pos c.h_le_one (c.D_pos hm)
        k.val k.isLt v (by omega) a ha
      change |rowPay (z.branch k.val (v+1)) a-
          ((1-p)*rowPay (z.branch k.val v) a+p*rowPay (q z v) a)| ≤ c.eps m at hst
      rw [geom_step hp hp' f hf d,hq]
      refine (tracking_step hp.le hp' hst (ih (d+1) hd')).trans ?_
      push_cast
      linarith
  exact (hind (t-d) d rfl).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show t-d ≤ c.T by omega)) (c.eps_nonneg hm))

/-- Uniform tracking of every column, including the fixed minimax-deficit
column and the best-response column chosen at the outer source. -/
theorem center_tracking_actual (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t < c.T) (hinit : ∀ k < c.K, z.branch k 0 = z.branch 0 0)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (d : ℕ) :
    |rowPay (pastX z t d) a - (rowPay z.anchor a/4 +
      (3/4)*W c (fun u => rowPay (pastQ z (z.branch 0 0) t u) a) d)| ≤ 1/1000000000 :=
  center_from_branch_tracking c z hm a t d _ fun k =>
    branch_tracking_actual c z hm hs hs' t ht hinit a ha k d

end Feedback.OccTrace
