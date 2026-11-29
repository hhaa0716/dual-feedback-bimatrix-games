import Feedback.Main
import Feedback.Duality

/-! Stop at a failed first LP. The raw-slope cap does not need a failed second
LP at this time, or an actual last filter update. Append a mathematically
defined row after the current state solely to reuse the prefix theorem. -/
noncomputable section
namespace Feedback.MatrixRun
variable {m n K T D : ℕ} {h s value : ℝ} (z : MatrixRun m n K T D h s value)

def virtualBranch (k t : ℕ) : Fin m → ℝ :=
  if t = T+1 then
    gridRow D (mixRows (rate h k) (z.branch k T) (feedbackRow s (z.firstDual T)))
  else z.branch k t

theorem virtualBranch_eq (k t : ℕ) (ht : t ≤ T) : z.virtualBranch k t = z.branch k t := by
  simp only [virtualBranch, if_neg (show t ≠ T+1 by omega)]

theorem virtualCenter_eq (t : ℕ) (ht : t ≤ T) :
    bankCenter K z.anchor z.virtualBranch t = bankCenter K z.anchor z.branch t := by
  simp only [bankCenter, z.virtualBranch_eq _ _ ht]

def CurrentBest : Prop := ∀ j,
  rowPay (bankCenter K z.anchor z.branch T) (fun i => z.C i j) ≤
  rowPay (bankCenter K z.anchor z.branch T) (fun i => z.C i (z.best T))

def CurrentCertificate : Prop := ∀ j,
  s < dualScore s (z.firstDual T) (fun i => z.R i j)
    (rowPay (bankCenter K z.anchor z.branch T) (fun i => z.R i j))
    (rowPay (bankCenter K z.anchor z.branch T) (fun i => z.C i (z.best T)) -
     rowPay (bankCenter K z.anchor z.branch T) (fun i => z.C i j))

def appendFailure (hs0 : 0 < s) (hs1 : s ≤ 1/2) (hh : 0 < h) (hh1 : h ≤ 1)
    (hD : 0 < D) (hb : z.CurrentBest) (hf : z.CurrentCertificate) :
    MatrixRun m n K (T+1) D h s value where
  R := z.R
  C := z.C
  anchor := z.anchor
  branch := z.virtualBranch
  firstDual := z.firstDual
  best := z.best
  Runit := z.Runit
  Cunit := z.Cunit
  anchorMix := z.anchorMix
  security_cert := z.security_cert
  branchMix := by
    intro k hk t
    by_cases he : t = T+1
    · rw [virtualBranch, if_pos he]
      have hp := And.intro (rate_pos hh k).le (rate_le_one hh hh1 k)
      have hq := feedbackRow_mix s (z.firstDual T) hs0 hs1
      have hm := rowMix_mixture (rate h k) hp (z.branchMix k hk T) hq
      have hgrid := largestRemainder_spec _ hD hm.1 hm.2
      exact ⟨hgrid.2.2.1, hgrid.2.1⟩
    · rw [virtualBranch, if_neg he]
      exact z.branchMix k hk t
  table_best := by
    intro t ht
    rw [z.virtualCenter_eq t (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact z.table_best t ht
    · exact hb
  first_certificate := by
    intro t ht
    rw [z.virtualCenter_eq t (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact z.first_certificate t ht
    · exact hf
  rounded := by
    intro k hk t ht
    rw [z.virtualBranch_eq k t (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [z.virtualBranch_eq k (t+1) (by omega)]
      exact z.rounded k hk t ht
    · simp [virtualBranch]

/-- A non-triggering current first LP after a warmed prefix obeys the cap,
independently of the outcome of the next gate. The error allowance in this
version counts the virtual last step when using the uniform horizon bound. -/
theorem current_raw_slope (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (hh : 0 < h) (hh' : h ≤ 1) (hD : 0 < D) (hK : 0 < K) (hdiv : 256 ∣ K)
    (hβ : 1/(7*(K:ℝ))+((T+1:ℕ):ℝ)*((m:ℝ)/(2*D)) ≤ 1/65536)
    (hwarm : window h (3*K/16-1) ≤ T)
    (hb : z.CurrentBest) (hf : z.CurrentCertificate) :
    z.rawSlope T < 1/s-5/4-3/20 :=
  (z.appendFailure (by linarith) (by linarith) hh hh' hD hb hf).warmed_raw_slope
    hs hs' hv hh hh' hD hK hdiv hβ T (Nat.lt_succ_self T) hwarm

/-- On the manuscript's clocks, at most the first LP has been inspected on
the present round. Only the preceding rounds need actual updates. -/
theorem paper_current_cap (c : Clock) (run : MatrixRun m n c.K T (c.D m) c.h s value)
    (hm : 0 < m) (hT : T < c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (hwarm : window c.h (c.H-1) ≤ T)
    (hb : run.CurrentBest) (hf : run.CurrentCertificate) :
    run.rawSlope T < reducedCap s :=
  paper_history_cap c (run.appendFailure (by linarith) (by linarith)
    c.h_pos c.h_le_one (c.D_pos hm) hb hf) hm (by omega) hs hs' hv T
    (Nat.lt_succ_self T) hwarm

/-- The clipped separation on one original matrix column at the current
round. The warm-up penalty is present exactly before the historical window
fits. All expectations are taken at the discrete, rounded center. -/
def CurrentColumnSeparation (c : Clock)
    (run : MatrixRun m n c.K T (c.D m) c.h s value) (j : Fin n) : Prop :=
  let x := bankCenter c.K run.anchor run.branch T
  let row := rowPay x (fun i => run.R i j)
  let gap := rowPay x (fun i => run.C i (run.best T)) - rowPay x (fun i => run.C i j)
  let q := rowPay (feedbackRow s (run.firstDual T)) (fun i => run.R i j)
  let a := clipSlope s (run.rawSlope T)
  let anchor := rowPay run.anchor (fun i => run.R i j)
  1/5 * (1+a) - (clipA s + clipB s*a)
      - payoffScale s * clipPenalty s (decide (T < window c.h (c.H-1))) ≤
    payoffScale s * (q - row + a*gap)
      - (max (1/5) (payoffScale s*anchor) - payoffScale s*anchor)/4

theorem paper_current_column_separation (c : Clock)
    (run : MatrixRun m n c.K T (c.D m) c.h s value)
    (hm : 0 < m) (hT : T < c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (hb : run.CurrentBest) (hf : run.CurrentCertificate)
    (j : Fin n) : CurrentColumnSeparation c run j := by
  have sep := paper_column_separation c (run.appendFailure (by linarith) (by linarith)
    c.h_pos c.h_le_one (c.D_pos hm) hb hf) hm (by omega) hs hs' hv T
    (Nat.lt_succ_self T) j c.mu le_rfl
  simpa only [CurrentColumnSeparation, rawSlope, appendFailure,
    run.virtualCenter_eq T (le_refl T), sub_le_sub_iff_right] using sep

open WeightedTest in
private theorem failed_scores_at_best {R C : Fin m → Fin n → ℝ}
    [Nonempty (Fin m)] [Nonempty (Fin n)]
    (x : Fin m → ℝ) (b : Fin n) (hb : ∀ j, base C x j ≤ base C x b)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (sol : EndpointSaddle s R (base R x) (gap C x))
    (failed : s < psi s (rowRegret R x sol.y) (colRegret C x sol.y)) :
    ∀ j, s < dualScore s sol.π (fun i => R i j) (base R x j)
      (base C x b - base C x j) := by
  have hbest : top (base C x) = base C x b := by
    obtain ⟨j, hj⟩ := top_attained (base C x)
    exact le_antisymm (hj.trans_le (hb j)) (le_top _ _)
  simpa only [gap, hbest] using actual_dual_of_failed_output hs hs' R C x s sol failed

open WeightedTest in
/-- Assemble the prefix from the returned LP primal/dual pairs and actual
rounded updates. Only rounds strictly before T must have failed and updated.
The normalized initial branches suffice; entries after T are filled with
the anchor for the total-function representation. -/
def ofFailedFirstOutputs [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (anchor : Fin m → ℝ)
    (branch : ℕ → ℕ → Fin m → ℝ) (best : ℕ → Fin n)
    (sol : ∀ t, let x := bankCenter K anchor branch t
      EndpointSaddle s R (base R x) (gap C x))
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (ha : isRowMix anchor) (init : ∀ k < K, isRowMix (branch k 0))
    (security : ∀ j, value ≤ rowPay anchor (fun i => R i j))
    (hs : 0 < s) (hs' : s ≤ 1/2) (hh : 0 < h) (hh' : h ≤ 1) (hD : 0 < D)
    (chosen_best : ∀ t < T, let x := bankCenter K anchor branch t
      ∀ j, base C x j ≤ base C x (best t))
    (failed : ∀ t < T, let x := bankCenter K anchor branch t
      s < psi s (rowRegret R x (sol t).y) (colRegret C x (sol t).y))
    (updated : ∀ k < K, ∀ t < T, branch k (t+1) =
      gridRow D (mixRows (rate h k) (branch k t) (feedbackRow s (sol t).π))) :
    MatrixRun m n K T D h s value := by
  let rows := fun k t => if t ≤ T then branch k t else anchor
  have center (t : ℕ) (ht : t ≤ T) :
      bankCenter K anchor rows t = bankCenter K anchor branch t := by
    simp only [bankCenter, rows, if_pos ht]
  have normalized (k : ℕ) (hk : k < K) (t : ℕ) (ht : t ≤ T) : isRowMix (branch k t) := by
    induction t with
    | zero => exact init k hk
    | succ t ih =>
      rw [updated k hk t (by omega)]
      have mix := rowMix_mixture (rate h k) ⟨(rate_pos hh k).le, rate_le_one hh hh' k⟩
        (ih (by omega)) (feedbackRow_mix s (sol t).π hs hs')
      have grid := largestRemainder_spec _ hD mix.1 mix.2
      exact ⟨grid.2.2.1, grid.2.1⟩
  refine {
    R := R, C := C, anchor := anchor, branch := rows, firstDual := fun t => (sol t).π,
    best := best, Runit := hR, Cunit := hC, anchorMix := ha, security_cert := security,
    branchMix := ?_, table_best := ?_, first_certificate := ?_, rounded := ?_ }
  · intro k hk t
    by_cases ht : t ≤ T
    · simpa only [rows, if_pos ht] using normalized k hk t ht
    · simpa only [rows, if_neg ht] using ha
  · intro t ht
    rw [center t ht.le]
    exact chosen_best t ht
  · intro t ht
    rw [center t ht.le]
    exact failed_scores_at_best _ _ (chosen_best t ht) hs.le hs' (sol t) (failed t ht)
  · intro k hk t ht
    simpa only [rows, if_pos ht.le, if_pos (show t+1 ≤ T by omega)] using updated k hk t ht

open WeightedTest in
/-- This theorem takes the score and the two components of the actual
current LP output. It gives all column inequalities on both clocks, and the
strict raw-slope bound after warm-up, before the next gate or update. -/
theorem paper_failed_first_output (c : Clock)
    (run : MatrixRun m n c.K T (c.D m) c.h s value)
    [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hm : 0 < m) (hT : T < c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (hb : run.CurrentBest)
    (sol : let x := bankCenter c.K run.anchor run.branch T
      EndpointSaddle s run.R (base run.R x) (gap run.C x))
    (dual_used : run.firstDual T = sol.π)
    (failed : let x := bankCenter c.K run.anchor run.branch T
      s < psi s (rowRegret run.R x sol.y) (colRegret run.C x sol.y)) :
    (window c.h (c.H-1) ≤ T → run.rawSlope T < reducedCap s) ∧
      ∀ j, CurrentColumnSeparation c run j := by
  let x := bankCenter c.K run.anchor run.branch T
  have cert : run.CurrentCertificate := by
    intro j
    rw [dual_used]
    exact failed_scores_at_best x (run.best T) hb (by linarith) (by linarith) sol failed j
  exact ⟨fun hw => paper_current_cap c run hm hT hs hs' hv hw hb cert,
    paper_current_column_separation c run hm hT hs hs' hv hb cert⟩

open WeightedTest in
/-- Both conclusions expressed solely in the original table, the returned
LP solutions and the visited branch states. Scores and best replies are
read through the current round T; actual updates are used only for t < T. -/
theorem paper_observed_prefix (c : Clock) [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (anchor : Fin m → ℝ)
    (branch : ℕ → ℕ → Fin m → ℝ) (best : ℕ → Fin n)
    (sol : ∀ t, t ≤ T → let x := bankCenter c.K anchor branch t
      EndpointSaddle s R (base R x) (gap C x))
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (ha : isRowMix anchor) (init : ∀ k < c.K, isRowMix (branch k 0))
    (security : ∀ j, value ≤ base R anchor j)
    (hm : 0 < m) (hT : T < c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (chosen_best : ∀ t ≤ T, let x := bankCenter c.K anchor branch t
      ∀ j, base C x j ≤ base C x (best t))
    (failed : ∀ t (ht : t ≤ T), let x := bankCenter c.K anchor branch t
      s < psi s (rowRegret R x (sol t ht).y) (colRegret C x (sol t ht).y))
    (updated : ∀ k < c.K, ∀ t (ht : t < T), branch k (t+1) =
      gridRow (c.D m) (mixRows (rate c.h k) (branch k t) (feedbackRow s (sol t ht.le).π))) :
    let x := bankCenter c.K anchor branch T
    let π := (sol T (le_refl T)).π
    let raw := dualWeight s π / (1-dualWeight s π)
    let a := clipSlope s raw
    (window c.h (c.H-1) ≤ T → raw < reducedCap s) ∧ ∀ j,
      1/5*(1+a) - (clipA s + clipB s*a) -
        payoffScale s * clipPenalty s (decide (T < window c.h (c.H-1))) ≤
      payoffScale s * (base R (feedbackRow s π) j - base R x j +
        a*(base C x (best T)-base C x j)) -
        (max (1/5) (payoffScale s * base R anchor j) - payoffScale s * base R anchor j)/4 := by
  let allSol (t : ℕ) : EndpointSaddle s R (base R (bankCenter c.K anchor branch t))
      (gap C (bankCenter c.K anchor branch t)) :=
    if ht : t ≤ T then sol t ht else Classical.choice (endpoint_saddle_exists _ _ _ _)
  have visited (t : ℕ) (ht : t ≤ T) : allSol t = sol t ht := by simp only [allSol, dif_pos ht]
  let run := ofFailedFirstOutputs R C anchor branch best allSol hR hC ha init security
    (by linarith) (by linarith) c.h_pos c.h_le_one (c.D_pos hm)
    (fun t ht => chosen_best t ht.le)
    (fun t ht => by simpa only [visited t ht.le] using failed t ht.le)
    (fun k hk t ht => by simpa only [visited t ht.le] using updated k hk t ht)
  have center : bankCenter c.K run.anchor run.branch T = bankCenter c.K anchor branch T := by
    simp only [run, ofFailedFirstOutputs, bankCenter, if_pos (le_refl T)]
  have hb : run.CurrentBest := by
    unfold CurrentBest
    rw [center]
    exact chosen_best T (le_refl T)
  have cert : run.CurrentCertificate := by
    unfold CurrentCertificate
    rw [center]
    simpa only [run, ofFailedFirstOutputs, visited T (le_refl T), base] using
      failed_scores_at_best _ _ (chosen_best T (le_refl T))
        (by linarith) (by linarith) (sol T (le_refl T)) (failed T (le_refl T))
  constructor
  · intro hw
    simpa only [run, rawSlope, ofFailedFirstOutputs, visited T (le_refl T)] using
      paper_current_cap c run hm hT hs hs' hv hw hb cert
  · intro j
    have h := paper_current_column_separation c run hm hT hs hs' hv hb cert j
    simp only [CurrentColumnSeparation, center, rawSlope] at h
    simpa only [run, ofFailedFirstOutputs, visited T (le_refl T), base] using h

end Feedback.MatrixRun
