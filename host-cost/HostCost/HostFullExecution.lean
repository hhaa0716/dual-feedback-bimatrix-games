import HostCost.HostAgree

/-! Exact agreement on each possible initialization route. The arithmetic and
certificate data on this execution are the same ones charged by encoded_ticks. -/
namespace Feedback.HostFullExecution
open HostExplicitInput HostInitialExecution HostSecurity HostControl
variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem routed {X Y : Type} (a b : Bool) (a' b' : Prop)
    [Decidable a'] [Decidable b'] (ha : a = decide a') (hb : b = decide b')
    (x y : Option X) (z : X) (u v : Option Y) (w : Y) (read : X → Y)
    (hx : x.map read = u) (hy : y.map read = v) (hz : read z = w) :
    (if a then x else if b then y else some z).map read =
      (if a' then u else if b' then v else some w) := by
  subst a b
  by_cases h : a'
  · simpa only [h,decide_true,if_true] using hx
  · by_cases h' : b'
    · simpa only [h,h',decide_false,decide_true,Bool.false_eq_true,↓reduceIte] using hy
    · simpa only [h,h',decide_false,Bool.false_eq_true,↓reduceIte,Option.map_some] using congrArg some hz

theorem run_correct (s : Source m n) (hs : Admissible s) :
    (run s).result.map readPair = ApproximateRun.solve (game s hs) := by
  let g := game s hs
  let a := rowCertificate s hs
  let b := colCertificate s hs
  let x := (left (prepare s).value (row (rowReply s))).result
  let y := (right (prepare s).value (row (colReply s))).result
  have hm := routed (high (rowReply s)).value (high (colReply s)).value
    (ApproximateGates.s<a.upper) (ApproximateGates.s<b.upper)
    (high_correct (left_rep s hs)) (high_correct (right_rep s hs))
    x (y.map Prod.swap) (col (colReply s),col (rowReply s))
    (ApproximateRun.filter g Clock.long ⟨a.x,a.x_nonneg,a.x_sum⟩)
    ((ApproximateRun.filter g.flip Clock.long ⟨b.x,b.x_nonneg,b.x_sum⟩).map Prod.swap)
    (b.y,a.y) readPair (left_same s hs)
    ((read_swap y).trans (congrArg (Option.map Prod.swap) (right_same s hs))) (crosses s hs)
  exact (congrArg (Option.map readPair) (driver_choices s left right)).trans
    (hm.trans ((mathematical_choices g a b).symm.trans (ApproximateRun.solve_eq_dispatch g).symm))

theorem returned_correct (s : Source m n) (hs : Admissible s) (p : HostOutput.Pair m n)
    (h : (run s).result = some p) :
    AlgorithmExit.eqm ApproximateGates.s s.R s.C (readPair p).1 (readPair p).2 := by
  have he : ApproximateRun.solve (game s hs) = some (readPair p) :=
    (run_correct s hs).symm.trans (congrArg (Option.map readPair) h)
  exact ApproximateRun.solve_sound (game s hs) he

end Feedback.HostFullExecution

