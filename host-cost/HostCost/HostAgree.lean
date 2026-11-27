import HostCost.HostActualRun
import HostCost.HostResultCases

namespace Feedback.HostFullExecution
open HostExplicitInput HostInitialExecution HostEndpointCost HostSecurity HostOutput HostControl
variable {m n : ℕ} [NeZero m] [NeZero n]

def rowCertificate (s : Source m n) (hs : Admissible s) :=
  ApproximateRun.security (game s hs).R (game s hs).hR

def colCertificate (s : Source m n) (hs : Admissible s) :=
  ApproximateRun.security (game s hs).flip.R (game s hs).flip.hR

def rowReply (s : Source m n) := (security s.R).value
def colReply (s : Source m n) := (security (fun j i => s.C i j)).value

theorem right_rep (s : Source m n) (hs : Admissible s) :
    ApproximateEncodedOracle.Represents (colReply s) (colCertificate s hs) :=
  security_rep (game s hs).flip.R (game s hs).flip.hR

theorem left_rep (s : Source m n) (hs : Admissible s) :
    ApproximateEncodedOracle.Represents (rowReply s) (rowCertificate s hs) :=
  security_rep (game s hs).R (game s hs).hR

private theorem filter_on_reply (g : ApproximateRun.Game m n) (R C : Fin m → Fin n → ℤ)
    (H : ℤ) (u : ApproximateEncodedOracle.Output m n) (z : ApproximateLP.Certificate g.R ApproximateRun.error)
    (rep : ApproximateEncodedOracle.Represents u z) (hp : 0 < H)
    (hr : HostCandidateCost.table R H = g.R) (hc : HostCandidateCost.table C H = g.C) :
    (HostFilterExecution.run Clock.long R C H (row u)).result.map readPair =
      ApproximateRun.filter g Clock.long ⟨z.x,z.x_nonneg,z.x_sum⟩ := by
  have hv := row_valid rep
  have h := HostFilterExecution.correct Clock.long R C H (row u) g hv hp hr hc
  exact h.trans (congrArg (ApproximateRun.filter g Clock.long) (Subtype.ext (funext rep.row)))

theorem left_same (s : Source m n) (hs : Admissible s) :
    (left (prepare s).value (row (rowReply s))).result.map readPair =
      ApproximateRun.filter (game s hs) Clock.long
        ⟨(rowCertificate s hs).x,(rowCertificate s hs).x_nonneg,(rowCertificate s hs).x_sum⟩ := by
  let f := (prepare s).value
  obtain ⟨hd,hr,hc⟩ := prepare_exact s
  exact filter_on_reply (game s hs) f.R f.C f.den (rowReply s) (rowCertificate s hs)
    (left_rep s hs) (by exact_mod_cast hd) (funext fun i => funext (hr i)) (funext fun i => funext (hc i))

theorem right_same (s : Source m n) (hs : Admissible s) :
    (right (prepare s).value (row (colReply s))).result.map readPair =
      ApproximateRun.filter (game s hs).flip Clock.long
        ⟨(colCertificate s hs).x,(colCertificate s hs).x_nonneg,(colCertificate s hs).x_sum⟩ := by
  let f := (prepare s).value
  obtain ⟨hd,hr,hc⟩ := prepare_exact s
  exact filter_on_reply (game s hs).flip (fun j i => f.C i j) (fun j i => f.R i j)
    f.den (colReply s) (colCertificate s hs) (right_rep s hs) (by exact_mod_cast hd)
    (funext fun j => funext fun i => hc i j) (funext fun j => funext fun i => hr i j)

omit [NeZero m] [NeZero n] in
theorem read_swap (q : Option (HostOutput.Pair n m)) :
    (q.map Prod.swap).map (HostInitialExecution.readPair (m:=m) (n:=n)) =
      (q.map HostInitialExecution.readPair).map Prod.swap := by
  cases q <;> rfl

omit [NeZero m] [NeZero n] in
private theorem decodeCol {A : Fin m → Fin n → ℚ} (a : ApproximateEncodedOracle.Output m n)
    (z : ApproximateLP.Certificate A ApproximateRun.error) (rep : ApproximateEncodedOracle.Represents a z) :
    HostCandidateCost.decode (col a) = z.y := funext rep.col

omit [NeZero m] [NeZero n] in
private theorem cross_of_equal (x : Strategy m) (y : Strategy n)
    (u : Fin m → ℚ) (v : Fin n → ℚ) (h : HostCandidateCost.decode x = u) (h' : HostCandidateCost.decode y = v) :
    readPair (x,y) = (u,v) := Prod.ext h h'

theorem crosses (s : Source m n) (hs : Admissible s) :
    readPair (col (colReply s),col (rowReply s)) =
      ((colCertificate s hs).y,(rowCertificate s hs).y) :=
  cross_of_equal _ _ _ _ (decodeCol _ _ (right_rep s hs)) (decodeCol _ _ (left_rep s hs))

end Feedback.HostFullExecution

