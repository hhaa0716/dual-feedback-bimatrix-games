import HostCost.HostCandidateRepair
import HostCost.HostCandidateCost
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Natural-coefficient polynomials for the charged pure-column scan and
the candidate repair, in both dimensions and the common operand width. -/
namespace Feedback.HostCandidatePolynomial
open HostCandidateCost Polynomial

def sideForm {R : Type*} [Semiring R] (m n b : R) : R :=
  (2*m*n+6*m+2)*(3*b+m+n+2+2)^2

def pureForm {R : Type*} [Semiring R] (m n b : R) : R :=
  let score := sideForm m n b + sideForm n m b + 5*(4*b+2)^2
  n*score+(3*n+2)*(4*b+n+2)^2

def repairForm {R : Type*} [Semiring R] (m n b : R) : R :=
  let w := 4*b
  let choice := 2*(w+2)^2+(m+4)*(w+b+2)^2+(n+4)*(w+b+2)^2
  sideForm m n b+sideForm n m b+5*(4*b+2)^2+choice

theorem eval_sideForm (m n b : ℕ[X]) (s : ℕ) :
    (sideForm m n b).eval s = sideCost (m.eval s) (n.eval s) (b.eval s) := by
  simp [sideForm,sideCost,sideWidth]

theorem eval_pureForm (m n b : ℕ[X]) (s : ℕ) :
    (pureForm m n b).eval s = pureCost (m.eval s) (n.eval s) (b.eval s) := by
  simp [pureForm,pureCost,scoreCost,eval_sideForm]

theorem eval_repairForm (m n b : ℕ[X]) (s : ℕ) :
    (repairForm m n b).eval s = repairCost (m.eval s) (n.eval s) (b.eval s) := by
  simp [repairForm,repairCost,choiceCost,mixPureCost,eval_sideForm]

theorem side_mono {m M n N b B : ℕ} (hm : m ≤ M) (hn : n ≤ N) (hb : b ≤ B) :
    sideCost m n b ≤ sideCost M N B := by
  unfold sideCost sideWidth
  gcongr

theorem pure_mono {m M n N b B : ℕ} (hm : m ≤ M) (hn : n ≤ N) (hb : b ≤ B) :
    pureCost m n b ≤ pureCost M N B := by
  have h₁ := side_mono hm hn hb
  have h₂ := side_mono hn hm hb
  unfold pureCost scoreCost
  gcongr

theorem repair_mono {m M n N b B : ℕ} (hm : m ≤ M) (hn : n ≤ N) (hb : b ≤ B) :
    repairCost m n b ≤ repairCost M N B := by
  have h₁ := side_mono hm hn hb
  have h₂ := side_mono hn hm hb
  unfold repairCost choiceCost mixPureCost
  gcongr

end Feedback.HostCandidatePolynomial
