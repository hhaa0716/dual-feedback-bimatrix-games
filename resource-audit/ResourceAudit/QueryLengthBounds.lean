import ResourceAudit.BasicLexSaddle
import ResourceAudit.OraclePolynomial

/-! Length of all fields in a dense exact-value LP packet, with a direction
bit, three unary headers and a signed fixed-width fraction per coefficient. -/
namespace Feedback.QueryEncodingLength
open Polynomial

def dim (m n : ℕ) := m+(n+1)
def rows (m n k : ℕ) := (m+n)+((2+2)+(m+n))+k*2
def width (m n b : ℕ) := max b (BasicSaddle.exponent m n b)
def wireSize (r d B : ℕ) := 1+((r+1)+(d+1)+(B+1)+(r*d+r+d)*(2*(B+1)+1))

/-- A full packet at any prefix of the lexicographic solve. -/
def cap (m n b : ℕ) := wireSize (rows m n (dim m n)) (dim m n) (width m n b)

def sizeCap (L W : ℕ) := wireSize (16*L+6) (4*L+1) W

noncomputable def sizePoly (w : ℕ[X]) : ℕ[X] :=
  let r := 16*X+6
  let d := 4*X+1
  1+((r+1)+(d+1)+(w+1)+(r*d+r+d)*(2*(w+1)+1))

theorem sizePoly_eval (w : ℕ[X]) (L : ℕ) :
    (sizePoly w).eval L = sizeCap L (w.eval L) := by
  simp [sizePoly, sizeCap, wireSize]

theorem cap_le {m n b L W : ℕ} (hm : m ≤ 2*L) (hn : n ≤ 2*L) (hb : b ≤ W)
    (hE : BasicSaddle.exponent m n b ≤ W) : cap m n b ≤ sizeCap L W := by
  have hrow : rows m n (dim m n) ≤ 16*L+6 := by unfold rows dim; omega
  have hdim : dim m n ≤ 4*L+1 := by unfold dim; omega
  have hw : width m n b ≤ W := max_le hb hE
  unfold cap sizeCap wireSize
  gcongr

theorem prefixSize_le_cap (m n b : ℕ) (k : Fin (dim m n)) :
    wireSize (rows m n k.val) (dim m n) (width m n b) ≤ cap m n b := by
  have hr : rows m n k.val ≤ rows m n (dim m n) := by
    unfold rows
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt.le) _
  unfold cap wireSize
  gcongr

/-- Both orientations of initialization and both LPs at an arbitrary round
share one scalar-input-length polynomial. The warm clock affects coefficients. -/
theorem phase_caps {m n b p L : ℕ} (c : Clock) (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L)
    (hp : p ≤ L+3) :
    let off := OraclePolynomial.clockOffset c
    let u := sizePoly (OraclePolynomial.envelope off 8)
    let sec := BasicSaddle.exponent m n b
    let center := CenterEncoding.centerExponent c m sec
    let f := EndpointEncoding.rawExp m p b center
    let q := EndpointEncoding.feedbackExp m p (BasicSaddle.exponent (m+m) n f)
    let r := EndpointEncoding.rawExp m 3 b q
    cap m n b ≤ u.eval L ∧ cap n m b ≤ u.eval L ∧ cap (m+m) n f ≤ u.eval L ∧
      cap (m+m) n r ≤ u.eval L := by
  let off := OraclePolynomial.clockOffset c
  let W := (OraclePolynomial.envelope off 8).eval L
  let sec := BasicSaddle.exponent m n b
  let center := CenterEncoding.centerExponent c m sec
  have ph := OraclePolynomial.phase_bounds off L m n b p 3 p center sec hm hn hb hp
    (by omega) hp (le_max_left _ _) (OraclePolynomial.center_input c m sec)
  have phswap := OraclePolynomial.phase_bounds off L n m b 0 3 0 0 (BasicSaddle.exponent n m b)
    hn hm hb (by omega) (by omega) (by omega) (le_max_left _ _) (Nat.zero_le _)
  have hsec : sec ≤ W := ph.security_le
  have hswap : BasicSaddle.exponent n m b ≤ W := phswap.security_le
  have hbsec : b ≤ sec := by
    unfold sec BasicSaddle.exponent
    ring_nf
    omega
  dsimp only
  rw [sizePoly_eval]
  exact ⟨cap_le (by omega) (by omega) (hbsec.trans hsec) hsec,
    cap_le (by omega) (by omega) (hbsec.trans hsec) hswap,
    cap_le (by omega) (by omega) ph.raw₁_le ph.basic₁_le,
    cap_le (by omega) (by omega) ph.remainder.1 ph.remainder.2.1⟩

#print axioms phase_caps
end Feedback.QueryEncodingLength

