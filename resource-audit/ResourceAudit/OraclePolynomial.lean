import ResourceAudit.BasicSaddle
import ResourceAudit.ExitEncoding
import ResourceAudit.CenterEncoding
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A single univariate polynomial majorizes the rational bit exponents of
both endpoint calls and both possible exits at every time step. The round
index never occurs in the polynomial, since the stored bank is on its fixed
grid after each update. -/
noncomputable section
open Polynomial
namespace Feedback.OraclePolynomial
open EndpointEncoding ExitEncoding

private def grow (u : ℕ) := (16*(u+1))^4

/-- Successive levels bound the security solve, center, first query and
reply, normalized feedback, second query and reply, then both gate exits. -/
def envelope (clock : ℕ) : ℕ → ℕ[X]
  | 0 => C clock + 2*X + 4
  | k+1 => (16*(envelope clock k + 1))^4

private def cap (clock L k : ℕ) := (envelope clock k).eval L

private theorem cap_zero (clock L : ℕ) : cap clock L 0 = clock + 2*L + 4 := by
  simp [cap, envelope]

private theorem cap_succ (clock L k : ℕ) : cap clock L (k+1) = grow (cap clock L k) := by
  simp [cap, envelope, grow]

private theorem cap_mono (clock L : ℕ) : Monotone (cap clock L) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [cap_succ]
  unfold grow
  ring_nf
  omega

private theorem basic_step {m n b u : ℕ} (hm : m ≤ u) (hn : n ≤ u) (hb : b ≤ u) :
    BasicSaddle.exponent m n b ≤ grow u := by
  calc
    _ ≤ BasicSaddle.exponent u u u := by simp only [BasicSaddle.exponent]; gcongr
    _ ≤ _ := by unfold BasicSaddle.exponent grow; ring_nf; omega

private theorem raw_step {m p b x u : ℕ} (hm : m ≤ u) (hp : p ≤ u) (hb : b ≤ u) (hx : x ≤ u) :
    rawExp m p b x ≤ grow u := by
  calc
    _ ≤ rawExp u u u u := by simp only [rawExp, baseExp]; gcongr
    _ ≤ _ := by unfold rawExp baseExp grow; ring_nf; omega

private theorem feedback_step {m p y u : ℕ} (hm : m ≤ u) (hp : p ≤ u) (hy : y ≤ u) :
    feedbackExp m p y ≤ grow u := by
  calc
    _ ≤ feedbackExp u u u := by unfold feedbackExp mixExp; gcongr
    _ ≤ _ := by unfold feedbackExp mixExp grow; ring_nf; omega

private theorem output_step {m n s b x y u : ℕ}
    (hm : m ≤ u) (hn : n ≤ u) (hs : s ≤ u) (hb : b ≤ u) (hx : x ≤ u) (hy : y ≤ u) :
    outputExp m n s b x y ≤ grow u := by
  calc
    _ ≤ outputExp u u u u u u := by simp only [outputExp, towardExp, weightExp, devExp, payExp]; gcongr
    _ ≤ _ := by unfold outputExp towardExp weightExp devExp payExp grow; ring_nf; omega

private theorem gate_step {m n p b x y u : ℕ}
    (hm : m ≤ u) (hn : n ≤ u) (hp : p ≤ u) (hb : b ≤ u) (hx : x ≤ u) (hy : y ≤ u) :
    gateExp p (devExp m n b x y) (devExp n m b y x) ≤ grow u := by
  calc
    _ ≤ gateExp u (devExp u u u u u) (devExp u u u u u) := by simp only [gateExp, devExp, payExp]; gcongr
    _ ≤ _ := by unfold gateExp devExp payExp grow; ring_nf; omega

/-- The numeric width budget for a single round. The two basic outputs
share an LP matrix row dimension of twice the row action count. -/
structure RoundBounds (m n B P Q S X₀ security limit : ℕ) : Prop where
  security_le : security ≤ limit
  center_le : X₀ ≤ limit
  raw₁_le : rawExp m P B X₀ ≤ limit
  basic₁_le : BasicSaddle.exponent (m+m) n (rawExp m P B X₀) ≤ limit
  feedback_le : feedbackExp m P (BasicSaddle.exponent (m+m) n (rawExp m P B X₀)) ≤ limit
  remainder :
    let y₁ := BasicSaddle.exponent (m+m) n (rawExp m P B X₀)
    let x₂ := feedbackExp m P y₁
    let a₂ := rawExp m Q B x₂
    let y₂ := BasicSaddle.exponent (m+m) n a₂
    a₂ ≤ limit ∧ y₂ ≤ limit ∧
      outputExp m n S B X₀ y₁ ≤ limit ∧ outputExp m n S B x₂ y₂ ≤ limit ∧
      gateExp P (devExp m n B X₀ y₁) (devExp n m B y₁ X₀) ≤ limit ∧
      gateExp Q (devExp m n B x₂ y₂) (devExp n m B y₂ x₂) ≤ limit ∧
      (S+(P+1))+(S+1) ≤ limit ∧ (S+(Q+1))+(S+1) ≤ limit

private structure InputsWithin (m n B P Q S clock u : ℕ) : Prop where
  rows : m ≤ u
  cols : n ≤ u
  doubled : m+m ≤ u
  matrix : B ≤ u
  target : P ≤ u
  reference : Q ≤ u
  tolerance : S ≤ u
  clock_le : clock ≤ u

/-- Choose an input-length bound for both orientations and all relevant
rational data. The additive three permits the fixed reference weight 1/5,
even with very short inputs. The clock contributes a fixed constant. -/
theorem phase_bounds (clock L m n B P Q S X₀ security : ℕ)
    (hm : m ≤ L) (hn : n ≤ L) (hb : B ≤ L) (hp : P ≤ L+3) (hq : Q ≤ L+3)
    (hs : S ≤ L+3)
    (hsec : security ≤ max (BasicSaddle.exponent m n B) (BasicSaddle.exponent n m B))
    (hcenter : X₀ ≤ clock + m + security + 1) :
    RoundBounds m n B P Q S X₀ security ((envelope clock 8).eval L) := by
  let W := cap clock L
  have carry {z i j : ℕ} (h : z ≤ W i) (hi : i ≤ j) : z ≤ W j :=
    h.trans (cap_mono clock L hi)
  have dims (i : ℕ) : InputsWithin m n B P Q S clock (W i) := by
    have h0 : clock+2*L+4 ≤ W i := by
      simpa only [W, cap_zero] using cap_mono clock L (Nat.zero_le i)
    constructor <;> omega
  have hsec₁ : security ≤ W 1 := by
    rw [show W 1 = grow (W 0) from cap_succ clock L 0]
    exact hsec.trans (max_le (basic_step (dims 0).rows (dims 0).cols (dims 0).matrix)
      (basic_step (dims 0).cols (dims 0).rows (dims 0).matrix))
  have hx : X₀ ≤ W 2 := by
    rw [show W 2 = grow (W 1) from cap_succ clock L 1]
    have hc := (dims 1).clock_le
    have hm' := (dims 1).rows
    calc
      _ ≤ W 1 + W 1 + W 1 + 1 := by omega
      _ ≤ _ := by unfold grow; ring_nf; omega
  let a₁ := rawExp m P B X₀
  let y₁ := BasicSaddle.exponent (m+m) n a₁
  let x₂ := feedbackExp m P y₁
  let a₂ := rawExp m Q B x₂
  let y₂ := BasicSaddle.exponent (m+m) n a₂
  have ha₁ : a₁ ≤ W 3 := by
    apply (raw_step (dims 2).rows (dims 2).target (dims 2).matrix hx).trans_eq
    exact (cap_succ clock L 2).symm
  have hy₁ : y₁ ≤ W 4 :=
    (basic_step (dims 3).doubled (dims 3).cols ha₁).trans_eq (cap_succ clock L 3).symm
  have hx₂ : x₂ ≤ W 5 :=
    (feedback_step (dims 4).rows (dims 4).target hy₁).trans_eq (cap_succ clock L 4).symm
  have ha₂ : a₂ ≤ W 6 :=
    (raw_step (dims 5).rows (dims 5).reference (dims 5).matrix hx₂).trans_eq
      (cap_succ clock L 5).symm
  have hy₂ : y₂ ≤ W 7 :=
    (basic_step (dims 6).doubled (dims 6).cols ha₂).trans_eq (cap_succ clock L 6).symm
  refine ⟨carry hsec₁ (by decide), carry hx (by decide), carry ha₁ (by decide),
    carry hy₁ (by decide), carry hx₂ (by decide),
    carry ha₂ (by decide), carry hy₂ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals change _ ≤ W 8
  all_goals rw [show W 8 = grow (W 7) from cap_succ clock L 7]
  · exact output_step (dims 7).rows (dims 7).cols (dims 7).tolerance (dims 7).matrix
      (carry hx (by decide)) (carry hy₁ (by decide))
  · exact output_step (dims 7).rows (dims 7).cols (dims 7).tolerance (dims 7).matrix
      (carry hx₂ (by decide)) hy₂
  · exact gate_step (dims 7).rows (dims 7).cols (dims 7).target (dims 7).matrix
      (carry hx (by decide)) (carry hy₁ (by decide))
  · exact gate_step (dims 7).rows (dims 7).cols (dims 7).reference (dims 7).matrix
      (carry hx₂ (by decide)) hy₂
  all_goals
    have hP := (dims 7).target
    have hQ := (dims 7).reference
    have hS := (dims 7).tolerance
    calc
      _ ≤ (W 7 + (W 7 + 1)) + (W 7 + 1) := by omega
      _ ≤ _ := by unfold grow; ring_nf; omega

/-- The bit exponent of the center has exactly one additive clock term. -/
def clockOffset (c : Clock) : ℕ := (4*c.K*c.D 1).log2+1

theorem center_input (c : Clock) (m security : ℕ) :
    CenterEncoding.centerExponent c m security ≤ clockOffset c + m + security + 1 := by
  unfold CenterEncoding.centerExponent clockOffset
  have := Nat.log2_le_self m
  omega

/-- A common return bound may add the two candidate row sizes and the two
candidate column sizes before applying the repair formula. -/
theorem combined_exit_bound {clock L m n B P Q S X₀ security : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) (hb : B ≤ L) (hs : S ≤ L+3)
    (h : RoundBounds m n B P Q S X₀ security ((envelope clock 8).eval L)) :
    let y₁ := BasicSaddle.exponent (m+m) n (rawExp m P B X₀)
    let x₂ := feedbackExp m P y₁
    let y₂ := BasicSaddle.exponent (m+m) n (rawExp m Q B x₂)
    outputExp m n S B (X₀+x₂) (y₁+y₂) ≤ (envelope clock 9).eval L := by
  let u := cap clock L 8
  have h0 : clock+2*L+4 ≤ u := by
    simpa only [u, cap_zero] using cap_mono clock L (show 0 ≤ 8 by decide)
  let y₁ := BasicSaddle.exponent (m+m) n (rawExp m P B X₀)
  let x₂ := feedbackExp m P y₁
  let y₂ := BasicSaddle.exponent (m+m) n (rawExp m Q B x₂)
  have hcenter : X₀ ≤ u := h.center_le
  have hy₁ : y₁ ≤ u := h.basic₁_le
  have hx₂ : x₂ ≤ u := h.feedback_le
  have hy₂ : y₂ ≤ u := h.remainder.2.1
  have hx : X₀+x₂ ≤ u+u := Nat.add_le_add hcenter hx₂
  have hy : y₁+y₂ ≤ u+u := Nat.add_le_add hy₁ hy₂
  change outputExp m n S B (X₀+x₂) (y₁+y₂) ≤ cap clock L 9
  rw [show cap clock L 9 = grow u from cap_succ clock L 8]
  calc
    _ ≤ outputExp u u u u (u+u) (u+u) := by
      have hm' : m ≤ u := by omega
      have hn' : n ≤ u := by omega
      have hs' : S ≤ u := by omega
      have hb' : B ≤ u := by omega
      simp only [outputExp, towardExp, weightExp, devExp, payExp]
      gcongr
    _ ≤ _ := by unfold outputExp towardExp weightExp devExp payExp grow; ring_nf; omega

#print axioms phase_bounds
#print axioms combined_exit_bound
end Feedback.OraclePolynomial
