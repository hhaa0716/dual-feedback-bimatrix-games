import ResourceAudit.ExactOracleReduction

/-! Whole-game resource accounting for the exact rational LP value oracle.
Both security solutions are computed once. The selected security row is
passed into the cached bank evaluator in the winning orientation. Profiles
use the tie choices of ExactCallSchedule. A different deterministic choice
among tied best replies can return a different valid profile. -/

noncomputable section
namespace Feedback.WholeOracleResource
open AlgorithmExit RationalStage RationalGateOutput ExactOracleReduction OracleLift EndpointEncoding
open ExactCallSchedule

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

structure Result (m n : ℕ) where
  pairedCalls : ℕ
  scalarCalls : ℕ
  output : Option (Profile m n)

/-- The scan receives a cached anchor and never calls the initializer. -/
def cachedScan (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) :=
  scan (castMatrix R) (castMatrix C) (solve R C) c s (lit anchor) c.T
    (atRound (castMatrix R) (castMatrix C) (solve R C) c s (lit anchor) 0)

/-- The low branch returns the two security minimizers. Above target, ties
between security values select the original row orientation. -/
def evaluate (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) : Result m n :=
  let row := security R
  let col := security (swap C)
  let initCalls := 2*(m+n+1)
  if row.v ≤ s ∧ col.v ≤ s then
    ⟨2,initCalls,some (lit col.y,lit row.y)⟩
  else if col.v ≤ row.v then
    let trace := cachedScan R C c s row.x
    ⟨2+trace.1,initCalls+trace.1*(m+m+n+1),trace.2⟩
  else
    let trace := cachedScan (swap C) (swap R) c s col.x
    ⟨2+trace.1,initCalls+trace.1*(n+n+m+1),trace.2.map Prod.swap⟩

/-- Exact count bounds for both security LPs, all oriented endpoint LPs
and the sequential coordinate minima needed to solve each paired LP. -/
theorem call_bounds (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :
    (evaluate R C c s).pairedCalls ≤ 2+2*c.T ∧
    (evaluate R C c s).scalarCalls ≤ 2*(m+n+1)+2*c.T*(2*(m+n)+1) := by
  simp only [evaluate]
  split_ifs
  · exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  · have h := (exact_call_schedule (castMatrix R) (castMatrix C) (solve R C) c s
      (lit (security R).x)).2
    exact ⟨h,value_call_bound R C c s⟩
  · have h := (exact_call_schedule (castMatrix (swap C)) (castMatrix (swap R))
      (solve (swap C) (swap R)) c s (lit (security (swap C)).x)).2
    have hs := value_call_bound (swap C) (swap R) c s
    rw [show n+m=m+n by omega] at hs
    exact ⟨h,hs⟩

/-- The cached implementation realizes the three branches of initialization
and returns the first passing profile in the selected orientation. -/
theorem output_eq (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :
    let row := security R
    let col := security (swap C)
    (evaluate R C c s).output =
      if row.v ≤ s ∧ col.v ≤ s then some (lit col.y,lit row.y)
      else if col.v ≤ row.v then
        FilterAlgorithm.output (castMatrix R) (castMatrix C) (solve R C) c s (lit row.x)
      else (FilterAlgorithm.output (castMatrix (swap C)) (castMatrix (swap R))
        (solve (swap C) (swap R)) c s (lit col.x)).map Prod.swap := by
  dsimp only
  simp only [evaluate]
  split_ifs
  · rfl
  · exact (exact_call_schedule (castMatrix R) (castMatrix C) (solve R C) c s
      (lit (security R).x)).1
  · exact congrArg (Option.map Prod.swap) (exact_call_schedule (castMatrix (swap C))
      (castMatrix (swap R)) (solve (swap C) (swap R)) c s (lit (security (swap C)).x)).1

/-- The initials include both minimizing strategies and both security values.
Every coordinate is from the lexicographically recovered basic solution. -/
theorem security_bits {b : ℕ} (M : Mat (Fin m) (Fin n))
    (hM : ∀ i j, Bits b (M i j)) :
    (∀ i, Bits (BasicSaddle.exponent m n b) ((security M).x i)) ∧
    (∀ j, Bits (BasicSaddle.exponent m n b) ((security M).y j)) ∧
    Bits (BasicSaddle.exponent m n b) (security M).v := by
  have hE := BasicSaddle.lexSelectWith_encoding
    (BasicSaddle.coordinateOrder (Equiv.refl (Fin m)) (Equiv.refl (Fin n)))
    M b (fun i j => (hM i j).canonical)
  change BasicSaddle.Encoded _ (security M) at hE
  simp only [Fintype.card_fin] at hE
  obtain ⟨D,hd,hD,N,hN,hr,hc,hv⟩ := hE
  exact ⟨fun i => ⟨_,D,hd,hN _,hD,hr i⟩,fun j => ⟨_,D,hd,hN _,hD,hc j⟩,
    ⟨_,D,hd,hN _,hD,hv⟩⟩

private theorem envelope_step (off k L : ℕ) :
    (OraclePolynomial.envelope off (k+1)).eval L =
      (16*((OraclePolynomial.envelope off k).eval L+1))^4 := by
  rw [OraclePolynomial.envelope]
  simp

omit [Nonempty (Fin m)] [Nonempty (Fin n)] in
theorem security_limit (c : Clock) {b L : ℕ} (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) :
    BasicSaddle.exponent m n b ≤ (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L := by
  let off := OraclePolynomial.clockOffset c
  have h := OraclePolynomial.phase_bounds off L m n b 0 3 0 0 (BasicSaddle.exponent m n b)
    hm hn hb (by omega) (by omega) (by omega) (le_max_left _ _) (Nat.zero_le _)
  let u := (OraclePolynomial.envelope off 8).eval L
  have h₈ : BasicSaddle.exponent m n b ≤ u := h.security_le
  have h₉ : (OraclePolynomial.envelope off 9).eval L = (16*(u+1))^4 :=
    envelope_step off 8 L
  change _ ≤ (OraclePolynomial.envelope off 9).eval L
  rw [h₉]
  exact (h₈.trans (by omega : u ≤ 16*(u+1))).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)

/-- Polynomial coordinate width for every return of the whole algorithm,
including a low-valued initialization exit and a swapped high-valued run. -/
theorem returned_bits {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < (s:ℝ))
    (hs' : (s:ℝ) ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3)
    {pair : Profile m n} (hret : (evaluate R C c s).output = some pair) :
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L
    ∃ x : Fin m → ℚ, ∃ y : Fin n → ℚ, pair = (lit x,lit y) ∧
      (∀ i, Bits lim (x i)) ∧ (∀ j, Bits lim (y j)) := by
  dsimp only
  simp only [evaluate] at hret
  split_ifs at hret
  · have er := (security_bits R hR).2.1
    have ec := (security_bits (swap C) (fun j i => hC i j)).2.1
    exact ⟨(security (swap C)).y,(security R).y,(Option.some.inj hret).symm,
      fun i => (ec i).mono (security_limit c hn hm hb),
      fun j => (er j).mono (security_limit c hm hn hb)⟩
  · exact ExactOracleReduction.returned_bits hsbits hs hs' c R C hR hC hm hn hb hp hret
  · change ((run (swap C) (swap R) c s).2.map Prod.swap) = some pair at hret
    cases he : (run (swap C) (swap R) c s).2 with
    | none => simp [he] at hret
    | some q =>
      have hq : q.swap = pair := Option.some.inj (by simpa only [he,Option.map_some] using hret)
      obtain ⟨a,d,eq,ha,hd⟩ := ExactOracleReduction.returned_bits hsbits hs hs' c
        (swap C) (swap R) (fun j i => hC i j) (fun j i => hR i j) hn hm hb hp he
      exact ⟨d,a,hq.symm.trans (congrArg Prod.swap eq),hd,ha⟩

end Feedback.WholeOracleResource




