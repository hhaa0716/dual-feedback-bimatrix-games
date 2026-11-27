import ResourceAudit.WholeOracleResource
import ResourceAudit.RationalGameDriver
import ResourceAudit.RationalOracleRunSound

/-! Resource bounds for the actual rational host with least-index ties.
The lexicographic paired solver is fixed once per matrix shape. Every
returned coordinate below belongs to this host's own rational profile. -/

open scoped BigOperators
noncomputable section
namespace Feedback.RationalGameResources
open AlgorithmExit RationalOracleLoop OracleLift EndpointEncoding
open ExactOracleReduction

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

abbrev exactGame (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :=
  RationalGameDriver.game R C security security endpointOracle endpointOracle c s

/-- Scalar cost obtained from the actual number of paired calls. The two
initializers each minimize m+n+1 coordinates. Every subsequent call has
the coordinate dimension corresponding to the selected orientation. -/
def scalarCalls (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) : ℕ :=
  let width := if (security (swap C)).v ≤ (security R).v then m+m+n+1 else n+n+m+1
  2*(m+n+1)+((exactGame R C c s).1-2)*width

theorem call_bounds (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :
    (exactGame R C c s).1 ≤ 2+2*c.T ∧
    scalarCalls R C c s ≤ 2*(m+n+1)+2*c.T*(2*(m+n)+1) := by
  have hc := RationalGameDriver.game_calls R C security security endpointOracle endpointOracle c s
  change (exactGame R C c s).1 ≤ 2+2*c.T at hc
  refine ⟨hc,?_⟩
  unfold scalarCalls
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul (by omega)
  split <;> omega

private theorem oriented_return_bits {p b L : ℕ} {s : ℚ} (hsbits : Bits p s)
    (hs : 0 < s) (hh : s ≤ 1/2) (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3) {pair : Profile m n}
    (hret : (RationalOracleLoop.run R C endpointOracle c s (security R).x).2 = some pair) :
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L
    (∀ i, Bits lim (pair.1 i)) ∧ (∀ j, Bits lim (pair.2 j)) := by
  have hh' : (s:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hh
  have lim := (reachable hsbits (by exact_mod_cast hs) hh' c R C hR hC hm hn hb hp).2.2
  obtain ⟨hr,hc⟩ := RationalOracleRunSound.run_bits R C endpointOracle c s hsbits hR hC
    (security R) (security_basic R) endpoint_basic hs hh hret
  exact ⟨fun i => (hr i).mono lim, fun j => (hc j).mono lim⟩

/-- The exact winning profile under the rational host's ordered tie policy
has polynomial coordinate width, also on the direct security exit and
after transposing a successful column-oriented profile back to the input. -/
theorem returned_bits {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < s) (hh : s ≤ 1/2)
    (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3)
    {pair : Profile m n} (hret : (exactGame R C c s).2 = some pair) :
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L
    (∀ i, Bits lim (pair.1 i)) ∧ (∀ j, Bits lim (pair.2 j)) := by
  dsimp only
  simp only [exactGame, RationalGameDriver.game] at hret
  split_ifs at hret
  · have he := Option.some.inj hret
    subst pair
    have hr := (WholeOracleResource.security_bits R hR).2.1
    have hc := (WholeOracleResource.security_bits (swap C) (fun j i => hC i j)).2.1
    exact ⟨fun i => (hc i).mono (WholeOracleResource.security_limit c hn hm hb),
      fun j => (hr j).mono (WholeOracleResource.security_limit c hm hn hb)⟩
  · exact oriented_return_bits hsbits hs hh c R C hR hC hm hn hb hp hret
  · cases he : (RationalOracleLoop.run (swap C) (swap R) endpointOracle c s
        (security (swap C)).x).2 with
    | none => simp [he] at hret
    | some q =>
      have hq : q.swap = pair := Option.some.inj (by simpa only [he,Option.map_some] using hret)
      obtain ⟨hr,hc⟩ := oriented_return_bits hsbits hs hh c (swap C) (swap R)
        (fun j i => hC i j) (fun j i => hR i j) hn hm hb hp he
      rw [← hq]
      exact ⟨hc,hr⟩

/-- Binary payload of the canonical rational pair of integers, including
one numerator sign bit and at least one digit for each magnitude. -/
def fieldBits (q : ℚ) : ℕ := q.num.natAbs.log2 + q.den.log2 + 3

private theorem log2_bound {z e : ℕ} (hz : z ≤ 2^e) : z.log2 ≤ e := by
  by_cases h : z=0
  · simp [h]
  · apply Nat.le_of_lt_succ ((Nat.log2_lt h).mpr _)
    apply hz.trans_lt
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^e := by positivity
    omega

theorem fieldBits_bound {e : ℕ} {q : ℚ} (hq : Bits e q) : fieldBits q ≤ 2*e+3 := by
  obtain ⟨hn,hd⟩ := hq.canonical
  have hn' : q.num.natAbs ≤ (2:ℕ)^e := by
    exact_mod_cast (show (q.num.natAbs:ℤ) ≤ (2:ℤ)^e by simpa only [Int.natCast_natAbs] using hn)
  have h₁ := log2_bound hn'
  have h₂ := log2_bound hd
  unfold fieldBits
  omega

theorem profile_payload_bound {m n L lim : ℕ} {pair : Profile m n}
    (hr : ∀ i, Bits lim (pair.1 i)) (hc : ∀ j, Bits lim (pair.2 j))
    (hm : m ≤ L) (hn : n ≤ L) :
    (∑ i, fieldBits (pair.1 i))+(∑ j, fieldBits (pair.2 j)) ≤ (2*L)*(2*lim+3) := by
  have bound {d : ℕ} (q : Fin d → ℚ) (h : ∀ i, Bits lim (q i)) :
      (∑ i, fieldBits (q i)) ≤ d*(2*lim+3) := by
    have aux := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fieldBits_bound (h i))
    simpa using aux
  have t := Nat.add_le_add (bound pair.1 hr) (bound pair.2 hc)
  rw [← Nat.add_mul] at t
  exact t.trans (Nat.mul_le_mul_right _ (by omega : m+n ≤ 2*L))

/-- Sum of the two complete strategy payloads, in their input dimensions.
Each numerator/denominator pair can also be padded to 2*lim+3 bits. -/
theorem total_return_bits {p b L : ℕ} {s : ℚ} (hsbits : Bits p s) (hs : 0 < s) (hh : s ≤ 1/2)
    (c : Clock) (R C : Mat (Fin m) (Fin n))
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (hm : m ≤ L) (hn : n ≤ L) (hb : b ≤ L) (hp : p ≤ L+3)
    {pair : Profile m n} (hret : (exactGame R C c s).2 = some pair) :
    let lim := (OraclePolynomial.envelope (OraclePolynomial.clockOffset c) 9).eval L
    (∑ i, fieldBits (pair.1 i))+(∑ j, fieldBits (pair.2 j)) ≤ (2*L)*(2*lim+3) := by
  obtain ⟨hr,hc⟩ := returned_bits hsbits hs hh c R C hR hC hm hn hb hp hret
  exact profile_payload_bound hr hc hm hn

end Feedback.RationalGameResources
