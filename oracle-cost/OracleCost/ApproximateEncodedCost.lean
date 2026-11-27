import OracleCost.ApproximateEncodedOracle

/-! A polynomial bound for the actual signed-operand charges of one
encoded oracle call, from integer coefficient preparation through both
unreduced endpoint fractions. -/
namespace Feedback.ApproximateEncodedOracle
open ApproximateCache ApproximateRoundMeter ApproximateReadback ApproximatePrimitives EncodedReadout
variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem abs_nat (a : ℤ) (b : ℕ) (ha : |a| ≤ (2:ℤ)^b) : a.natAbs ≤ 2^b := by
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

omit [NeZero m] [NeZero n] in
theorem within_mono {c : Cache m n} {K b B : ℕ} (h : Within c K b) (hb : b ≤ B) :
    Within c K B := by
  have hn : (2:ℕ)^b ≤ 2^B := Nat.pow_le_pow_right (by decide) hb
  have hz : (2:ℤ)^b ≤ 2^B := by exact_mod_cast hn
  exact ⟨h.m_le.trans hn,h.n_le.trans hn,h.k_le.trans hn,
    fun i => (h.score i).trans hz, fun i => (h.numerator i).trans hz,
    fun j => (h.count j).trans hz,h.denominator.trans hz⟩

def tailBudget (L d B U : ℕ) := 
  let W := width L d B
  let dot := L*(5*L*(W+2)^2)
  let select := 3*L*(2*W+2)^2
  let scale := (W+B+U+2)^2
  (dot+dot+(B+U+2)^2)+select+select+scale+scale

theorem finish_ticks (A : Fin m → Fin n → ℚ) (c : Cache m n) (T L d B K U : ℕ)
    (ha : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (hc : Within c K B) (hm : m ≤ L) (hn : n ≤ L) (hT : T ≤ U) :
    (finish A c T).ticks ≤ tailBudget L d B U := by
  let a := arrays A c T
  let u := fun i : Fin m => (a.value.rowPay[i]).1
  let l := fun j : Fin n => (a.value.colPay[j]).1
  let W := width L d B
  have wn : width n d B ≤ W := by dsimp [W,width]; gcongr
  have wm : width m d B ≤ W := by dsimp [W,width]; gcongr
  have liftpow {i j : ℕ} (h : i ≤ j) : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
  have hu (i : Fin m) : EncodedExtremaCost.Fits W (u i) := by
    have h := row_size_pow A (fun j => c.counts[j]) d B ha (fun j => abs_nat _ _ (hc.count j)) i
    exact ⟨h.2.1.trans (liftpow wn),h.2.2.trans (liftpow wn)⟩
  have hl (j : Fin n) : EncodedExtremaCost.Fits W (l j) := by
    have h := row_size_pow (fun j i => A i j) (fun i => c.numerators[i]) d B (fun j i => ha i j)
      (fun i => abs_nat _ _ (hc.numerator i)) j
    exact ⟨h.2.1.trans (liftpow wm),h.2.2.trans (liftpow wm)⟩
  let H := EncodedExtremaCost.runPos .maximum u
  let G := EncodedExtremaCost.runPos .minimum l
  have hA := arrays_ticks A c T d B K ha hc
  have hdot : a.ticks ≤ L*(5*L*(W+2)^2)+L*(5*L*(W+2)^2)+(B+U+2)^2 := hA.trans (by gcongr)
  have hH : traceCost H.trace ≤ 3*L*(2*W+2)^2 :=
    (EncodedExtremaCost.runPos_cost .maximum u W hu).trans (by gcongr)
  have hG : traceCost G.trace ≤ 3*L*(2*W+2)^2 :=
    (EncodedExtremaCost.runPos_cost .minimum l W hl).trans (by gcongr)
  have hi := (EncodedExtremaCost.runPos_fits .maximum u W hu).2
  have lo := (EncodedExtremaCost.runPos_fits .minimum l W hl).2
  have htime : T ≤ 2^U := hT.trans U.lt_two_pow_self.le
  have hrow : (a.value.rowDen).natAbs ≤ 2^(B+U) := by
    change (c.denominator*(T:ℤ)).natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (abs_nat _ _ hc.denominator) htime
  have hup : cost .mul (H.winner.2:ℤ) a.value.colDen ≤ (W+B+U+2)^2 :=
    costBound .mul _ _ (W+B+U) (hi.trans (liftpow (by omega))) (htime.trans (liftpow (by omega)))
  have hlo : cost .mul (G.winner.2:ℤ) a.value.rowDen ≤ (W+B+U+2)^2 :=
    costBound .mul _ _ (W+B+U) (lo.trans (liftpow (by omega))) (hrow.trans (liftpow (by omega)))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdot hH) hG) hup) hlo

def oraclePolynomial (L d k K : ℕ) : ℕ :=
  let U := L*K^2
  ApproximateOracleKernel.budget L d k K + tailBudget L d (polyWidth L L U K) U

theorem solve_ticks (A : Fin m → Fin n → ℚ) (N L d k : ℕ)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hd : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (hk : 6*N ≤ 2^k) (hm : m ≤ L) (hn : n ≤ L) :
    (solve A N).ticks ≤ oraclePolynomial L d k (6*N) := by
  let K := 6*N
  let T := m*K^2
  let U := L*K^2
  have hT : T ≤ U := Nat.mul_le_mul_right _ hm
  have hW := width_le_poly (K := K) hm hn hT
  have hg (i : Fin m) (j : Fin n) : 0 ≤ ApproximateLP.digits A K i j ∧ ApproximateLP.digits A K i j ≤ K := by
    rw [← ApproximateDigitCost.digits_correct]
    exact ApproximateDigitCost.read_range A K ha i j
  have hc : Within (finalCache A N) K (polyWidth L L U K) := by
    rw [finalCache_eq]
    exact within_mono (run_within _ hg T T le_rfl) hW
  have hh := ApproximateOracleKernel.run_ticks A N L d k ha hd hk hm hn
  have hu := finish_ticks A (finalCache A N) T L d _ K U hd hc hm hn hT
  have heq := ApproximateOracleKernel.run_value A N
  change (ApproximateOracleKernel.launch A N).value.1 = finalCache A N at heq
  change (ApproximateOracleKernel.run A N).ticks +
    (finish A (ApproximateOracleKernel.launch A N).value.1 (ApproximateOracleKernel.launch A N).value.2).ticks ≤ _
  rw [heq,ApproximateOracleKernel.launch_clock]
  exact Nat.add_le_add hh hu

#print axioms finish_ticks
#print axioms solve_ticks

end Feedback.ApproximateEncodedOracle

