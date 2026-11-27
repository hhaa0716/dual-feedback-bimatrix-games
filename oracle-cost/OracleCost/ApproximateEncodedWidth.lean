import OracleCost.ApproximateEncodedOracle

/-! Binary widths of the unreduced strategies actually returned by the
charged oracle. Each player has one positive denominator for its vector. -/

namespace Feedback.ApproximateEncodedOracle
open ApproximateCache ApproximateRoundMeter

variable {m n : ℕ}

structure StrategyWidth (z : Output m n) (b d : ℕ) : Prop where
  row_num : ∀ i : Fin m, (z.rowNumerators[i]).natAbs ≤ 2^b
  col_num : ∀ j : Fin n, (z.colNumerators[j]).natAbs ≤ 2^b
  row_den_pos : 0 < z.rowDen
  col_den_pos : 0 < z.colDen
  row_den : z.rowDen.natAbs ≤ 2^d
  col_den : z.colDen.natAbs ≤ 2^d

private theorem abs_bound (a : ℤ) (b : ℕ) (h : |a| ≤ (2:ℤ)^b) : a.natAbs ≤ 2^b := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

variable [NeZero m] [NeZero n]

theorem strategy_width (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    let K := 6*N
    let T := m*K^2
    let B := cacheExponent m n T K
    StrategyWidth (solve A N).value B (B+T) := by
  let K := 6*N
  let T := m*K^2
  let B := cacheExponent m n T K
  let g := ApproximateLP.digits A K
  have ht : 0 < T := by have hm := NeZero.pos m; dsimp [T,K]; positivity
  have hg (i : Fin m) (j : Fin n) : 0 ≤ g i j ∧ g i j ≤ K := by
    simpa only [ApproximateDigitCost.digits_correct, g] using ApproximateDigitCost.read_range A K hA i j
  have hc : Within (run g T) K B := run_within g hg T T le_rfl
  have hd := abs_bound _ B hc.denominator
  have hdpos := den_pos g T
  have htz : (0:ℤ) < T := by exact_mod_cast ht
  have hrow : ((run g T).denominator * (T : ℤ)).natAbs ≤ 2^(B+T) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul hd T.lt_two_pow_self.le
  have hcol : T ≤ 2^(B+T) :=
    T.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left T B))
  dsimp only
  rw [solve_value, finalCache_eq]
  change StrategyWidth (finish A (run g T) T).value B (B+T)
  exact ⟨fun i => abs_bound _ B (hc.numerator i), fun j => abs_bound _ B (hc.count j),
    mul_pos hdpos htz, htz, hrow, hcol⟩

/-- A single explicit polynomial exponent for each output width, uniform
over all listed dimensions at most L for a fixed oracle resolution N. -/
theorem strategy_width_polynomial (A : Fin m → Fin n → ℚ) (N L : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (hm : m ≤ L) (hn : n ≤ L) :
    let K := 6*N
    let U := L*K^2
    let W := polyWidth L L U K
    StrategyWidth (solve A N).value W (W+U) := by
  let K := 6*N
  let T := m*K^2
  let U := L*K^2
  have hT : T ≤ U := Nat.mul_le_mul_right _ hm
  have hB := width_le_poly (K := K) hm hn hT
  have h := strategy_width A N hN hA
  have hnum := Nat.pow_le_pow_right (n := 2) (by decide) hB
  have hden := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add hB hT)
  exact ⟨fun i => (h.row_num i).trans hnum, fun j => (h.col_num j).trans hnum,
    h.row_den_pos, h.col_den_pos, h.row_den.trans hden, h.col_den.trans hden⟩

#print axioms strategy_width
#print axioms strategy_width_polynomial

/-- The four returned endpoint integers. Their numerators are the winners
of the actual extrema scans and their denominators contain the corresponding
strategy normalization. -/
theorem payoff_width_polynomial (A : Fin m → Fin n → ℚ) (N L d : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hd : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (hm : m ≤ L) (hn : n ≤ L) :
    let K := 6*N
    let U := L*K^2
    let B := polyWidth L L U K
    let W := EncodedReadout.width L d B
    let z := (solve A N).value
    z.lower.1.natAbs ≤ 2^W ∧ z.upper.1.natAbs ≤ 2^W ∧
      z.lower.2.natAbs ≤ 2^(W+B+U) ∧ z.upper.2.natAbs ≤ 2^(W+U) := by
  let K := 6*N
  let T := m*K^2
  let U := L*K^2
  let B := polyWidth L L U K
  let W := EncodedReadout.width L d B
  let c := finalCache A N
  let a := ApproximateReadback.arrays A c T
  let u := fun i : Fin m => (a.value.rowPay[i]).1
  let l := fun j : Fin n => (a.value.colPay[j]).1
  have hs := strategy_width_polynomial A N L hN hA hm hn
  dsimp only at hs ⊢
  rw [solve_value] at hs ⊢
  have widen {i j : ℕ} (h : i ≤ j) : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
  have w₁ : EncodedReadout.width n d B ≤ W := by dsimp [W, EncodedReadout.width]; gcongr
  have w₂ : EncodedReadout.width m d B ≤ W := by dsimp [W, EncodedReadout.width]; gcongr
  have hu (i : Fin m) : EncodedExtremaCost.Fits W (u i) := by
    have h := ApproximateReadback.row_size_pow A (fun j => c.counts[j]) d B hd hs.col_num i
    exact ⟨h.2.1.trans (widen w₁),h.2.2.trans (widen w₁)⟩
  have hl (j : Fin n) : EncodedExtremaCost.Fits W (l j) := by
    have h := ApproximateReadback.row_size_pow (fun j i => A i j) (fun i => c.numerators[i])
      d B (fun j i => hd i j) hs.row_num j
    exact ⟨h.2.1.trans (widen w₂),h.2.2.trans (widen w₂)⟩
  have hi := EncodedExtremaCost.runPos_fits .maximum u W hu
  have lo := EncodedExtremaCost.runPos_fits .minimum l W hl
  have hrow : a.value.rowDen.natAbs ≤ 2^(B+U) := hs.row_den
  have hcol : a.value.colDen.natAbs ≤ 2^U := (Nat.mul_le_mul_right _ hm).trans U.lt_two_pow_self.le
  refine ⟨lo.1,hi.1,?_,?_⟩
  · change (((EncodedExtremaCost.runPos .minimum l).winner.2 : ℤ)*a.value.rowDen).natAbs ≤ _
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_assoc, pow_add]
    exact Nat.mul_le_mul lo.2 hrow
  · change (((EncodedExtremaCost.runPos .maximum u).winner.2 : ℤ)*a.value.colDen).natAbs ≤ _
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul hi.2 hcol

#print axioms payoff_width_polynomial

end Feedback.ApproximateEncodedOracle
