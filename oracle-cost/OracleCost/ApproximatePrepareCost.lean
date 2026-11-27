import Feedback.ApproximateRoundMeter
import OracleCost.ApproximateCacheBounds

/-! Charges for all arithmetic in the preparation phase of one cached
oracle round, including the tie-breaking comparisons in the column scan. -/

namespace Feedback.ApproximateRoundMeter
open ApproximateCache ApproximateMeter ApproximatePrimitives Finset

theorem prepare_ticks {m n : ℕ} [NeZero n] (g : Fin m → Fin n → ℤ)
    {c : Cache m n} {K B : ℕ} (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K)
    (h : Within c K B) :
    (prepare g c.scores).ticks ≤ (2*m*n+3*m+3*n+2)*(3*B+6)^2 := by
  let P : ℤ := 2^B
  let E := 3*B+4
  have one : 1 ≤ P := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have p0 : 0 ≤ P := le_trans (by decide) one
  have hm : (m : ℤ) ≤ P := by dsimp only [P]; exact_mod_cast h.m_le
  have hK : (K : ℤ) ≤ P := by dsimp only [P]; exact_mod_cast h.k_le
  have he : P^3 ≤ (2:ℤ)^E := by
    dsimp only [P,E]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have toSquare : P ≤ P^2 := by simpa only [pow_two, one_mul] using
    (mul_le_mul_of_nonneg_right one p0)
  have toEnd : P ≤ (2:ℤ)^E := by
    apply le_trans _ he
    simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1 ≤ 3))
  have clipB (i : Fin m) : 0 ≤ (clip c.scores)[i] ∧ (clip c.scores)[i] ≤ P := by
    simp only [clip, Fin.getElem_fin, Vector.getElem_ofFn]
    exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans (h.score i)) p0⟩
  have weightB (i : Fin m) : 0 ≤ (weights c.scores)[i] ∧ (weights c.scores)[i] ≤ P := by
    by_cases hz : (∑ k : Fin m, (clip c.scores)[k]) = 0
    · simp only [weights, hz, if_true]
      simpa only [Fin.getElem_fin, Vector.getElem_replicate] using
        And.intro (by decide : (0 : ℤ) ≤ 1) one
    · simpa only [weights, hz, if_false] using clipB i
  have digit (i : Fin m) (j : Fin n) : g i j ≤ P := (hg i j).2.trans hK
  have total (f : Fin m → ℤ) (hf : ∀ i, f i ≤ P^2) :
      (∑ i, f i) ≤ (2:ℤ)^E := by
    calc
      _ ≤ ∑ _i : Fin m, P^2 := sum_le_sum (fun i _ => hf i)
      _ = (m:ℤ)*P^2 := by simp
      _ ≤ P*P^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = P^3 := by ring
      _ ≤ _ := he
  have massAbs (v : Vector ℤ m) (hv : ∀ i : Fin m, 0 ≤ v[i] ∧ v[i] ≤ P) :
      |amount v| ≤ (2:ℤ)^E := by
    unfold amount
    rw [abs_of_nonneg (sum_nonneg (fun i _ => (hv i).1))]
    exact total _ (fun i => (hv i).2.trans toSquare)
  have zclip := massAbs _ clipB
  have zweight := massAbs _ weightB
  have priceNonneg (j : Fin n) : 0 ≤ ∑ i : Fin m, (weights c.scores)[i]*g i j :=
    sum_nonneg (fun i _ => mul_nonneg (weightB i).1 (hg i j).1)
  have priceB (j : Fin n) : (∑ i : Fin m, (weights c.scores)[i]*g i j) ≤ (2:ℤ)^E := by
    apply total
    intro i
    simpa only [pow_two] using
      (mul_le_mul (weightB i).2 (digit i j) (hg i j).1 p0)
  have priceAbs (j : Fin n) : |(prices g (weights c.scores))[j]| ≤ (2:ℤ)^E := by
    simp only [prices, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    change |∑ i : Fin m, (weights c.scores)[i]*g i j| ≤ _
    rw [abs_of_nonneg (priceNonneg j)]
    exact priceB j
  have zeroB : |(0:ℤ)| ≤ (2:ℤ)^E := by rw [abs_zero]; positivity
  have hc : (clips c.scores).ticks ≤ m*(E+2)^2 :=
    vector_ticks_le _ _ (fun i => costBound_of_abs .maximum _ _ E ((h.score i).trans toEnd) zeroB)
  have hcs := sum_ticks (clip c.scores) E (fun i => (clipB i).1)
    ((le_abs_self _).trans zclip)
  have hce := costBound_of_abs .eq _ _ E zclip zeroB
  have hw : (chooseWeights c.scores).ticks ≤ m*(E+2)^2+m*(E+2)^2+(E+2)^2 := by
    simp only [chooseWeights, clips_value, sum_eq_amount]
    exact Nat.add_le_add (Nat.add_le_add hc hcs) hce
  have hz := sum_ticks (weights c.scores) E (fun i => (weightB i).1)
    ((le_abs_self _).trans zweight)
  have hd := dots_ticks g (weights c.scores) E (fun i j => (hg i j).1)
    (fun i => (weightB i).1)
    (fun i j => by rw [abs_of_nonneg (hg i j).1]; exact (digit i j).trans toEnd)
    (fun i => by rw [abs_of_nonneg (weightB i).1]; exact (weightB i).2.trans toEnd)
    priceB
  let d := prices g (weights c.scores)
  have hscan := ApproximateMinCost.ticks_bound d E (fun j => by
    have hb := priceAbs j
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb) (h.n_le.trans (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)))
  have hdiv := costBound_of_abs .ceilDiv _ _ E (priceAbs (ApproximateMinCost.run d).1) zweight
  simp only [prepare, weights_value, dots_eq_prices, sum_eq_amount]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw hz) hd) hscan)
    hdiv).trans_eq (by dsimp only [E]; ring)

#print axioms prepare_ticks

end Feedback.ApproximateRoundMeter
