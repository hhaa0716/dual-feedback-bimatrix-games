import Feedback.ApproximateRoundMeter
import OracleCost.ApproximateCacheBounds

/-! Cost of the concrete score, cumulative numerator, histogram and
denominator updates after a minimizing column has been selected. -/
namespace Feedback.ApproximateRoundMeter
open ApproximatePrimitives ApproximateMeter ApproximateCache ApproximateLP
open Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem store_ticks (g : Fin m → Fin n → ℤ) {c : Cache m n} {K B : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (h : Within c K B) :
    (store g c (prepare g c.scores).value).ticks ≤ (5*m+2*n+1)*(3*B+6)^2 := by
  let Q : ℤ := 2^B
  let unit := (3*B+6)^2
  let w := weights c.scores
  let z := total c.scores
  let a := level g c.scores
  let j := best g c.scores
  have hq : 1 ≤ Q := one_le_pow₀ (by norm_num) (n := B)
  have hq0 : 0 ≤ Q := zero_le_one.trans hq
  have h12 : Q ≤ Q^2 := by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have h23 : Q^2 ≤ Q^3 := by nlinarith only [mul_nonneg (sq_nonneg Q) (sub_nonneg.mpr hq)]
  have h13 := h12.trans h23
  have hQbig : Q^3 ≤ (2 : ℤ)^(3*B+4) := by
    dsimp [Q]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have charge (o : Op) (u v : ℤ) (hu : |u| ≤ Q^3) (hv : |v| ≤ Q^3) :
      cost o u v ≤ unit := by
    exact costBound_of_abs o u v (3*B+4) (hu.trans hQbig) (hv.trans hQbig)
  have hk : (K : ℤ) ≤ Q := by dsimp [Q]; exact_mod_cast h.k_le
  have hm : (m : ℤ) ≤ Q := by dsimp [Q]; exact_mod_cast h.m_le
  have hn : (n : ℤ) ≤ Q := by dsimp [Q]; exact_mod_cast h.n_le
  have hw (i : Fin m) : 0 ≤ w[i] ∧ w[i] ≤ Q := by
    change 0 ≤ (weights c.scores)[i] ∧ (weights c.scores)[i] ≤ Q
    rw [weight_eq]
    unfold weight
    split
    · exact ⟨zero_le_one, hq⟩
    · exact ⟨le_max_right _ _,max_le ((le_abs_self _).trans (h.score i)) hq0⟩
  have hwabs (i : Fin m) : |w[i]| ≤ Q := by rw [abs_of_nonneg (hw i).1]; exact (hw i).2
  have hz : |z| ≤ Q^2 := by
    rw [abs_of_pos (total_positive c.scores)]
    calc
      z = ∑ i : Fin m, w[i] := (amount_eq c.scores).symm
      _ ≤ ∑ _i : Fin m, Q := sum_le_sum (fun i _ => (hw i).2)
      _ ≤ Q^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hm hq0
  have hgq (i) : |g i j| ≤ Q := by rw [abs_of_nonneg (hg i j).1]; exact (hg i j).2.trans hk
  have ha := level_in_range g hg c.scores
  have habs : |a| ≤ Q := by rw [abs_of_nonneg ha.1]; exact ha.2.trans hk
  have hsub (i) : |g i j - a| ≤ Q := by
    apply abs_le.mpr
    have hi := hg i j
    dsimp [a]
    constructor <;> omega
  have hcscore (i : Fin m) : (scoreCell c.scores[i] (g i j) a).ticks ≤ 2*unit := by
    have hs := charge .sub (g i j) a ((hgq i).trans h13) (habs.trans h13)
    have hu := charge .add c.scores[i] (g i j-a) ((h.score i).trans h13) ((hsub i).trans h13)
    change cost .sub (g i j) a + cost .add c.scores[i] (g i j-a) ≤ _
    omega
  have hcnum (i : Fin m) : (numeratorCell c.numerators[i] w[i] z c.denominator).ticks ≤ 3*unit := by
    have hc := charge .mul c.numerators[i] z ((h.numerator i).trans h13) (hz.trans h23)
    have hd := charge .mul w[i] c.denominator ((hwabs i).trans h13) (h.denominator.trans h13)
    have h1 : |c.numerators[i]*z| ≤ Q^3 := by
      rw [abs_mul]
      calc
        _ ≤ Q*Q^2 := mul_le_mul (h.numerator i) hz (abs_nonneg _) hq0
        _ = _ := by ring
    have h2 : |w[i]*c.denominator| ≤ Q^3 := by
      rw [abs_mul]
      exact (mul_le_mul (hwabs i) h.denominator (abs_nonneg _) hq0).trans (by simpa [sq] using h23)
    have he := charge .add (c.numerators[i]*z) (w[i]*c.denominator) h1 h2
    change cost .mul c.numerators[i] z + cost .mul w[i] c.denominator +
      cost .add (c.numerators[i]*z) (w[i]*c.denominator) ≤ _
    omega
  have hidx (k : Fin n) : |(k.val : ℤ)| ≤ Q := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact (show (k.val : ℤ) ≤ (n : ℤ) by exact_mod_cast k.isLt.le).trans hn
  have hcc (k : Fin n) : (countCell c.counts[k] k.val j.val).ticks ≤ 2*unit := by
    have h1 := charge .eq k.val j.val ((hidx k).trans h13) ((hidx j).trans h13)
    have hf : |eval .eq (k.val : ℤ) j.val| ≤ Q^3 := by
      change |if (k.val : ℤ) = (j.val : ℤ) then 1 else 0| ≤ Q^3
      split <;> first | simpa using hq.trans h13 | simpa using hq0.trans h13
    have h2 := charge .add c.counts[k] _ ((h.count k).trans h13) hf
    change cost .eq k.val j.val + cost .add c.counts[k] (eval .eq k.val j.val) ≤ _
    omega
  have hd := charge .mul c.denominator z (h.denominator.trans h13) (hz.trans h23)
  have hS := vector_ticks_le _ _ hcscore
  have hN := vector_ticks_le _ _ hcnum
  have hC := vector_ticks_le _ _ hcc
  rw [prepare_value]
  change _ + _ + _ + cost .mul c.denominator z ≤ (5*m+2*n+1)*unit
  calc
    _ ≤ m*(2*unit) + m*(3*unit) + n*(2*unit) + unit :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS hN) hC) hd
    _ = _ := by ring

#print axioms store_ticks

end Feedback.ApproximateRoundMeter

