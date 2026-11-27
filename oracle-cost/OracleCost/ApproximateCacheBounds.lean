import Feedback.ApproximateCache
import Feedback.ApproximatePrimitives

/-! Bounds for the actual integer cache at every round of the approximate
oracle. Subset sums include every partial accumulation of weights or prices. -/

namespace Feedback.ApproximateCache
open ApproximateLP Finset
variable {m n K : ℕ} [NeZero m] [NeZero n]

def weightCap (t K : ℕ) : ℕ := max 1 (t*K)
def massCap (m t K : ℕ) : ℕ := m * weightCap t K

theorem massCap_mono {t T : ℕ} (ht : t ≤ T) (m K : ℕ) : massCap m t K ≤ massCap m T K := by
  unfold massCap weightCap
  gcongr

/-- Common exponent for a horizon, in terms of the actual input widths and
the number of rounds. It includes both vector dimensions and the resolution. -/
def cacheExponent (m n T K : ℕ) : ℕ :=
  (n+1).size + (T+1).size + (K+1).size +
    ((m+1).size + (T+1).size + (K+1).size + 1) * (T+1)

structure Within (c : Cache m n) (K B : ℕ) : Prop where
  m_le : m ≤ 2^B
  n_le : n ≤ 2^B
  k_le : K ≤ 2^B
  score : ∀ i : Fin m, |c.scores[i]| ≤ (2 : ℤ)^B
  numerator : ∀ i : Fin m, |c.numerators[i]| ≤ (2 : ℤ)^B
  count : ∀ j : Fin n, |c.counts[j]| ≤ (2 : ℤ)^B
  denominator : |c.denominator| ≤ (2 : ℤ)^B

variable (g : Fin m → Fin n → ℤ) (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K)
include hg

theorem score_bound (t : ℕ) (i : Fin m) :
    |(run g t).scores[i]| ≤ (t : ℤ)*K := by
  rw [scores_eq]
  exact score_magnitude g hg t i

omit hg in
theorem count_bounds (t : ℕ) (j : Fin n) :
    0 ≤ (run g t).counts[j] ∧ (run g t).counts[j] ≤ t := by
  rw [count_eq]
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · calc
      _ ≤ ∑ _k ∈ range t, (1 : ℤ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp

theorem clip_bounds (t : ℕ) (i : Fin m) :
    0 ≤ (clip (run g t).scores)[i] ∧ (clip (run g t).scores)[i] ≤ weightCap t K := by
  have h := le_trans (le_abs_self _) (score_bound g hg t i)
  have hcap : (t : ℤ)*K ≤ weightCap t K := by
    exact_mod_cast (le_max_right 1 (t*K))
  simpa [clip] using (show 0 ≤ max (run g t).scores[i] 0 ∧
    max (run g t).scores[i] 0 ≤ weightCap t K from
    ⟨le_max_right _ _, max_le (h.trans hcap) (by positivity)⟩)

theorem weight_bounds (t : ℕ) (i : Fin m) :
    0 ≤ (weights (run g t).scores)[i] ∧ (weights (run g t).scores)[i] ≤ weightCap t K := by
  dsimp only [weights]
  split_ifs
  · have hcap : (1 : ℤ) ≤ weightCap t K := by
      exact_mod_cast (le_max_left 1 (t*K))
    simpa using And.intro (zero_le_one' ℤ) hcap
  · exact clip_bounds g hg t i

omit hg [NeZero m] in
private theorem subset_sum_bounds (s : Finset (Fin m)) (v : Fin m → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ b) :
    0 ≤ ∑ i ∈ s, v i ∧ (∑ i ∈ s, v i) ≤ (m : ℤ)*b := by
  refine ⟨sum_nonneg fun i _ => (h i).1, ?_⟩
  calc
    _ ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => (h i).1
    _ ≤ ∑ _i : Fin m, b := sum_le_sum fun i _ => (h i).2
    _ = _ := by simp

theorem clip_prefix_bounds (t : ℕ) (s : Finset (Fin m)) :
    0 ≤ ∑ i ∈ s, (clip (run g t).scores)[i] ∧
      (∑ i ∈ s, (clip (run g t).scores)[i]) ≤ massCap m t K := by
  simpa only [massCap, Nat.cast_mul] using
    subset_sum_bounds s _ _ (clip_bounds g hg t)

theorem weight_prefix_bounds (t : ℕ) (s : Finset (Fin m)) :
    0 ≤ ∑ i ∈ s, (weights (run g t).scores)[i] ∧
      (∑ i ∈ s, (weights (run g t).scores)[i]) ≤ massCap m t K := by
  simpa only [massCap, Nat.cast_mul] using
    subset_sum_bounds s _ _ (weight_bounds g hg t)

theorem amount_bounds (t : ℕ) : 0 < amount (weights (run g t).scores) ∧
    amount (weights (run g t).scores) ≤ massCap m t K := by
  exact ⟨by rw [amount_eq]; exact total_positive _, (weight_prefix_bounds g hg t univ).2⟩

theorem price_prefix_bounds (t : ℕ) (j : Fin n) (s : Finset (Fin m)) :
    0 ≤ ∑ i ∈ s, (weights (run g t).scores)[i] * g i j ∧
      (∑ i ∈ s, (weights (run g t).scores)[i] * g i j) ≤ (massCap m t K : ℤ)*K := by
  have hw := weight_bounds g hg t
  have h (i : Fin m) : 0 ≤ (weights (run g t).scores)[i] * g i j ∧
      (weights (run g t).scores)[i] * g i j ≤ (weightCap t K : ℤ)*K :=
    ⟨mul_nonneg (hw i).1 (hg i j).1, mul_le_mul (hw i).2 (hg i j).2 (hg i j).1 (by positivity)⟩
  simpa only [massCap, Nat.cast_mul, mul_assoc] using subset_sum_bounds s _ _ h

theorem price_bounds (t : ℕ) (j : Fin n) : 0 ≤ (prices g (weights (run g t).scores))[j] ∧
    (prices g (weights (run g t).scores))[j] ≤ (massCap m t K : ℤ)*K := by
  simpa [prices] using price_prefix_bounds g hg t j univ

/-- The denominator stored by the recurrence, including the zero-round cache. -/
theorem denominator_bounds (t : ℕ) : 0 < (run g t).denominator ∧
    (run g t).denominator ≤ (massCap m t K : ℤ)^t := by
  refine ⟨den_pos g t, ?_⟩
  induction t with
  | zero => simp [run, start]
  | succ t ih =>
    have ht := (amount_bounds g hg t).2
    rw [amount_eq] at ht
    have hcap : (massCap m t K : ℤ) ≤ massCap m (t+1) K := by
      exact_mod_cast massCap_mono (Nat.le_succ t) m K
    simp only [run, step_eq, update]
    calc
      _ ≤ (massCap m t K : ℤ)^t * massCap m t K :=
        mul_le_mul ih ht (total_positive _).le (by positivity)
      _ = (massCap m t K : ℤ)^(t+1) := (pow_succ ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcap _

omit hg in
/-- Each stored numerator represents the sum of t probabilities with the
stored common denominator. -/
theorem numerator_bounds (t : ℕ) (i : Fin m) : 0 ≤ (run g t).numerators[i] ∧
    (run g t).numerators[i] ≤ (t : ℤ)*(run g t).denominator := by
  have hrow (k : ℕ) := row_probabilities (state g k)
  have one (k : ℕ) : row (state g k) i ≤ 1 :=
    (single_le_sum (fun j _ => (hrow k).1 j) (mem_univ i)).trans (hrow k).2.le
  have hsum : (∑ k ∈ range t, row (state g k) i) ≤ (t : ℚ) := by
    calc
      _ ≤ ∑ _k ∈ range t, (1 : ℚ) := sum_le_sum fun k _ => one k
      _ = _ := by simp
  have hd : 0 ≤ ((run g t).denominator : ℚ) := by exact_mod_cast (den_pos g t).le
  have hn := numerators_eq g t i
  have h0 := mul_nonneg hd (sum_nonneg (s := range t) fun k _ => (hrow k).1 i)
  have h1 := mul_le_mul_of_nonneg_left hsum hd
  rw [← hn] at h0 h1
  exact ⟨by exact_mod_cast h0, by simpa [mul_comm] using (show
    (run g t).numerators[i] ≤ (run g t).denominator*(t : ℤ) by exact_mod_cast h1)⟩

omit hg in
private theorem massCap_size (m T K : ℕ) :
    (massCap m T K + 1).size ≤ (m+1).size + (T+1).size + (K+1).size + 1 := by
  have h : max 1 (T*K) ≤ (T+1)*(K+1) :=
    max_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by nlinarith)
  have h' : m * max 1 (T*K) + 1 ≤ (m+1)*(T+1)*(K+1) := by
    have hm := Nat.mul_le_mul_left m h
    nlinarith
  have hp := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.lt_size_self (m+1)).le (Nat.lt_size_self (T+1)).le)
    (Nat.lt_size_self (K+1)).le
  rw [← pow_add, ← pow_add] at hp
  apply (Nat.size_le_size (h'.trans hp)).trans
  rw [Nat.size_pow]

/-- All inputs to the next integer update have one common binary-width bound.
At a fixed resolution the width is polynomial in the dimensions and horizon. -/
theorem run_within (T t : ℕ) (ht : t ≤ T) : Within (run g t) K (cacheExponent m n T K) := by
  let q := (m+1).size + (T+1).size + (K+1).size + 1
  let B := cacheExponent m n T K
  have hB : B = (n+1).size + (T+1).size + (K+1).size + q*T + q := by
    simp [B, cacheExponent, q, Nat.mul_succ, Nat.add_assoc]
  have pq {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  have pz {a b : ℕ} (h : a ≤ b) : (2:ℤ)^a ≤ 2^b := by exact_mod_cast pq h
  have scalar (x : ℕ) : x ≤ 2^(x+1).size := (Nat.le_succ _).trans (Nat.lt_size_self _).le
  have basic (x : ℕ) (h : (x+1).size ≤ B) : x ≤ 2^B := (scalar x).trans (pq h)
  have hq : massCap m t K ≤ 2^q :=
    (massCap_mono ht m K).trans ((scalar _).trans (pq (massCap_size m T K)))
  have hD := denominator_bounds g hg t
  have hD' : (run g t).denominator ≤ (2:ℤ)^(q*T) := by
    calc
      _ ≤ (massCap m t K : ℤ)^t := hD.2
      _ ≤ ((2:ℤ)^q)^t := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) _
      _ = (2:ℤ)^(q*t) := (pow_mul ..).symm
      _ ≤ _ := pz (Nat.mul_le_mul_left q ht)
  have ts : (t : ℤ) ≤ (2:ℤ)^(T+1).size := by exact_mod_cast ht.trans (scalar T)
  have ks : (K : ℤ) ≤ (2:ℤ)^(K+1).size := by exact_mod_cast scalar K
  refine ⟨basic m (by dsimp [q] at hB; omega), basic n (by omega), basic K (by omega), ?_, ?_, ?_, ?_⟩
  · intro i
    calc
      _ ≤ (t:ℤ)*K := score_bound g hg t i
      _ ≤ (2:ℤ)^(T+1).size * (2:ℤ)^(K+1).size := mul_le_mul ts ks (by positivity) (by positivity)
      _ = (2:ℤ)^((T+1).size+(K+1).size) := (pow_add ..).symm
      _ ≤ _ := pz (show (T+1).size+(K+1).size ≤ B by omega)
  · intro i
    obtain ⟨hn₀,hn⟩ := numerator_bounds g t i
    rw [abs_of_nonneg hn₀]
    calc
      _ ≤ (t:ℤ)*(run g t).denominator := hn
      _ ≤ (2:ℤ)^(T+1).size * (2:ℤ)^(q*T) := mul_le_mul ts hD' hD.1.le (by positivity)
      _ = (2:ℤ)^((T+1).size+q*T) := (pow_add ..).symm
      _ ≤ _ := pz (show (T+1).size+q*T ≤ B by omega)
  · intro j
    obtain ⟨hc₀,hc⟩ := count_bounds g t j
    rw [abs_of_nonneg hc₀]
    exact hc.trans (ts.trans (pz (show (T+1).size ≤ B by omega)))
  · rw [abs_of_pos hD.1]
    exact hD'.trans (pz (show q*T ≤ B by omega))

end Feedback.ApproximateCache
