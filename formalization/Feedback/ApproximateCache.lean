import Feedback.ApproximateLP
import Feedback.ApproximatePrimitives
import Mathlib.Data.Rat.Floor

/-! One-pass integer execution of the additive LP oracle. The evolving
scores, column counts, average numerators and common denominator are all
materialized after each round. -/

namespace Feedback.ApproximateCache
open ApproximateLP Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

structure Cache (m n : ℕ) where
  scores : Vector ℤ m
  counts : Vector ℤ n
  numerators : Vector ℤ m
  denominator : ℤ

def start (m n : ℕ) : Cache m n :=
  ⟨Vector.replicate m 0, Vector.replicate n 0, Vector.replicate m 0, 1⟩

def clip (s : State m) : Vector ℤ m := Vector.ofFn (fun i => max s[i] 0)

def weights (s : State m) : Vector ℤ m :=
  let v := clip s
  if (∑ i : Fin m, v[i]) = 0 then Vector.replicate m 1 else v

def amount (w : Vector ℤ m) : ℤ := ∑ i : Fin m, w[i]

def prices (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) : Vector ℤ n :=
  Vector.ofFn (fun j => ∑ i : Fin m, w[i] * g i j)

private theorem int_min_nonempty (v : Vector ℤ n) :
    (univ.filter (fun j : Fin n => ∀ k : Fin n, v[j] ≤ v[k])).Nonempty := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image (fun i : Fin n => v[i]) univ_nonempty
  exact ⟨j, mem_filter.mpr ⟨mem_univ _, fun k => hj k (mem_univ _)⟩⟩

/-- Return the least index attaining the least cached column price. -/
def lowest (v : Vector ℤ n) : Fin n :=
  (univ.filter (fun j : Fin n => ∀ k : Fin n, v[j] ≤ v[k])).min' (int_min_nonempty v)

def update (g : Fin m → Fin n → ℤ) (c : Cache m n) (w : Vector ℤ m)
    (z : ℤ) (j : Fin n) (a : ℤ) : Cache m n where
  scores := Vector.ofFn (fun i => c.scores[i] + (g i j - a))
  counts := Vector.ofFn (fun k => c.counts[k] + (if k = j then 1 else 0))
  numerators := Vector.ofFn (fun i => c.numerators[i]*z + w[i]*c.denominator)
  denominator := c.denominator*z

def step (g : Fin m → Fin n → ℤ) (c : Cache m n) : Cache m n :=
  let w := weights c.scores
  let z := amount w
  let d := prices g w
  let j := lowest d
  update g c w z j (-((-d[j])/z))

def run (g : Fin m → Fin n → ℤ) : ℕ → Cache m n
  | 0 => start m n
  | t+1 => step g (run g t)

omit [NeZero m] in
theorem weight_eq (s : State m) (i : Fin m) : (weights s)[i] = weight s i := by
  have hm : (∑ k : Fin m, (clip s)[k]) = mass s := by simp [clip, mass]
  dsimp only [weights, weight]
  rw [hm]
  split <;> simp [clip]

omit [NeZero m] in
theorem amount_eq (s : State m) : amount (weights s) = total s :=
  sum_congr rfl (fun i _ => weight_eq s i)

omit [NeZero m] [NeZero n] in
theorem price_eq (g : Fin m → Fin n → ℤ) (s : State m) (j : Fin n) :
    (prices g (weights s))[j] = ∑ i : Fin m, weight s i * g i j := by
  change (Vector.ofFn (fun k => ∑ i : Fin m, (weights s)[i] * g i k))[j] = _
  rw [Fin.getElem_fin, Vector.getElem_ofFn]
  exact sum_congr rfl (fun i _ => by rw [weight_eq])

omit [NeZero m] [NeZero n] in
theorem payment_eq (g : Fin m → Fin n → ℤ) (s : State m) (j : Fin n) :
    payment g s j = ((prices g (weights s))[j] : ℚ)/(total s : ℚ) := by
  simp only [payment, row, div_mul_eq_mul_div, ← sum_div, price_eq, Int.cast_sum, Int.cast_mul]

theorem chosen_eq (g : Fin m → Fin n → ℤ) (s : State m) :
    lowest (prices g (weights s)) = best g s := by
  let v := prices g (weights s)
  have hv : ∀ j k : Fin n, v[j] ≤ v[k] ↔ payment g s j ≤ payment g s k := by
    intro j k
    rw [payment_eq, payment_eq, div_le_div_iff_of_pos_right (by exact_mod_cast total_positive s)]
    exact_mod_cast Iff.rfl
  have hset : (univ.filter (fun j : Fin n => ∀ k : Fin n, v[j] ≤ v[k])) =
      (univ.filter (fun j => ∀ k, payment g s j ≤ payment g s k)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact forall_congr' (hv j)
  have independent (a b : Finset (Fin n)) (ha : a.Nonempty) (hb : b.Nonempty)
      (he : a = b) : a.min' ha = b.min' hb := by subst b; rfl
  exact independent _ _ _ _ hset

theorem level_eq (g : Fin m → Fin n → ℤ) (s : State m) :
    -((-((prices g (weights s))[best g s]))/(amount (weights s))) = level g s := by
  rw [amount_eq, level, payment_eq]
  exact ApproximatePrimitives.eval_ceilDiv _ _ (total_positive s)

/-- Use the expensive mathematical history only in correctness proofs.
The implemented step itself works on the single preceding cache. -/
theorem step_eq (g : Fin m → Fin n → ℤ) (c : Cache m n) :
    step g c = update g c (weights c.scores) (total c.scores) (best g c.scores) (level g c.scores) := by
  dsimp only [step]
  simp only [chosen_eq]
  rw [level_eq, amount_eq]

theorem scores_eq (g : Fin m → Fin n → ℤ) (t : ℕ) :
    (run g t).scores = state g t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step_eq, update, state, next, ih]

theorem count_eq (g : Fin m → Fin n → ℤ) (t : ℕ) (j : Fin n) :
    (run g t).counts[j] = ∑ k ∈ range t, (if j = best g (state g k) then (1 : ℤ) else 0) := by
  induction t with
  | zero => simp [run, start]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    simp [run, step_eq, update, scores_eq]

theorem den_pos (g : Fin m → Fin n → ℤ) (t : ℕ) : 0 < (run g t).denominator := by
  induction t with
  | zero => norm_num [run,start]
  | succ t ih =>
    simp only [run, step_eq, update]
    exact mul_pos ih (total_positive _)

theorem numerators_eq (g : Fin m → Fin n → ℤ) (t : ℕ) (i : Fin m) :
    ((run g t).numerators[i] : ℚ) = ((run g t).denominator : ℚ) *
      (∑ k ∈ range t, row (state g k) i) := by
  induction t with
  | zero => simp [run, start]
  | succ t ih =>
    rw [sum_range_succ]
    have hnum : (run g (t+1)).numerators[i] = (run g t).numerators[i]*total (run g t).scores +
        (weights (run g t).scores)[i]*(run g t).denominator := by
      rw [run, step_eq]
      simp [update]
    have hden : (run g (t+1)).denominator = (run g t).denominator*total (run g t).scores := by
      rw [run, step_eq]
      rfl
    rw [hnum, hden, weight_eq, scores_eq, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, ih]
    have ht : (total (state g t) : ℚ) ≠ 0 := by exact_mod_cast (total_positive _).ne'
    rw [row]
    field_simp

/-- The two fractions read directly from the final cache equal the
mathematical average distributions for every horizon. -/
theorem readout_equivalent (g : Fin m → Fin n → ℤ) {T : ℕ} (ht : 0 < T) :
    (∀ i : Fin m, ((run g T).numerators[i] : ℚ) / ((run g T).denominator*T) = meanRow g T i) ∧
    (∀ j : Fin n, ((run g T).counts[j] : ℚ) / T = meanCol g T j) := by
  constructor
  · intro i
    have hd : ((run g T).denominator : ℚ) ≠ 0 := by exact_mod_cast (den_pos g T).ne'
    have hT : (T : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [numerators_eq, meanRow]
    field_simp
  · intro j
    rw [count_eq, meanCol]
    push_cast
    rfl

#print axioms step_eq
#print axioms readout_equivalent

end Feedback.ApproximateCache

