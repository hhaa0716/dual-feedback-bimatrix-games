import Mathlib.Tactic

/-! A separate additive matrix-game oracle. Its steps use bounded integer
regret scores. A pure minimizing column is selected before each update;
the positive scores determine the row distribution. -/

namespace Feedback.ApproximateLP
open Finset
variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev State (m : ℕ) := Vector ℤ m

def mass (s : State m) : ℤ := ∑ i : Fin m, max s[i] 0
def weight (s : State m) (i : Fin m) : ℤ := if mass s = 0 then 1 else max s[i] 0
def total (s : State m) : ℤ := ∑ i, weight s i
def row (s : State m) (i : Fin m) : ℚ := (weight s i : ℚ) / (total s : ℚ)
def payment (g : Fin m → Fin n → ℤ) (s : State m) (j : Fin n) : ℚ :=
  ∑ i, row s i * (g i j : ℚ)

private theorem minimizing_nonempty (f : Fin n → ℚ) :
    (univ.filter (fun j => ∀ k, f j ≤ f k)).Nonempty := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨j, mem_filter.mpr ⟨mem_univ _, fun k => hj k (mem_univ _)⟩⟩

def best (g : Fin m → Fin n → ℤ) (s : State m) : Fin n :=
  (univ.filter (fun j => ∀ k, payment g s j ≤ payment g s k)).min'
    (minimizing_nonempty (payment g s))

omit [NeZero m] in
theorem best_le (g : Fin m → Fin n → ℤ) (s : State m) (j : Fin n) :
    payment g s (best g s) ≤ payment g s j :=
  (mem_filter.mp (min'_mem _ (minimizing_nonempty (payment g s)))).2 j

def level (g : Fin m → Fin n → ℤ) (s : State m) : ℤ := ⌈payment g s (best g s)⌉

def next (g : Fin m → Fin n → ℤ) (s : State m) : State m :=
  let j := best g s
  let a := level g s
  Vector.ofFn (fun i => s[i] + (g i j - a))

def state (g : Fin m → Fin n → ℤ) : ℕ → State m
  | 0 => Vector.replicate m 0
  | t+1 => next g (state g t)

omit [NeZero m] in
private theorem mass_nonneg (s : State m) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => le_max_right _ _

private theorem total_pos (s : State m) : 0 < total s := by
  by_cases h : mass s = 0
  · simp [total, weight, h, NeZero.pos m]
  · simp only [total, weight, h, if_false]
    exact lt_of_le_of_ne (mass_nonneg s) (Ne.symm h)

private theorem row_nonneg (s : State m) (i : Fin m) : 0 ≤ row s i := by
  have hw : 0 ≤ weight s i := by unfold weight; split <;> simp
  exact div_nonneg (by exact_mod_cast hw) (by exact_mod_cast (total_pos s).le)

private theorem row_sum (s : State m) : ∑ i, row s i = 1 := by
  simp only [row, ← sum_div]
  rw [← Int.cast_sum, ← total, div_self (by exact_mod_cast (total_pos s).ne')]

private theorem level_bounds (g : Fin m → Fin n → ℤ) {K : ℕ}
    (h : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (s : State m) :
    0 ≤ level g s ∧ level g s ≤ K := by
  let j := best g s
  have hl : 0 ≤ payment g s j :=
    sum_nonneg fun i _ => mul_nonneg (row_nonneg s i) (by exact_mod_cast (h i j).1)
  have hu : payment g s j ≤ (K : ℚ) := by
    calc
      _ ≤ ∑ i, row s i * (K : ℚ) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast (h i j).2) (row_nonneg s i)
      _ = _ := by rw [← sum_mul, row_sum, one_mul]
  exact ⟨Int.ceil_nonneg hl, Int.ceil_le.mpr (by exact_mod_cast hu)⟩

private theorem cancellation (g : Fin m → Fin n → ℤ) (s : State m) :
    ∑ i : Fin m, max s[i] 0 * (g i (best g s) - level g s) ≤ 0 := by
  by_cases hm : mass s = 0
  · have hz (i : Fin m) : max s[i] 0 = 0 :=
      le_antisymm ((single_le_sum (f := fun i : Fin m => max s[i] 0)
        (fun _ _ => le_max_right _ _) (mem_univ i)).trans hm.le) (le_max_right _ _)
    simp only [hz, zero_mul, sum_const_zero, le_refl]
  · have hh := Int.le_ceil (payment g s (best g s))
    change (∑ i, ((weight s i : ℚ)/(total s : ℚ)) * (g i (best g s) : ℚ)) ≤ (level g s : ℚ) at hh
    simp_rw [div_mul_eq_mul_div, ← sum_div] at hh
    have hp : (0 : ℚ) < total s := by exact_mod_cast total_pos s
    have hq := (div_le_iff₀ hp).mp hh
    have hz : ∑ i, weight s i * g i (best g s) ≤ level g s * total s := by exact_mod_cast hq
    simp only [total, weight, hm, if_false] at hz
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos]
    simpa only [mul_comm] using hz

def potential (s : State m) : ℤ := ∑ i : Fin m, (max s[i] 0)^2

private theorem bump (x y : ℤ) :
    (max (x+y) 0)^2 ≤ (max x 0)^2 + 2 * max x 0 * y + y^2 := by
  have h : max (x+y) 0 ≤ |max x 0 + y| := max_le
    ((add_le_add (le_max_left x 0) (le_refl y)).trans (le_abs_self _)) (abs_nonneg _)
  calc
    _ ≤ |max x 0 + y|^2 := by gcongr
    _ = _ := by rw [sq_abs]; ring

private theorem square_step (g : Fin m → Fin n → ℤ) {K : ℕ}
    (h : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (s : State m) :
    potential (next g s) ≤ potential s + (m : ℤ)*K^2 := by
  let z (i : Fin m) := g i (best g s) - level g s
  have hL := level_bounds g h s
  have hz (i : Fin m) : (z i)^2 ≤ (K : ℤ)^2 := by
    have hs := h i (best g s)
    apply sq_le_sq' <;> dsimp [z] <;> omega
  calc
    _ ≤ ∑ i : Fin m, ((max s[i] 0)^2 + 2*(max s[i] 0*z i) + (K : ℤ)^2) := by
      apply sum_le_sum
      intro i _
      change (max ((next g s)[i]) 0)^2 ≤ _
      have hn : (next g s)[i] = s[i] + z i := by simp [next, z]
      rw [hn]
      have := bump s[i] (z i)
      nlinarith only [this, hz i]
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, potential]
      have H : (∑ i, max s[i] 0 * z i) ≤ 0 := cancellation g s
      linarith

private theorem square_time (g : Fin m → Fin n → ℤ) {K : ℕ}
    (h : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (T : ℕ) :
    potential (state g T) ≤ (T : ℤ)*m*K^2 := by
  induction T with
  | zero => simp [state, potential]
  | succ t ih =>
    have H := square_step g h (state g t)
    change potential (next g (state g t)) ≤ _
    push_cast
    linarith

omit [NeZero m] in
private theorem score_ledger (g : Fin m → Fin n → ℤ) (T : ℕ) (i : Fin m) :
    (state g T)[i] = ∑ t ∈ range T, (g i (best g (state g t)) - level g (state g t)) := by
  induction T with
  | zero => simp [state]
  | succ t ih => rw [sum_range_succ, ← ih]; simp [state, next]

omit [NeZero m] in
private theorem score_from_square (s : State m) (i : Fin m) (T : ℕ)
    (h : potential s ≤ (T : ℤ)^2) : s[i] ≤ (T : ℤ) := by
  have H : (max s[i] 0)^2 ≤ potential s :=
    single_le_sum (f := fun k : Fin m => (max s[k] 0)^2)
      (fun k _ => sq_nonneg (max s[k] 0)) (mem_univ i)
  exact (le_max_left s[i] 0).trans ((sq_le_sq₀ (le_max_right s[i] 0) (by positivity)).mp (H.trans h))

private theorem ledger_gap (T : ℕ) (a z : ℕ → ℤ) (p : ℕ → ℚ)
    (h : ∑ t ∈ range T, (z t - a t) ≤ T)
    (hp : ∀ t, (a t : ℚ) ≤ p t + 1) :
    (∑ t ∈ range T, (z t : ℚ)) - (∑ t ∈ range T, p t) ≤ 2*(T : ℚ) := by
  rw [sum_sub_distrib] at h
  have hq : (∑ t ∈ range T, (z t : ℚ)) - (∑ t ∈ range T, (a t : ℚ)) ≤ (T : ℚ) := by
    exact_mod_cast h
  have hb := sum_le_sum (s := range T) (fun t _ => hp t)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hb
  linarith

/-- For every row and every comparison column, the unnormalized duality gap
of the integer table is at most two units per step. The concrete horizon
is linear in the row count for any fixed resolution K. -/
theorem digit_gap (g : Fin m → Fin n → ℤ) {K T : ℕ}
    (h : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (hT : T = m*K^2) (i : Fin m) (j : Fin n) :
    (∑ t ∈ range T, (g i (best g (state g t)) : ℚ)) -
      (∑ t ∈ range T, payment g (state g t) j) ≤ 2*(T : ℚ) := by
  apply ledger_gap T (fun t => level g (state g t)) (fun t => g i (best g (state g t)))
      (fun t => payment g (state g t) j)
  · rw [← score_ledger g T i]
    apply score_from_square
    have HT : (T : ℤ) = (m : ℤ)*K^2 := by exact_mod_cast hT
    have H := square_time g h T
    rwa [mul_assoc, ← HT, ← sq] at H
  · intro t
    let s := state g t
    have H := (Int.ceil_lt_add_one (payment g s (best g s))).le
    exact H.trans (add_le_add (best_le g s j) (le_refl (1 : ℚ)))

#print axioms digit_gap

def meanRow (g : Fin m → Fin n → ℤ) (T : ℕ) (i : Fin m) : ℚ :=
  (∑ t ∈ range T, row (state g t) i) / T

def meanCol (g : Fin m → Fin n → ℤ) (T : ℕ) (j : Fin n) : ℚ :=
  (∑ t ∈ range T, if j = best g (state g t) then (1 : ℚ) else 0) / T

theorem average_mixes (g : Fin m → Fin n → ℤ) {T : ℕ} (hT : 0 < T) :
    (∀ i, 0 ≤ meanRow g T i) ∧ (∑ i, meanRow g T i) = 1 ∧
    (∀ j, 0 ≤ meanCol g T j) ∧ (∑ j, meanCol g T j) = 1 := by
  have ht : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨fun i => div_nonneg (sum_nonneg fun _ _ => row_nonneg _ _) (by positivity), ?_,
    fun j => div_nonneg (sum_nonneg fun t _ => by split <;> norm_num) (by positivity), ?_⟩
  · simp only [meanRow, ← sum_div]
    rw [sum_comm]
    simp [row_sum, ht]
  · simp only [meanCol, ← sum_div]
    rw [sum_comm]
    simp [ht]

def digits (A : Fin m → Fin n → ℚ) (K : ℕ) (i : Fin m) (j : Fin n) : ℤ :=
  ⌊((K : ℚ)/2) * (A i j + 1)⌋

omit [NeZero m] in
private theorem read_row (g : Fin m → Fin n → ℤ) (T : ℕ) (f : Fin m → ℚ) :
    (∑ i, meanRow g T i * f i) =
      (∑ t ∈ range T, ∑ i, row (state g t) i * f i) / T := by
  simp only [meanRow, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]

omit [NeZero m] in
private theorem read_col (g : Fin m → Fin n → ℤ) (T : ℕ) (f : Fin n → ℚ) :
    (∑ j, f j * meanCol g T j) = (∑ t ∈ range T, f (best g (state g t))) / T := by
  simp only [meanCol, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp [mul_ite]

/-- The rational oracle returns both strategies on the original matrix.
Its full saddle gap is at most 1/N, using m*(6N)^2 integer updates. -/
theorem approximation (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    let K := 6*N
    let T := m*K^2
    let g := digits A K
    ∀ i j, (∑ l, A i l * meanCol g T l) - (∑ k, meanRow g T k * A k j) ≤ 1/(N : ℚ) := by
  let K := 6*N
  let T := m*K^2
  let g := digits A K
  let c := (K : ℚ)/2
  change ∀ i j, (∑ l, A i l * meanCol g T l) - (∑ k, meanRow g T k * A k j) ≤ 1/(N : ℚ)
  have hm : 0 < m := NeZero.pos m
  have ht : (0 : ℚ) < T := by dsimp [T, K]; positivity
  have cn : c = 3*(N : ℚ) := by simp [c, K]; ring
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have lo (i j) : (g i j : ℚ) ≤ c*(A i j+1) := Int.floor_le _
  have hi (i j) : c*(A i j+1) ≤ (g i j : ℚ)+1 := (Int.lt_floor_add_one _).le
  have hg (i j) : 0 ≤ g i j ∧ g i j ≤ K := by
    apply And.intro
    · exact Int.floor_nonneg.mpr (mul_nonneg hc (by linarith [(hA i j).1]))
    · have hh := (lo i j).trans (mul_le_mul_of_nonneg_left (by linarith [(hA i j).2] :
          A i j+1 ≤ 2) hc)
      have hk : c*2 = (K : ℚ) := by dsimp [c]; ring
      rw [hk] at hh
      exact_mod_cast hh
  intro i j
  have hu := sum_le_sum (s := range T) (fun t _ => hi i (best g (state g t)))
  have lh (t : ℕ) : payment g (state g t) j ≤ c*((∑ k, row (state g t) k*A k j)+1) := by
    calc
      _ ≤ ∑ k, row (state g t) k * (c*(A k j+1)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lo k j) (row_nonneg _ _)
      _ = _ := by
        simp_rw [show ∀ k, row (state g t) k * (c*(A k j+1)) =
            c*(row (state g t) k * A k j) + c*row (state g t) k by intro k; ring]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, row_sum]
        ring
  have hl := sum_le_sum (s := range T) (fun t _ => lh t)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hu hl
  have hd := digit_gap g hg (T := T) rfl i j
  rw [read_col g T (A i), read_row g T (fun k => A k j), ← sub_div]
  apply (div_le_div_iff₀ ht (show 0 < (N : ℚ) by positivity)).mpr
  rw [cn] at hu hl
  nlinarith only [hu, hl, hd]

/-- Every running integer score has a binary representation of size bounded
by the bit size of the product of the resolution and elapsed rounds. -/
theorem score_magnitude (g : Fin m → Fin n → ℤ) {K : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (t : ℕ) (i : Fin m) :
    |(state g t)[i]| ≤ (t : ℤ)*K := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    have hL := level_bounds g hg (state g t)
    have hE := hg i (best g (state g t))
    have hD : |g i (best g (state g t)) - level g (state g t)| ≤ (K : ℤ) :=
      abs_le.mpr ⟨by omega, by omega⟩
    have hn : (state g (t+1))[i] = (state g t)[i] +
        (g i (best g (state g t)) - level g (state g t)) := by simp [state, next]
    rw [hn, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add ih hD)

#print axioms approximation
#print axioms score_magnitude

/-- The row readout admits one positive integer denominator for the whole
vector. In binary its length is bounded by log T + T log(m(1+TK)) + O(1). -/
theorem meanRow_encoding (g : Fin m → Fin n → ℤ) {K T : ℕ} (ht : 0 < T)
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) :
    ∃ D : ℤ, 0 < D ∧ D ≤ (T : ℤ)*((m : ℤ)*(1+T*K))^T ∧ ∀ i,
      ∃ z : ℤ, 0 ≤ z ∧ z ≤ D ∧ (D : ℚ)*meanRow g T i = (z : ℚ) := by
  let H : ℤ := m*(1+(T : ℤ)*K)
  let Q : ℤ := ∏ t : Fin T, total (state g t)
  have hp : 0 < Q := prod_pos fun t _ => total_pos (state g t)
  have hh (t : Fin T) : total (state g t) ≤ H := by
    have hw (i : Fin m) : weight (state g t) i ≤ 1+(T : ℤ)*K := by
      have h := score_magnitude g hg t.val i
      have h' : (t.val : ℤ)*K ≤ (T : ℤ)*K :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast t.isLt.le) (by positivity)
      unfold weight
      split
      · exact le_add_of_nonneg_right (by positivity)
      · apply max_le
        · linarith [(le_abs_self (state g t.val)[i]).trans h]
        · positivity
    have hv := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hw i)
    simpa only [total, H, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hv
  have hQ : Q ≤ H^T := by
    calc
      Q ≤ ∏ _t : Fin T, H := prod_le_prod (fun _ _ => (total_pos _).le) (fun t _ => hh t)
      _ = _ := by simp
  choose e he using fun t : Fin T => (dvd_prod_of_mem (fun j : Fin T => total (state g j))
    (mem_univ t) : total (state g t) ∣ Q)
  change ∀ t : Fin T, Q = total (state g t) * e t at he
  have hT : (0 : ℤ) < T := by exact_mod_cast ht
  have hTQ : (0 : ℚ) < T := by exact_mod_cast ht
  refine ⟨(T : ℤ)*Q, mul_pos hT hp, mul_le_mul_of_nonneg_left hQ hT.le, fun i => ?_⟩
  let z : ℤ := ∑ t : Fin T, weight (state g t) i * e t
  have heq : (((T : ℤ) * Q : ℤ) : ℚ)*meanRow g T i = (z : ℚ) := by
    rw [meanRow, ← Fin.sum_univ_eq_sum_range]
    push_cast
    have hm : (Q : ℚ) * ∑ t : Fin T, row (state g t) i = (z : ℚ) := by
      unfold z
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      have hz : (total (state g t) : ℚ) ≠ 0 := by exact_mod_cast (total_pos _).ne'
      rw [he t]
      simp only [Int.cast_mul, row]
      field_simp
    calc
      _ = (Q : ℚ) * ∑ t : Fin T, row (state g t) i := by field_simp
      _ = (z : ℚ) := hm
  obtain ⟨hr, hs, _, _⟩ := average_mixes g ht
  have hr1 : meanRow g T i ≤ 1 :=
    (single_le_sum (fun j _ => hr j) (mem_univ i)).trans hs.le
  have hD : (0 : ℚ) < (((T : ℤ)*Q : ℤ) : ℚ) := by exact_mod_cast mul_pos hT hp
  refine ⟨z, ?_, ?_, heq⟩
  · exact_mod_cast (heq ▸ mul_nonneg hD.le (hr i))
  · have h := mul_le_mul_of_nonneg_left hr1 hD.le
    rw [heq, mul_one] at h
    exact_mod_cast h

#print axioms meanRow_encoding

/-- Simultaneous rational primal and dual bounds on the original matrix. -/
structure Certificate {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) (ε : ℚ) where
  x : ι → ℚ
  y : κ → ℚ
  x_nonneg : ∀ i, 0 ≤ x i
  x_sum : ∑ i, x i = 1
  y_nonneg : ∀ j, 0 ≤ y j
  y_sum : ∑ j, y j = 1
  lower : ℚ
  upper : ℚ
  primal : ∀ i, ∑ j, A i j * y j ≤ upper
  dual : ∀ j, lower ≤ ∑ i, x i * A i j
  gap : upper - lower ≤ ε

/-- Take the exact maxima and minima in the original rational table.
An algorithm can compare the reported upper bound to its exit threshold. -/
def solve (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : Certificate A (1/(N : ℚ)) := by
  let K := 6*N
  let T := m*K^2
  let g := digits A K
  let x := meanRow g T
  let y := meanCol g T
  let r := fun i => ∑ j, A i j * y j
  let c := fun j => ∑ i, x i * A i j
  have hm : 0 < m := NeZero.pos m
  have ht : 0 < T := by dsimp [T, K]; positivity
  obtain ⟨hx, sx, hy, sy⟩ := average_mixes g ht
  refine ⟨x, y, hx, sx, hy, sy, univ.inf' univ_nonempty c, univ.sup' univ_nonempty r,
    fun i => le_sup' r (mem_univ i), fun j => inf'_le c (mem_univ j), ?_⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty r
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty c
  rw [hi, hj]
  exact approximation A N hN hA i j

#print axioms solve

theorem total_positive (s : State m) : 0 < total s := total_pos s

theorem level_in_range (g : Fin m → Fin n → ℤ) {K : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (s : State m) :
    0 ≤ level g s ∧ level g s ≤ K := level_bounds g hg s

theorem row_probabilities (s : State m) : (∀ i, 0 ≤ row s i) ∧ ∑ i, row s i = 1 :=
  ⟨row_nonneg s, row_sum s⟩




end Feedback.ApproximateLP

