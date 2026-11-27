import Feedback.RationalRun

/-! Coordinate encodings of the actual bank and its anchored center.
Separate LP calls can select any exact saddle. At the next time step all
stored filter rows have the same fixed grid denominator, even if the
selected feedback had a much larger rational representation. -/
noncomputable section
open scoped BigOperators

namespace Feedback.CenterEncoding

variable {m n : ℕ}

/-- An unreduced common positive denominator will be explicit in applications. -/
def OnGrid (d : ℕ) (x : Fin m → ℝ) : Prop :=
  ∃ u : Fin m → ℕ, ∀ i, u i ≤ d ∧ x i = (u i : ℝ)/d

theorem pure_onGrid {d : ℕ} (hd : 0 < d) (j : Fin m) :
    OnGrid d (AlgorithmExit.pureAt j) := by
  refine ⟨fun i => if i=j then d else 0, fun i => ?_⟩
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hi : i=j <;> simp [hi, AlgorithmExit.pureAt, h]

theorem rounded_onGrid {d : ℕ} (hd : 0 < d) (x : Fin m → ℝ) (hx : isRowMix x) :
    OnGrid d (gridRow d x) :=
  ⟨gridCount d x (roundedGridIndices d x),
    fun i => ⟨RationalStage.rounded_numerator_le x hd hx i, rfl⟩⟩

theorem anchored_onGrid {K H D : ℕ} (hK : 0 < K) (hH : 0 < H) (hD : 0 < D)
    {a : Fin m → ℝ} {b : Fin K → Fin m → ℝ} (ha : OnGrid H a)
    (hb : ∀ k, OnGrid D (b k)) : OnGrid (4*K*D*H) (anchoredRows a b) := by
  classical
  obtain ⟨u,hu⟩ := ha
  choose v hv using hb
  refine ⟨fun i => K*D*u i + 3*H*(∑ k, v k i), fun i => ⟨?_, ?_⟩⟩
  · have hsum : (∑ k, v k i) ≤ K*D := by
      calc
        _ ≤ ∑ _k : Fin K, D := Finset.sum_le_sum fun k _ => (hv k i).1
        _ = _ := by simp
    calc
      _ ≤ K*D*H + 3*H*(K*D) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (hu i).1) (Nat.mul_le_mul_left _ hsum)
      _ = _ := by ring
  · have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [anchoredRows, (hu i).2, fun k => (hv k i).2, ← Finset.sum_div,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    field_simp


/-- Initialization and every post-round reset, on the actual recursive bank. -/
theorem bank_onGrid [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (solve : FilterAlgorithm.Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ)
    (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2) (t k : ℕ) :
    OnGrid (c.D m) (FilterAlgorithm.bank R C solve c s anchor t k) := by
  cases t with
  | zero => exact pure_onGrid (c.D_pos hm) _
  | succ t =>
    apply rounded_onGrid (c.D_pos hm)
    apply rowMix_mixture _ ⟨(rate_pos c.h_pos k).le, rate_le_one c.h_pos c.h_le_one k⟩
      (FilterAlgorithm.bank_mix R C solve c s anchor hm hs hs' t k)
    exact feedbackRow_mix s _ hs hs'

theorem center_onGrid [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (solve : FilterAlgorithm.Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ) {H : ℕ} (hH : 0 < H) (ha : OnGrid H anchor)
    (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) :
    OnGrid (4*c.K*c.D m*H) (FilterAlgorithm.center R C solve c s anchor t) :=
  anchored_onGrid c.K_pos hH (c.D_pos hm) ha
    (fun k => bank_onGrid R C solve c s anchor hm hs hs' t k.val)

/-- The grid size grows at most linearly with the number of row actions. -/
theorem grid_size (c : Clock) (m : ℕ) : c.D m ≤ m * c.D 1 := by
  apply Nat.ceil_le.mpr
  have h : 100*(c.T:ℝ)/c.mu ≤ (c.D 1 : ℝ) := by
    simpa only [Clock.D, Nat.cast_one, mul_one] using
      (Nat.le_ceil (100*(c.T:ℝ)/c.mu))
  calc
    100*(m:ℝ)*c.T/c.mu = (m:ℝ)*(100*c.T/c.mu) := by ring
    _ ≤ (m:ℝ)*(c.D 1:ℝ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by simp

/-- If the anchor magnitude is at most 2^b, the exponent consists of b,
the binary length of m and an additive clock-dependent constant. -/
def centerExponent (c : Clock) (m b : ℕ) : ℕ :=
  ((4*c.K*c.D 1).log2+1) + (m.log2+1) + b

theorem center_den_bound (c : Clock) {H m b : ℕ} (hH : H ≤ 2^b) :
    4*c.K*c.D m*H ≤ 2^(centerExponent c m b) := by
  have mag (v : ℕ) : v ≤ 2^(v.log2+1) := by
    by_cases h : v=0
    · simp [h]
    · exact ((Nat.log2_lt h).mp (Nat.lt_succ_self _)).le
  calc
    _ ≤ 4*c.K*(m*c.D 1)*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grid_size c m))
    _ = (4*c.K*c.D 1)*m*H := by ring
    _ ≤ 2^((4*c.K*c.D 1).log2+1) * 2^(m.log2+1) * 2^b :=
      Nat.mul_le_mul (Nat.mul_le_mul (mag _) (mag _)) hH
    _ = _ := by simp only [centerExponent, pow_add]

/-- Reduction of a nonnegative grid fraction never enlarges either component. -/
theorem fraction_num_den_bound {u d : ℕ} (hd : 0 < d) (hu : u ≤ d) :
    let q := (u : ℚ) / d
    |q.num| ≤ (d : ℤ) ∧ q.den ≤ d := by
  let q := (u : ℚ) / d
  change |q.num| ≤ (d : ℤ) ∧ q.den ≤ d
  have hdq : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hdq.le
  have hq1 : q ≤ 1 := (div_le_one hdq).mpr (by exact_mod_cast hu)
  have hden : q.den ≤ d := by
    dsimp only [q]
    rw [Rat.natCast_div_eq_divInt, Rat.den_divInt, if_neg (by exact_mod_cast hd.ne')]
    simpa only [Int.natAbs_natCast] using Nat.div_le_self d ((d : ℤ).gcd (u : ℤ))
  have hqd : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hraw : (q.num : ℚ) / q.den ≤ 1 := by simpa only [Rat.num_div_den] using hq1
  have hnum : q.num ≤ (q.den : ℤ) := by exact_mod_cast (div_le_one hqd).mp hraw
  rw [abs_of_nonneg (Rat.num_nonneg.mpr hq0)]
  exact ⟨hnum.trans (by exact_mod_cast hden), hden⟩

/-- A signed common-denominator certificate for a simplex coordinate can be
used on the natural mesh with denominator equal to its magnitude. -/
theorem signed_fraction_onGrid {x : ℝ} {N D : ℤ} (hD : D ≠ 0)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x = (N : ℝ) / D) :
    ∃ u : ℕ, u ≤ D.natAbs ∧ x = (u : ℝ) / D.natAbs := by
  have mag (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have he : x = (N.natAbs : ℝ) / D.natAbs := by
    rw [mag, mag, ← abs_div, ← hx, abs_of_nonneg h0]
  have hp : (0 : ℝ) < D.natAbs := by
    rw [mag]
    exact abs_pos.mpr (by exact_mod_cast hD)
  refine ⟨N.natAbs, ?_, he⟩
  exact_mod_cast (div_le_one hp).mp (he ▸ h1)

/-- Convert a common signed Cramer representation of a simplex anchor without
multiplying the individual coordinate denominators. -/
theorem OnGrid.of_signed {x : Fin m → ℝ} {D : ℤ} (hD : D ≠ 0)
    (N : Fin m → ℤ) (hx : isRowMix x) (h : ∀ i, x i = (N i : ℝ)/D) :
    OnGrid D.natAbs x := by
  have hi (i : Fin m) : x i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2
  classical
  choose u hu using fun i => signed_fraction_onGrid hD (hx.1 i) (hi i) (h i)
  exact ⟨u, hu⟩

/-- The signed common denominator of the LP basis can be used immediately
for a rational security strategy selected by that basis. -/
theorem OnGrid.of_signed_rat {x : Fin m → ℚ} {D : ℤ} (hD : D ≠ 0)
    (N : Fin m → ℤ) (hx : x ∈ stdSimplex ℚ (Fin m)) (h : ∀ i, x i = (N i : ℚ)/D) :
    OnGrid D.natAbs (RationalGateOutput.lit x) := by
  apply OnGrid.of_signed hD N (RationalStage.simplex_cast hx)
  intro i
  exact_mod_cast h i

/-- Reduced rational coordinates on any common grid. -/
theorem OnGrid.coordinates {d b : ℕ} {x : Fin m → ℝ} (hx : OnGrid d x)
    (hd : 0 < d) (hsize : d ≤ 2^b) :
    ∃ q : Fin m → ℚ, RationalGateOutput.lit q = x ∧
      ∀ i, |(q i).num| ≤ (2:ℤ)^b ∧ (q i).den ≤ 2^b := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨fun i => (u i : ℚ)/d, ?_, fun i => ?_⟩
  · funext i
    simpa only [RationalGateOutput.lit, Rat.cast_div, Rat.cast_natCast] using (hu i).2.symm
  · have h := fraction_num_den_bound hd (hu i).1
    exact ⟨h.1.trans (by exact_mod_cast hsize), h.2.trans hsize⟩

/-- A canonical-coordinate solver may return unrelated denominators. Their
product uses at most the sum of their input binary exponents. -/
theorem onGrid_of_rational {b : ℕ} (x : Fin m → ℚ) (hx : isRowMix (RationalGateOutput.lit x))
    (den : ∀ i, (x i).den ≤ 2^b) :
    ∃ H : ℕ, 0 < H ∧ H ≤ 2^(b*m) ∧ OnGrid H (RationalGateOutput.lit x) := by
  classical
  let H := ∏ i, (x i).den
  have hH : 0 < H := Finset.prod_pos fun i _ => (x i).den_pos
  have hsize : H ≤ 2^(b*m) := by
    calc
      _ ≤ ∏ _i : Fin m, 2^b := Finset.prod_le_prod' (fun i _ => den i)
      _ = _ := by simp [pow_mul]
  refine ⟨H,hH,hsize,?_⟩
  have gd (i : Fin m) : (x i).den ∣ H := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose part hpart using gd
  have hrep (i : Fin m) : RationalGateOutput.lit x i =
      (((x i).num * (part i : ℤ) : ℤ) : ℝ)/(H : ℤ) := by
    change (x i : ℝ) = _
    rw [hpart i, Rat.cast_def]
    push_cast
    have hi : part i ≠ 0 := by intro hz; rw [hpart i, hz, mul_zero] at hH; omega
    have hp : (part i : ℝ) ≠ 0 := by exact_mod_cast hi
    have hq : ((x i).den : ℝ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
    field_simp
  simpa only [Int.natAbs_natCast] using OnGrid.of_signed
    (D := (H:ℤ)) (by exact_mod_cast hH.ne') (fun i => (x i).num * (part i:ℤ)) hx hrep

/-- Actual center coordinates in reduced form, including their embedding
back into the algorithm's real input and their time-uniform bit bound. -/
theorem center_coordinates [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (solve : FilterAlgorithm.Selector R C)
    (c : Clock) (s : ℝ) (anchor : Fin m → ℝ) {H b : ℕ} (hH : 0 < H) (hsize : H ≤ 2^b)
    (ha : OnGrid H anchor) (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) :
    ∃ q : Fin m → ℚ, RationalGateOutput.lit q = FilterAlgorithm.center R C solve c s anchor t ∧
      ∀ i, |(q i).num| ≤ (2:ℤ)^(centerExponent c m b) ∧ (q i).den ≤ 2^(centerExponent c m b) := by
  apply (center_onGrid R C solve c s anchor hH ha hm hs hs' t).coordinates
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) c.K_pos) (c.D_pos hm)) hH
  · exact center_den_bound c hsize

#print axioms bank_onGrid
#print axioms center_coordinates
end Feedback.CenterEncoding


