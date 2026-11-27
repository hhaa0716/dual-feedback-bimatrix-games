import Feedback.Duality
import Feedback.AlgorithmInit
import Feedback.Rounding
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exact rational witnesses for the finite saddle programs, including the
paired primal/dual endpoint LP. The proof descends finitely many rational
linear inequalities from the reals; it supplies no running-time estimate. -/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace Feedback.RationalStage

/-- Rational linear maps that converge pointwise to the identity after
embedding their outputs into the reals. Every real argument has finite
support in a basis of the reals over the rationals. -/
private theorem approximating_linear_maps :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ,
      ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  choose a ha using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (fun i => a i n), fun x => ?_⟩
  have h := tendsto_finsetSum (b.repr x).support (fun i _ =>
    (tendsto_const_nhds (x := ((b.repr x i : ℚ) : ℝ))).mul (ha i).2.2)
  have hx : (∑ i ∈ (b.repr x).support, ((b.repr x i : ℚ) : ℝ) * b i) = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using
      b.linearCombination_repr x
  rw [hx] at h
  simpa only [Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum,
    Rat.cast_mul] using h

/-- One linear map preserves the signs of a prescribed finite family of
nonnegative elements. Normalization makes it fix every rational scalar. -/
theorem rational_linear_descent {ι : Type*} [Finite ι] (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (u i) := by
  obtain ⟨a, ha⟩ := approximating_linear_maps
  have h₁ : ∀ᶠ n in atTop, 0 < a n 1 := by
    filter_upwards [(ha 1).eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact_mod_cast hn
  have h₂ : ∀ᶠ n in atTop, ∀ i, 0 ≤ a n (u i) := by
    refine eventually_all.mpr fun i => ?_
    rcases (hu i).eq_or_lt with hi | hi
    · simp [← hi]
    · filter_upwards [(ha (u i)).eventually (lt_mem_nhds hi)] with n hn
      exact_mod_cast (le_of_lt hn)
  obtain ⟨n, hn, hx⟩ := (h₁.and h₂).exists
  refine ⟨(a n 1)⁻¹ • a n, ?_, fun i => ?_⟩
  · simp [hn.ne']
  · exact mul_nonneg (inv_nonneg.mpr hn.le) (hx i)

/-- A rational exact saddle exists in every finite rational matrix game. -/
theorem exists_rational_saddle {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (M : ι → κ → ℚ) :
    ∃ x ∈ stdSimplex ℚ ι, ∃ y ∈ stdSimplex ℚ κ, ∃ v : ℚ,
      (∀ i, (∑ j, M i j * y j) ≤ v) ∧ (∀ j, v ≤ ∑ i, x i * M i j) := by
  classical
  obtain ⟨x, hx, y, hy, v, hr, hc⟩ :=
    Minimax.exists_saddle (fun i j => (M i j : ℝ))
  let tests : (ι ⊕ κ) ⊕ (ι ⊕ κ) → ℝ
    | .inl (.inl i) => x i
    | .inl (.inr j) => y j
    | .inr (.inl i) => v - ∑ j, (M i j : ℝ) * y j
    | .inr (.inr j) => (∑ i, (M i j : ℝ) * x i) - v
  have ht : ∀ a, 0 ≤ tests a := by
    rintro ((i | j) | (i | j))
    · exact hx.1 i
    · exact hy.1 j
    · exact sub_nonneg.mpr (hr i)
    · exact sub_nonneg.mpr (by simpa only [mul_comm] using hc j)
  obtain ⟨f, h1, hf⟩ := rational_linear_descent tests ht
  have hmul (q : ℚ) (z : ℝ) : f ((q : ℝ) * z) = q * f z := by
    simpa only [Rat.smul_def, smul_eq_mul, Rat.cast_id] using f.map_smul q z
  refine ⟨fun i => f (x i), ⟨fun i => hf (.inl (.inl i)), ?_⟩,
    fun j => f (y j), ⟨fun j => hf (.inl (.inr j)), ?_⟩, f v, ?_, ?_⟩
  · rw [← map_sum, hx.2, h1]
  · rw [← map_sum, hy.2, h1]
  · intro i
    have H := hf (.inr (.inl i))
    simpa only [tests, map_sub, map_sum, hmul, sub_nonneg] using H
  · intro j
    have H := hf (.inr (.inr j))
    simp only [tests, map_sub, map_sum, hmul, sub_nonneg] at H
    simpa only [mul_comm] using H

/-- A certificate stores the two rational distributions and their common value.
All inequalities can be checked using rational arithmetic. -/
structure Saddle {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℚ) where
  x : ι → ℚ
  y : κ → ℚ
  v : ℚ
  simplex_x : x ∈ stdSimplex ℚ ι
  simplex_y : y ∈ stdSimplex ℚ κ
  primal : ∀ i, (∑ j, M i j * y j) ≤ v
  dual : ∀ j, v ≤ ∑ i, x i * M i j

theorem saddle_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (M : ι → κ → ℚ) : Nonempty (Saddle M) := by
  obtain ⟨x, hx, y, hy, v, hp, hd⟩ := exists_rational_saddle M
  exact ⟨⟨x, y, v, hx, hy, hp, hd⟩⟩

/-- Embedding a simplex witness preserves all coordinates and unit mass. -/
theorem simplex_cast {ι : Type*} [Fintype ι] {x : ι → ℚ}
    (hx : x ∈ stdSimplex ℚ ι) : (fun i => (x i : ℝ)) ∈ stdSimplex ℝ ι := by
  constructor
  · intro i
    change (0 : ℝ) ≤ (x i : ℝ)
    exact_mod_cast hx.1 i
  · change (∑ i, (x i : ℝ)) = 1
    exact_mod_cast hx.2

/-- The rational coefficients of the two endpoint rows in the published LP. -/
def endpoint {m n : ℕ} (p : ℚ) (R : Fin m → Fin n → ℚ)
    (base gap : Fin n → ℚ) : Fin m ⊕ Fin m → Fin n → ℚ
  | .inl i, j => (1 - p) * (R i j - base j) + p * gap j
  | .inr i, j => p * (R i j - base j) + (1 - p) * gap j

theorem endpoint_cast {m n : ℕ} (p : ℚ) (R : Fin m → Fin n → ℚ)
    (base gap : Fin n → ℚ) (k : Fin m ⊕ Fin m) (j : Fin n) :
    (endpoint p R base gap k j : ℝ) =
      endpointMatrix p (fun i j => (R i j : ℝ)) (fun j => base j) (fun j => gap j) k j := by
  cases k <;> simp [endpoint, endpointMatrix]

/-- Every exact rational primal/dual output can be consumed directly by
the real-valued endpoint and all downstream strict/failure lemmas. -/
def Saddle.toEndpoint {m n : ℕ} {p : ℚ} {R : Fin m → Fin n → ℚ}
    {base gap : Fin n → ℚ} (z : Saddle (endpoint p R base gap)) :
    EndpointSaddle p (fun i j => (R i j : ℝ)) (fun j => base j) (fun j => gap j) where
  π := endpointCert (fun i => (z.x i : ℝ)) (simplex_cast z.simplex_x)
  y := fun j => z.y j
  y_mix := simplex_cast z.simplex_y
  value := z.v
  primal k := by
    simp_rw [← endpoint_cast]
    exact_mod_cast z.primal k
  dual j := by
    have h : (z.v : ℝ) ≤ ∑ i, (z.x i : ℝ) * (endpoint p R base gap i j : ℝ) := by
      exact_mod_cast z.dual j
    simpa only [endpoint_cast, Fintype.sum_sum_type, dualScore, endpointCert,
      endpointMatrix, Finset.sum_add_distrib] using h

/-- The normalized feedback distribution from the first LP is rational,
with exactly the same value in the real semantics. -/
def feedback {m n : ℕ} {p : ℚ} {R : Fin m → Fin n → ℚ}
    {base gap : Fin n → ℚ} (z : Saddle (endpoint p R base gap)) (i : Fin m) : ℚ :=
  ((1-p) * z.x (.inl i) + p * z.x (.inr i)) /
    (1 - ∑ k, (p * z.x (.inl k) + (1-p) * z.x (.inr k)))

theorem feedback_cast {m n : ℕ} {p : ℚ} {R : Fin m → Fin n → ℚ}
    {base gap : Fin n → ℚ} (z : Saddle (endpoint p R base gap)) (i : Fin m) :
    (feedback z i : ℝ) = feedbackRow p z.toEndpoint.π i := by
  simp [feedback, feedbackRow, parentMass, dualWeight, Saddle.toEndpoint, endpointCert]

/-- A real vector is represented by a vector of rationals. -/
def RatVector {ι : Type*} (u : ι → ℝ) : Prop := ∃ q : ι → ℚ, (fun i => (q i : ℝ)) = u

/-- Embed one input matrix coordinate by coordinate. -/
def castMatrix {ι κ : Type*} (M : ι → κ → ℚ) : ι → κ → ℝ := fun i j => M i j

/-- Rational witnesses for both directions of the initializer. -/
def Saddle.toSecurity {m n : ℕ} {M : Fin m → Fin n → ℚ} (z : Saddle M) :
    AlgorithmInit.Security (castMatrix M) where
  maxStrategy := fun i => z.x i
  minStrategy := fun j => z.y j
  value := z.v
  maxMix := simplex_cast z.simplex_x
  minMix := simplex_cast z.simplex_y
  minBound i := by
    have h : (∑ j, (M i j : ℝ) * (z.y j : ℝ)) ≤ (z.v : ℝ) := by exact_mod_cast z.primal i
    simpa only [rowPay, castMatrix, mul_comm] using h
  maxBound j := by
    change (z.v : ℝ) ≤ ∑ i, (z.x i : ℝ) * (M i j : ℝ)
    exact_mod_cast z.dual j

/-- Outputs consumed before either gate or the filter update. -/
structure RationalOutputs {m n : ℕ} {p : ℝ} {R : Fin m → Fin n → ℝ}
    {base gap : Fin n → ℝ} (sol : EndpointSaddle p R base gap) : Prop where
  low : RatVector sol.π.low
  high : RatVector sol.π.high
  y : RatVector sol.y
  value : ∃ q : ℚ, (q : ℝ) = sol.value
  feedback : RatVector (feedbackRow p sol.π)

theorem Saddle.rationalOutputs {m n : ℕ} {p : ℚ} {R : Fin m → Fin n → ℚ}
    {base gap : Fin n → ℚ} (z : Saddle (endpoint p R base gap)) :
    RationalOutputs z.toEndpoint :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨z.v, rfl⟩, ⟨feedback z, funext (feedback_cast z)⟩⟩

/-- Fix a real-typed selector for both calls of the actual algorithm. -/
def selector {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (p : ℝ) (x : Fin m → ℝ) :
    EndpointSaddle p (castMatrix R) (WeightedTest.base (castMatrix R) x)
      (WeightedTest.gap (castMatrix C) x) := by
  classical
  exact if h : ∃ sol : EndpointSaddle p (castMatrix R) (WeightedTest.base (castMatrix R) x)
        (WeightedTest.gap (castMatrix C) x), RationalOutputs sol then
    Classical.choose h
  else Classical.choice (endpoint_saddle_exists _ _ _ _)

/-- On rational data the same selected primal/dual saddle has rational
coordinates; the proof also accounts for the maximum in the column regrets. -/
theorem selector_rational {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ) (p : ℚ) {x : Fin m → ℝ} (hx : RatVector x) :
    RationalOutputs (selector R C p x) := by
  classical
  obtain ⟨q, rfl⟩ := hx
  let mix := fun i => (q i : ℝ)
  let baseQ := fun (M : Fin m → Fin n → ℚ) j => ∑ i, q i * M i j
  have hb (M : Fin m → Fin n → ℚ) (j : Fin n) :
      (baseQ M j : ℝ) = WeightedTest.base (castMatrix M) mix j := by
    simp [baseQ, WeightedTest.base, rowPay, mix, castMatrix]
  obtain ⟨best, hbest⟩ := WeightedTest.top_attained (WeightedTest.base (castMatrix C) mix)
  let gapQ := fun j => baseQ C best - baseQ C j
  have hg (j : Fin n) : (gapQ j : ℝ) = WeightedTest.gap (castMatrix C) mix j := by
    simp only [gapQ, Rat.cast_sub, hb, WeightedTest.gap, hbest]
  have H : ∃ z : EndpointSaddle p (castMatrix R) (WeightedTest.base (castMatrix R) mix)
        (WeightedTest.gap (castMatrix C) mix), RationalOutputs z := by
    obtain ⟨z⟩ := saddle_nonempty (endpoint p R (baseQ R) gapQ)
    rw [← funext (hb R), ← funext hg]
    exact ⟨z.toEndpoint, z.rationalOutputs⟩
  exact (show RationalOutputs (selector R C p mix) from
    by simpa only [selector, dif_pos H] using Classical.choose_spec H)

/-- The declared grid makes the stored numerators at most its denominator,
even for the largest-remainder rule with exact ties. -/
theorem rounded_numerator_le {m D : ℕ} (x : Fin m → ℝ) (hD : 0 < D)
    (hx : isRowMix x) (i : Fin m) :
    gridCount D x (roundedGridIndices D x) i ≤ D := by
  have h := (largestRemainder_spec x hD hx.1 hx.2).1
  exact (Finset.single_le_sum (f := gridCount D x (roundedGridIndices D x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.le

private theorem det_integer_bound {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ)^b) :
    |A.det| ≤ (2 : ℤ)^((d+b)*d) := by
  have h := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (A := A) hA
  have hf : (d.factorial : ℤ) ≤ (d : ℤ)^d := by exact_mod_cast d.factorial_le_pow
  have hd : (d : ℤ) ≤ (2 : ℤ)^d := by exact_mod_cast d.lt_two_pow_self.le
  calc
    |A.det| ≤ (d.factorial : ℤ) * ((2 : ℤ)^b)^d := by
      simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using h
    _ ≤ ((2 : ℤ)^d)^d * ((2 : ℤ)^b)^d :=
      mul_le_mul_of_nonneg_right (hf.trans (by gcongr)) (by positivity)
    _ = (2 : ℤ)^((d+b)*d) := by rw [← mul_pow, ← pow_add, ← pow_mul]

/-- A nonsingular integer basis obtained by clearing the LP denominators has
an exact common-denominator solution. The numerator and denominator magnitudes
have an explicit polynomial bound on their binary exponents. -/
theorem basic_system_encoding {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (r : Fin d → ℤ) (hn : A.det ≠ 0)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ)^b) (hr : ∀ i, |r i| ≤ (2 : ℤ)^b) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d+b)*d) ∧ ∃ N : Fin d → ℤ,
      (∀ i, |N i| ≤ (2 : ℤ)^((d+b)*d)) ∧
      ∀ i, (∑ j, (A i j : ℚ) * ((N j : ℚ) / D)) = (r i : ℚ) := by
  refine ⟨A.det, hn, det_integer_bound A hA, Matrix.cramer A r, ?_, ?_⟩
  · intro i
    rw [Matrix.cramer_apply]
    refine det_integer_bound _ (fun j k => ?_)
    by_cases hk : k = i
    · subst k
      simpa only [Matrix.updateCol_self] using hr j
    · simpa only [Matrix.updateCol_ne hk] using hA j k
  · intro i
    have h := congrFun (Matrix.mulVec_cramer A r) i
    change (∑ j, A i j * Matrix.cramer A r j) = A.det * r i at h
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    apply (div_eq_iff (by exact_mod_cast hn)).mpr
    rw [mul_comm]
    exact_mod_cast h

#print axioms exists_rational_saddle
#print axioms Saddle.toEndpoint
#print axioms feedback_cast
#print axioms selector_rational
#print axioms basic_system_encoding

end Feedback.RationalStage

