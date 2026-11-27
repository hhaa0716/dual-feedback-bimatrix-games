import Feedback.RationalStage
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Polynomial-size certificates for compact nonempty integer polyhedra.
At an extreme point the tight normals have zero common kernel. Their Gram
matrix is square and nonsingular even if the active equations are redundant.
This proves existence of a small rational point without a pivot algorithm. -/

noncomputable section
open Filter Matrix
open scoped Topology Matrix BigOperators

namespace Feedback.PolytopeEncoding

variable {m d : ℕ}
abbrev embed (A : Matrix (Fin m) (Fin d) ℤ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => (A i j : ℝ)

def polytope (A : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ i, (embed A *ᵥ x) i ≤ (r i : ℝ)}

private theorem tight_kernel {A : Matrix (Fin m) (Fin d) ℤ} {r : Fin m → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ (polytope A r).extremePoints ℝ)
    {u : Fin d → ℝ} (h : ∀ i, (embed A *ᵥ x) i = (r i : ℝ) → (embed A *ᵥ u) i = 0) :
    u = 0 := by
  have hf : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ polytope A r := by
    apply eventually_all.mpr
    intro i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (embed A *ᵥ x) i = (r i : ℝ)
    · simp [hi, h i hi]
    · have hc : Continuous (fun t : ℝ => (embed A *ᵥ x) i + t * (embed A *ᵥ u) i) := by
        fun_prop
      have ht : (embed A *ᵥ x) i + (0 : ℝ) * (embed A *ᵥ u) i < (r i : ℝ) := by
        simpa using (lt_of_le_of_ne (hx.1 i) hi)
      exact (hc.continuousAt.eventually_lt continuousAt_const ht).mono fun _ => le_of_lt
  have hf' : ∀ᶠ t : ℝ in 𝓝 0, x - t • u ∈ polytope A r := by
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    simpa only [Function.comp_apply, neg_smul, sub_eq_add_neg] using ht.eventually hf
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ha, hb⟩ := (hp.and ((hf.and hf').filter_mono nhdsWithin_le_nhds)).exists
  have he := hx.2 ha hb (mem_openSegment_add_sub (𝕜 := ℝ) x (t • u))
  have hz : t • u = 0 := by simpa using he
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

private theorem gram_bound {a r : Fin m → ℤ} {b : ℕ}
    (ha : ∀ i, |a i| ≤ (2 : ℤ)^b) (hr : ∀ i, |r i| ≤ (2 : ℤ)^b) :
    |∑ i, a i * r i| ≤ (2 : ℤ)^(m + (b+b)) := by
  have hm : (m : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast m.lt_two_pow_self.le
  calc
    _ ≤ ∑ i, |a i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ((2 : ℤ)^b * (2 : ℤ)^b) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      gcongr <;> first | apply ha | apply hr
    _ ≤ (2 : ℤ)^m * ((2 : ℤ)^b * (2 : ℤ)^b) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right hm (show 0 ≤ (2 : ℤ)^b * 2^b by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]

/-- Every specified extreme point has a polynomial-size common-denominator
encoding, independently of how an exact basic-solution oracle chose it. -/
theorem bounded_at_extreme (A : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    {b : ℕ} (hA : ∀ i j, |A i j| ≤ (2 : ℤ)^b) (hr : ∀ i, |r i| ≤ (2 : ℤ)^b)
    {x : Fin d → ℝ} (hx : x ∈ (polytope A r).extremePoints ℝ) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d+(m+(b+b)))*d) ∧ ∃ N : Fin d → ℤ,
      (∀ i, |N i| ≤ (2 : ℤ)^((d+(m+(b+b)))*d)) ∧ (fun i => (N i : ℝ) / D) = x := by
  classical
  let tight := fun i => (embed A *ᵥ x) i = (r i : ℝ)
  let B : Matrix (Fin m) (Fin d) ℤ := fun i j => if tight i then A i j else 0
  let t : Fin m → ℤ := fun i => if tight i then r i else 0
  have hBk : ∀ u, embed B *ᵥ u = 0 → u = 0 := by
    intro u hu
    apply tight_kernel hx
    intro i hi
    have H := congrFun hu i
    have hi' : tight i := hi
    simpa [embed, B, Matrix.mulVec, dotProduct, hi'] using H
  have hBx : embed B *ᵥ x = (fun i => (t i : ℝ)) := by
    funext i
    by_cases hi : tight i
    · have he : (embed A *ᵥ x) i = (r i : ℝ) := hi
      simpa [embed, B, t, hi, Matrix.mulVec, dotProduct] using he
    · simp [embed, B, t, hi, Matrix.mulVec, dotProduct]
  let G := Bᵀ * B
  have hG : embed G = (embed B)ᵀ * embed B := by
    ext i j
    simp [G, embed, Matrix.mul_apply]
  have hker : LinearMap.ker (embed G).mulVecLin = ⊥ := by
    rw [hG, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot']
    exact hBk
  have hgi : Function.Injective (embed G).mulVec := LinearMap.ker_eq_bot.mp hker
  have hgu : IsUnit (embed G) := Matrix.mulVec_injective_iff_isUnit.mp hgi
  have hdet : G.det ≠ 0 := by
    have h := ((embed G).isUnit_iff_isUnit_det.mp hgu).ne_zero
    have he : ((G.det : ℤ) : ℝ) = (embed G).det := (Int.castRingHom ℝ).map_det G
    rw [← he] at h
    exact_mod_cast h
  have hB (i j) : |B i j| ≤ (2 : ℤ)^b := by
    by_cases h : tight i <;> simp [B, h, hA]
  have hT (i) : |t i| ≤ (2 : ℤ)^b := by
    by_cases h : tight i <;> simp [t, h, hr]
  have hGG (i j) : |G i j| ≤ (2 : ℤ)^(m+(b+b)) :=
    gram_bound (fun k => hB k i) (fun k => hB k j)
  have hGT (i) : |(Bᵀ *ᵥ t) i| ≤ (2 : ℤ)^(m+(b+b)) :=
    gram_bound (fun k => hB k i) hT
  obtain ⟨D, hD, hbD, N, hN, he⟩ :=
    RationalStage.basic_system_encoding G (Bᵀ *ᵥ t) hdet hGG hGT
  refine ⟨D, hD, hbD, N, hN, ?_⟩
  have htx : embed G *ᵥ x = (fun i => ((Bᵀ *ᵥ t) i : ℝ)) := by
    rw [hG, ← mulVec_mulVec, hBx]
    ext i
    simp [embed, Matrix.mulVec, dotProduct]
  have hN' : embed G *ᵥ (fun i => (N i : ℝ) / D) = embed G *ᵥ x := by
    rw [htx]
    funext i
    change (∑ j, (G i j : ℝ) * ((N j : ℝ) / D)) = ((Bᵀ *ᵥ t) i : ℝ)
    exact_mod_cast he i
  exact hgi hN'

/-- If each input magnitude is at most `2^b`, one feasible rational point
has a common denominator and numerators of magnitude at most
`2^((d + m + 2*b)*d)`. A sign and one possible leading bit suffice in
addition to this polynomial exponent. -/
theorem exists_bounded_point (A : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    {b : ℕ} (hA : ∀ i j, |A i j| ≤ (2 : ℤ)^b) (hr : ∀ i, |r i| ≤ (2 : ℤ)^b)
    (hc : IsCompact (polytope A r)) (hn : (polytope A r).Nonempty) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d+(m+(b+b)))*d) ∧ ∃ N : Fin d → ℤ,
      (∀ i, |N i| ≤ (2 : ℤ)^((d+(m+(b+b)))*d)) ∧
      (fun i => (N i : ℝ) / D) ∈ polytope A r := by
  obtain ⟨x, hx⟩ := hc.extremePoints_nonempty hn
  obtain ⟨D, hnD, hbD, N, hbN, he⟩ := bounded_at_extreme A r hA hr hx
  exact ⟨D, hnD, hbD, N, hbN, he.symm ▸ hx.1⟩

#print axioms exists_bounded_point

/-- Clear one finite row, with its right-hand side included. Multiplying
the denominators gives a uniform bit bound regardless of common factors. -/
theorem clear_row {ι : Type*} [Fintype ι] (q : ι → ℚ) (b : ℕ)
    (h : ∀ i, |(q i).num| ≤ (2 : ℤ)^b ∧ (q i).den ≤ 2^b) :
    ∃ K : ℕ, 0 < K ∧ ∃ a : ι → ℤ, ∀ i,
      |a i| ≤ (2 : ℤ)^(b + b * Fintype.card ι) ∧ (a i : ℝ) = (K : ℝ) * (q i : ℝ) := by
  classical
  let K := ∏ i, (q i).den
  have hK : 0 < K := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hK' : K ≤ 2^(b * Fintype.card ι) := by
    calc
      K ≤ ∏ _i : ι, 2^b := Finset.prod_le_prod' (fun i _ => (h i).2)
      _ = _ := by simp [pow_mul]
  choose k hk using fun i => (Finset.dvd_prod_of_mem (fun j => (q j).den)
    (Finset.mem_univ i) : (q i).den ∣ K)
  change ∀ i, K = (q i).den * k i at hk
  refine ⟨K, hK, fun i => (q i).num * (k i : ℤ), fun i => ⟨?_, ?_⟩⟩
  · have hk' : k i ≤ K := by
      rw [hk i]
      exact Nat.le_mul_of_pos_left _ (q i).den_pos
    calc
      |(q i).num * (k i : ℤ)| = |(q i).num| * (k i : ℤ) := by simp
      _ ≤ (2 : ℤ)^b * (2 : ℤ)^(b * Fintype.card ι) :=
        mul_le_mul (h i).1 (by exact_mod_cast hk'.trans hK') (by positivity) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  · change (((q i).num * (k i : ℤ) : ℤ) : ℝ) = (K : ℝ) * (q i : ℝ)
    rw [hk i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    have hp : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
    field_simp

/-- Rowwise clearing of denominators preserves the prescribed extreme
point, so its encoding is bounded before any choice among extreme points. -/
theorem bounded_at_rational_extreme (A : Matrix (Fin m) (Fin d) ℚ) (r : Fin m → ℚ)
    {b : ℕ} (hA : ∀ i j, |(A i j).num| ≤ (2 : ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(r i).num| ≤ (2 : ℤ)^b ∧ (r i).den ≤ 2^b)
    (P : Set (Fin d → ℝ))
    (hP : ∀ x, x ∈ P ↔ ∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (r i : ℝ))
    {x : Fin d → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    let e := b + b*(d+1)
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d + (m+(e+e)))*d) ∧ ∃ N : Fin d → ℤ,
      (∀ j, |N j| ≤ (2 : ℤ)^((d + (m+(e+e)))*d)) ∧ (fun j => (N j : ℝ)/D) = x := by
  classical
  let row := fun (i : Fin m) (j : Option (Fin d)) => j.elim (r i) (A i)
  have hrow (i : Fin m) (j : Option (Fin d)) :
      |(row i j).num| ≤ (2 : ℤ)^b ∧ (row i j).den ≤ 2^b := by
    cases j with
    | none => exact hr i
    | some j => exact hA i j
  choose K hK B hB using fun i => clear_row (row i) b (hrow i)
  let M : Matrix (Fin m) (Fin d) ℤ := fun i j => B i (some j)
  let t : Fin m → ℤ := fun i => B i none
  have hM (i j) : |M i j| ≤ (2 : ℤ)^(b+b*(d+1)) := by
    simpa using (hB i (some j)).1
  have ht (i) : |t i| ≤ (2 : ℤ)^(b+b*(d+1)) := by simpa using (hB i none).1
  have he : polytope M t = P := by
    ext x
    rw [hP]
    apply forall_congr'
    intro i
    have hm (j : Fin d) : (M i j : ℝ) = (K i : ℝ) * (A i j : ℝ) := (hB i (some j)).2
    have hrt : (t i : ℝ) = (K i : ℝ) * (r i : ℝ) := (hB i none).2
    change (∑ j, (M i j : ℝ) * x j) ≤ (t i : ℝ) ↔ _
    simp_rw [hm, hrt, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_iff_right₀ (by exact_mod_cast hK i)
  exact bounded_at_extreme M t hM ht (he.symm ▸ hx)

/-- Compact nonempty systems with binary rational coefficients also have
a polynomial-size common-denominator solution. Here `b` bounds the input
numerator and denominator exponents separately. -/
theorem exists_bounded_rational_point (A : Matrix (Fin m) (Fin d) ℚ) (r : Fin m → ℚ)
    {b : ℕ} (hA : ∀ i j, |(A i j).num| ≤ (2 : ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(r i).num| ≤ (2 : ℤ)^b ∧ (r i).den ≤ 2^b)
    (P : Set (Fin d → ℝ))
    (hP : ∀ x, x ∈ P ↔ ∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (r i : ℝ))
    (hc : IsCompact P) (hn : P.Nonempty) :
    let e := b + b*(d+1)
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d + (m+(e+e)))*d) ∧ ∃ N : Fin d → ℤ,
      (∀ j, |N j| ≤ (2 : ℤ)^((d + (m+(e+e)))*d)) ∧ (fun j => (N j : ℝ)/D) ∈ P := by
  obtain ⟨x, hx⟩ := hc.extremePoints_nonempty hn
  obtain ⟨D, hnD, hbD, N, hbN, he⟩ := bounded_at_rational_extreme A r hA hr P hP hx
  exact ⟨D, hnD, hbD, N, hbN, he.symm ▸ hx.1⟩

#print axioms exists_bounded_rational_point


end Feedback.PolytopeEncoding

