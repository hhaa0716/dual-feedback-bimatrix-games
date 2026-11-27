import ResourceAudit.SaddleRows
import ResourceAudit.SaddleCompact
import ResourceAudit.TypedBoundedPoint

/-! Extreme points of the paired saddle LP encode its basic outputs.
The selector is fixed before an input exponent is supplied. Every basic
output satisfies the same polynomial bound, irrespective of basis ties. -/
noncomputable section
open scoped BigOperators
open Set Fintype
namespace Feedback.BasicSaddle

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Binary exponent for the jointly encoded strategies and saddle value. -/
def exponent (m n b : ℕ) : ℕ :=
  let d := m+(n+1)
  let r := (m+n)+((2+2)+(m+n))
  let e := b+b*(d+1)
  (d+(r+(e+e)))*d

def realCoords {M : ι → κ → ℚ} (s : RationalStage.Saddle M) : Var ι κ → ℝ :=
  Sum.elim (fun i => (s.x i : ℝ)) (Sum.elim (fun j => (s.y j : ℝ)) (fun _ => (s.v : ℝ)))

def IsBasic {M : ι → κ → ℚ} (s : RationalStage.Saddle M) : Prop :=
  realCoords s ∈ {z | Feasible (fun i j => (M i j : ℝ)) z}.extremePoints ℝ

def Encoded {M : ι → κ → ℚ} (e : ℕ) (s : RationalStage.Saddle M) : Prop :=
  ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2:ℤ)^e ∧ ∃ N : Var ι κ → ℤ,
    (∀ c, |N c| ≤ (2:ℤ)^e) ∧
    (∀ i, s.x i = (N (.inl i) : ℚ)/D) ∧
    (∀ j, s.y j = (N (.inr (.inl j)) : ℚ)/D) ∧
    s.v = (N (.inr (.inr ())) : ℚ)/D

theorem extreme_encoding (M : ι → κ → ℚ) (b : ℕ) (hM : ∀ i j, Fits b (M i j))
    {u : Var ι κ → ℝ} (hu : u ∈ {z | Feasible (fun i j => (M i j : ℝ)) z}.extremePoints ℝ) :
    let e := exponent (card ι) (card κ) b
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2:ℤ)^e ∧ ∃ N : Var ι κ → ℤ,
      (∀ c, |N c| ≤ (2:ℤ)^e) ∧ (fun j => (N j:ℝ)/D) = u := by
  classical
  have aux := PolytopeEncoding.bounded_typed_extreme_point (coeff M) rhs (b:=b)
    (coeff_fits M b hM) (rhs_fits b) {z | Feasible (fun i j => (M i j : ℝ)) z}
    (inequalities_iff M) hu
  simpa [exponent, Var, Constraint, Fintype.card_sum, Nat.add_assoc] using aux

/-- Every basic output of this LP has polynomial-size coordinates, with
one signed denominator shared by both players and the value. -/
theorem basic_encoding (M : ι → κ → ℚ) (b : ℕ) (hM : ∀ i j, Fits b (M i j))
    (s : RationalStage.Saddle M) (hs : IsBasic s) : Encoded (exponent (card ι) (card κ) b) s := by
  obtain ⟨D,hD,hd,N,hN,he⟩ := extreme_encoding M b hM hs
  refine ⟨D,hD,hd,N,hN,?_,?_,?_⟩
  · intro i
    have H : (s.x i : ℝ) = (N (.inl i) : ℝ)/D := (congrFun he (.inl i)).symm
    exact_mod_cast H
  · intro j
    have H : (s.y j : ℝ) = (N (.inr (.inl j)) : ℝ)/D := (congrFun he (.inr (.inl j))).symm
    exact_mod_cast H
  · have H : (s.v : ℝ) = (N (.inr (.inr ())) : ℝ)/D := (congrFun he (.inr (.inr ()))).symm
    exact_mod_cast H

private theorem finite_exponent (M : ι → κ → ℚ) : ∃ b, ∀ i j, Fits b (M i j) := by
  classical
  let f := fun i j => (M i j).num.natAbs + (M i j).den
  let b := ∑ i, ∑ j, f i j
  refine ⟨b,fun i j => ?_⟩
  have h₁ : f i j ≤ ∑ l, f i l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ : (∑ l, f i l) ≤ b := Finset.single_le_sum (f := fun k => ∑ l, f k l)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have htotal : (M i j).num.natAbs + (M i j).den ≤ 2^b := h₁.trans (h₂.trans b.lt_two_pow_self.le)
  have habs : (((M i j).num.natAbs : ℕ) : ℤ) ≤ (2:ℤ)^b := by
    exact_mod_cast (show (M i j).num.natAbs ≤ 2^b by omega)
  exact ⟨by simpa only [Int.natCast_natAbs] using habs, by omega⟩

variable [Nonempty ι] [Nonempty κ]

omit [Nonempty ι] [Nonempty κ] in
theorem saddle_of_extreme (M : ι → κ → ℚ) (u : Var ι κ → ℝ)
    (hu : u ∈ {z | Feasible (fun i j => (M i j : ℝ)) z}.extremePoints ℝ) :
    ∃ s : RationalStage.Saddle M, realCoords s = u ∧ IsBasic s := by
  obtain ⟨b,hM⟩ := finite_exponent M
  let Mr := fun i j => (M i j : ℝ)
  obtain ⟨D,_,_,N,_,he⟩ := extreme_encoding M b hM hu
  let q := fun c : Var ι κ => (N c : ℚ)/D
  have hq : (fun c => (q c : ℝ)) = u := by simpa [q] using he
  have hfeas : Feasible Mr u := hu.1
  rw [← hq] at hfeas
  obtain ⟨hx,hy,hpr,hdu⟩ := hfeas
  have x0 (i : ι) : 0 ≤ (q (.inl i) : ℝ) := hx.1 i
  have y0 (j : κ) : 0 ≤ (q (.inr (.inl j)) : ℝ) := hy.1 j
  have x1 : (∑ i, (q (.inl i) : ℝ)) = 1 := hx.2
  have y1 : (∑ j, (q (.inr (.inl j)) : ℝ)) = 1 := hy.2
  let s : RationalStage.Saddle M := {
    x := fun i => q (.inl i)
    y := fun j => q (.inr (.inl j))
    v := q (.inr (.inr ()))
    simplex_x := ⟨fun i => by exact_mod_cast x0 i, by exact_mod_cast x1⟩
    simplex_y := ⟨fun j => by exact_mod_cast y0 j, by exact_mod_cast y1⟩
    primal := fun i => by
      have H := hpr i
      dsimp [Mr] at H
      exact_mod_cast H
    dual := fun j => by
      have H := hdu j
      dsimp [Mr] at H
      exact_mod_cast H }
  have hs : realCoords s = u := by
    rw [← hq]
    funext c
    rcases c with i | (j | w)
    · rfl
    · rfl
    · cases w
      rfl
  exact ⟨s, hs, (show IsBasic s from by unfold IsBasic; rw [hs]; exact hu)⟩

theorem exists_basic (M : ι → κ → ℚ) : ∃ s : RationalStage.Saddle M, IsBasic s := by
  let Mr := fun i j => (M i j : ℝ)
  obtain ⟨u,hu⟩ := (feasible_isCompact Mr).extremePoints_nonempty (feasible_nonempty Mr)
  obtain ⟨s,_,hs⟩ := saddle_of_extreme M u hu
  exact ⟨s,hs⟩

/-- A fixed exact selector drawn from the basic feasible solutions. -/
def select (M : ι → κ → ℚ) : RationalStage.Saddle M := Classical.choose (exists_basic M)

theorem select_basic (M : ι → κ → ℚ) : IsBasic (select M) := Classical.choose_spec (exists_basic M)

theorem select_encoding (M : ι → κ → ℚ) (b : ℕ) (hM : ∀ i j, Fits b (M i j)) :
    Encoded (exponent (card ι) (card κ) b) (select M) :=
  basic_encoding M b hM _ (select_basic M)

#print axioms basic_encoding
#print axioms select_encoding

end Feedback.BasicSaddle


