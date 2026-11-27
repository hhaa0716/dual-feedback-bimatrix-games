import HostCost.HostRepairChoice

/-! # The returned candidate in the shared-denominator representation

Both maximizing indices and both deviation numerators are computed on
the input tables. The common deviation denominator is H*x.den*y.den.
Cross-multiplying the target and these two deviations selects the same
repair as the rational program, including at equality. -/
namespace Feedback.HostCandidateCost
open HostEndpointCost ApproximateMeter ApproximatePrimitives AlgorithmExit ApproximateCandidates
variable {m n : ℕ} [NeZero m] [NeZero n]

def repair (R C : Fin m → Fin n → ℤ) (H p d : ℤ) (x : Strategy m) (y : Strategy n) :
    Charged (Strategy m × Strategy n) :=
  let a := side R x y
  let b := side (fun j i => C i j) y x
  let hx := op .mul H x.den
  let denom := op .mul hx.value y.den
  let u := op .mul p denom.value
  let v := op .mul d a.value.gap
  let w := op .mul d b.value.gap
  let z := chooseRepair u.value v.value w.value x y a.value.best b.value.best
  ⟨z.value, a.ticks+b.ticks+hx.ticks+denom.ticks+u.ticks+v.ticks+w.ticks+z.ticks⟩

private theorem compare_rat (p d e D : ℤ) (hd : 0 < d) (hD : 0 < D) :
    rat p d < rat e D ↔ p*D < d*e := by
  simp only [rat]
  rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hD),mul_comm (e:ℚ)]
  exact_mod_cast Iff.rfl

private theorem ratio_of_rat (p d e D : ℤ) :
    rat p d / rat e D = rat (p*D) (d*e) := by
  simp [rat, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem repair_correct (R C : Fin m → Fin n → ℤ) (H p d : ℤ)
    (x : Strategy m) (y : Strategy n) (hH : 0 < H) (hd : 0 < d)
    (hp : 0 ≤ p) (hx : Valid x) (hy : Valid y) :
    (decode (repair R C H p d x y).value.1, decode (repair R C H p d x y).value.2) =
      fixPair (rat p d) (table R H) (table C H) (decode x) (decode y) := by
  let a := (side R x y).value
  let c := (side (fun j i => C i j) y x).value
  let D := H*x.den*y.den
  have hD : 0 < D := mul_pos (mul_pos hH hx.den_pos) hy.den_pos
  have hrow : rat a.gap D = dev (table R H) (decode x) (decode y)
      (bestIndex (table R H) (decode y)) := side_value R H x y hH hx.den_pos hy.den_pos
  have hcol : rat c.gap D = dev (swap (table C H)) (decode y) (decode x)
      (bestIndex (swap (table C H)) (decode x)) := by
    dsimp only [D,c]
    rw [mul_right_comm H x.den y.den]
    exact
      side_value (fun j i => C i j) H y x hH hy.den_pos hx.den_pos
  have hi : a.best = bestIndex (table R H) (decode y) := side_best R H x y hH hy.den_pos
  have hj : c.best = bestIndex (swap (table C H)) (decode x) :=
    side_best (fun j i => C i j) H y x hH hx.den_pos
  let z := chooseRepair (p*D) (d*a.gap) (d*c.gap) x y a.best c.best
  change (decode z.value.1, decode z.value.2) = _
  dsimp only [z]
  rw [chooseRepair_value]
  unfold fixPair corrected
  rw [← hrow, ← hcol, ← hi, ← hj]
  simp only [compare_rat p d a.gap D hd hD, compare_rat p d c.gap D hd hD, ratio_of_rat]
  have hu : 0 ≤ p*D := mul_nonneg hp hD.le
  by_cases hr : p*D < d*a.gap
  · simp only [if_pos hr]
    exact congrArg (fun t => (t, decode y)) (mixPure_decode _ _ x a.best (hu.trans_lt hr) hx)
  · by_cases hc : p*D < d*c.gap
    · simp only [if_neg hr, if_pos hc]
      exact congrArg (fun t => (decode x, t)) (mixPure_decode _ _ y c.best (hu.trans_lt hc) hy)
    · simp only [if_neg hr, if_neg hc]

def repairCost (m n B : ℕ) : ℕ :=
  sideCost m n B + sideCost n m B + 5*(4*B+2)^2 + choiceCost m n (4*B) B

private theorem product_bound {u v : ℤ} {P Q : ℕ} (hu : u ≤ (2:ℤ)^P)
    (hv : v ≤ (2:ℤ)^Q) (hv0 : 0 ≤ v) : u*v ≤ (2:ℤ)^(P+Q) := by
  rw [pow_add]
  exact mul_le_mul hu hv hv0 (by positivity)

theorem repair_resources (R C : Fin m → Fin n → ℤ) (H p d : ℤ) (x : Strategy m)
    (y : Strategy n) (B : ℕ) (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H) (hH : 0 < H) (hd : 0 < d)
    (hp : 0 ≤ p) (hpd : p ≤ d) (hx : Valid x) (hy : Valid y)
    (bH : H ≤ (2:ℤ)^B) (bd : d ≤ (2:ℤ)^B)
    (bx : x.den ≤ (2:ℤ)^B) (by' : y.den ≤ (2:ℤ)^B) :
    (repair R C H p d x y).ticks ≤ repairCost m n B ∧
    Valid (repair R C H p d x y).value.1 ∧ Valid (repair R C H p d x y).value.2 ∧
    (repair R C H p d x y).value.1.den ≤ (2:ℤ)^(5*B) ∧
    (repair R C H p d x y).value.2.den ≤ (2:ℤ)^(5*B) := by
  let a := side R x y
  let c := side (fun j i => C i j) y x
  let D := H*x.den*y.den
  have Dpos : 0 < D := mul_pos (mul_pos hH hx.den_pos) hy.den_pos
  have hxy : H*x.den ≤ (2:ℤ)^(B+B) := product_bound bH bx hx.den_pos.le
  have bD : D ≤ (2:ℤ)^(3*B) := by
    simpa only [show B+B+B = 3*B by omega] using product_bound hxy by' hy.den_pos.le
  have ea : 0 ≤ a.value.gap ∧ a.value.gap ≤ D := side_gap_bounds R H x y hR hx hy
  have ec : 0 ≤ c.value.gap ∧ c.value.gap ≤ D := by
    simpa only [D,mul_right_comm H y.den x.den] using
      side_gap_bounds (fun j i => C i j) H y x (fun j i => hC i j) hy hx
  have width {k : ℕ} (h : k ≤ 4*B) : (2:ℤ)^k ≤ 2^(4*B) := pow_le_pow_right₀ (by decide) h
  have charge {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (bu : u ≤ (2:ℤ)^(4*B)) (bv : v ≤ (2:ℤ)^(4*B)) :
      cost .mul u v ≤ (4*B+2)^2 := costBound_of_abs _ _ _ _
        ((abs_of_nonneg hu).symm ▸ bu) ((abs_of_nonneg hv).symm ▸ bv)
  have hc₁ := charge hH.le hx.den_pos.le (bH.trans (width (by omega))) (bx.trans (width (by omega)))
  have hc₂ := charge (mul_nonneg hH.le hx.den_pos.le) hy.den_pos.le
    (hxy.trans (width (by omega))) (by'.trans (width (by omega)))
  have hc₃ := charge hp Dpos.le ((hpd.trans bd).trans (width (by omega))) (bD.trans (width (by omega)))
  have hc₄ := charge hd.le ea.1 (bd.trans (width (by omega))) ((ea.2.trans bD).trans (width (by omega)))
  have hc₅ := charge hd.le ec.1 (bd.trans (width (by omega))) ((ec.2.trans bD).trans (width (by omega)))
  have hsum : B+3*B = 4*B := by omega
  have uB : p*D ≤ (2:ℤ)^(4*B) := hsum ▸ product_bound (hpd.trans bd) bD Dpos.le
  have vB : d*a.value.gap ≤ (2:ℤ)^(4*B) := hsum ▸ product_bound bd (ea.2.trans bD) ea.1
  have wB : d*c.value.gap ≤ (2:ℤ)^(4*B) := hsum ▸ product_bound bd (ec.2.trans bD) ec.1
  have ha := side_ticks R H x y B hR hH hx hy bH bx by'
  have hb := side_ticks (fun j i => C i j) H y x B (fun j i => hC i j) hH hy hx bH by' bx
  let z := chooseRepair (p*D) (d*a.value.gap) (d*c.value.gap) x y a.value.best c.value.best
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := chooseRepair_resources (p*D) (d*a.value.gap) (d*c.value.gap)
    x y a.value.best c.value.best (4*B) B (mul_nonneg hp Dpos.le)
    (mul_nonneg hd.le ea.1) (mul_nonneg hd.le ec.1) hx hy uB vB wB bx by'
  refine ⟨?_,h₁,h₂,?_,?_⟩
  · change a.ticks + c.ticks + cost .mul H x.den + cost .mul (H*x.den) y.den +
        cost .mul p D + cost .mul d a.value.gap + cost .mul d c.value.gap + z.ticks ≤ _
    change a.ticks ≤ _ at ha
    change c.ticks ≤ _ at hb
    change z.ticks ≤ _ at hz
    unfold repairCost
    omega
  · change z.value.1.den ≤ (2:ℤ)^(5*B)
    rw [← show 4*B+B = 5*B by omega]
    exact h₃
  · change z.value.2.den ≤ (2:ℤ)^(5*B)
    rw [← show 4*B+B = 5*B by omega]
    exact h₄

/-- A common-denominator strategy with bounded mass stores every
numerator and its denominator in the same signed width. -/
theorem encoding_bits {k W : ℕ} (z : Strategy k) (hz : Valid z)
    (hW : z.den ≤ (2:ℤ)^W) :
    bits z.den ≤ W+2 ∧ ∀ i : Fin k, bits z.nums[i] ≤ W+2 := by
  have get {a : ℤ} (ha : 0 ≤ a) (h : a ≤ (2:ℤ)^W) : bits a ≤ W+2 := by
    apply bitsBound
    have hab : (a.natAbs : ℤ) = a := by rw [Int.natCast_natAbs, abs_of_nonneg ha]
    rw [← hab] at h
    exact_mod_cast h
  exact ⟨get hz.den_pos.le hW, fun i => get (hz.nonneg i) ((hz.coord_le i).trans hW)⟩

#print axioms repair_correct
#print axioms repair_resources

end Feedback.HostCandidateCost
