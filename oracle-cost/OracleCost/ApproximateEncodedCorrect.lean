import OracleCost.ApproximateEncodedOracle
import OracleCost.ReadbackExtrema

/-! Interpret the integer output of the charged oracle on the original
rational payoff table. Both common strategy denominators and the two
denominators formed after extremum selection are strictly positive. -/

namespace Feedback.ApproximateEncodedOracle
open ApproximateLP ApproximateCache ApproximateReadback ApproximateMeter ApproximatePrimitives
open EncodedExtremaCost Finset
variable {m n : ℕ}

structure Represents {A : Fin m → Fin n → ℚ} {ε : ℚ}
    (out : Output m n) (z : Certificate A ε) : Prop where
  rowDen_pos : 0 < out.rowDen
  colDen_pos : 0 < out.colDen
  lowerDen_pos : 0 < out.lower.2
  upperDen_pos : 0 < out.upper.2
  row : ∀ i : Fin m, rat (out.rowNumerators[i], out.rowDen) = z.x i
  col : ∀ j : Fin n, rat (out.colNumerators[j], out.colDen) = z.y j
  lower : rat out.lower = z.lower
  upper : rat out.upper = z.upper

private theorem payoff_den_pos (A : Fin m → Fin n → ℚ) (w : Fin n → ℤ) (i : Fin m) :
    0 < ((EncodedReadout.rows A w)[i]).1.2 := by
  have h := EncodedReadout.read_den_pos (EncodedReadout.terms (A i) w) (by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (A i j).den_pos)
  simpa only [EncodedReadout.rows, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
    EncodedReadout.metered_value] using h

private theorem scaled_value (z : Frac) (W : ℤ) :
    rat (z.1, (op .mul z.2 W).value) = fraction z W := by
  simp [rat, fraction, op_value, eval]

variable [NeZero m] [NeZero n]

/-- Equality of the integer scan's selected payoffs with the lower and
upper bounds of the cached certificate. No uniqueness of an extremizer
is needed. -/
theorem solve_correct (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    Represents (solve A N).value (solveCached A N hN ha) := by
  rw [solve_value]
  let c := finalCache A N
  let T := m*(6*N)^2
  let a := (arrays A c T).value
  let rp := fun i : Fin m => (a.rowPay[i]).1
  let cp := fun j : Fin n => (a.colPay[j]).1
  let hi := (runPos .maximum rp).winner
  let lo := (runPos .minimum cp).winner
  have hm : 0 < m := NeZero.pos m
  have hT : 0 < T := by dsimp [T]; positivity
  have hc : 0 < c.denominator := by
    change 0 < (finalCache A N).denominator
    rw [finalCache_eq]
    exact den_pos _ _
  have hrow : 0 < a.rowDen := mul_pos hc (by exact_mod_cast hT)
  have hcol : 0 < a.colDen := by change 0 < (T : ℤ); exact_mod_cast hT
  have hp (i : Fin m) : 0 < (rp i).2 := payoff_den_pos A (fun j => c.counts[j]) i
  have hq (j : Fin n) : 0 < (cp j).2 := payoff_den_pos (fun j i => A i j) (fun i => c.numerators[i]) j
  obtain ⟨i, hhi⟩ := runPos_mem .maximum rp
  obtain ⟨j, hlo⟩ := runPos_mem .minimum cp
  have hpos_hi : 0 < hi.2 := by
    change 0 < (runPos .maximum rp).winner.2
    rw [hhi]
    exact hp i
  have hpos_lo : 0 < lo.2 := by
    change 0 < (runPos .minimum cp).winner.2
    rw [hlo]
    exact hq j
  refine ⟨hrow, hcol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (lo.2 : ℤ) * a.rowDen
    exact mul_pos (by exact_mod_cast hpos_lo) hrow
  · change 0 < (hi.2 : ℤ) * a.colDen
    exact mul_pos (by exact_mod_cast hpos_hi) hcol
  · intro k
    change (c.numerators[k] : ℚ) / ((c.denominator*(T : ℤ) : ℤ) : ℚ) = (readX c T)[k]
    simp [readX]
  · intro k
    change (c.counts[k] : ℚ) / ((T : ℤ) : ℚ) = (readY c T)[k]
    simp [readY]
  · have point (k : Fin n) : fraction (cp k) a.rowDen = ∑ i', (readX c T)[i'] * A i' k := by
      simpa only [cp, a, readX, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Int.cast_mul, Int.cast_natCast]
        using colPay_value A c hc hT k
    calc
      _ = fraction lo a.rowDen := scaled_value lo a.rowDen
      _ = univ.inf' univ_nonempty (fun k => fraction (cp k) a.rowDen) :=
        ReadbackExtrema.min_fraction cp a.rowDen hrow hq
      _ = _ := congrArg (fun f : Fin n → ℚ => univ.inf' univ_nonempty f) (funext point)
  · have point (k : Fin m) : fraction (rp k) a.colDen = ∑ j', A k j' * (readY c T)[j'] := by
      simpa only [rp, a, readY, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] using rowPay_value A c hT k
    calc
      _ = fraction hi a.colDen := scaled_value hi a.colDen
      _ = univ.sup' univ_nonempty (fun k => fraction (rp k) a.colDen) :=
        ReadbackExtrema.max_fraction rp a.colDen hcol hp
      _ = _ := congrArg (fun f : Fin m → ℚ => univ.sup' univ_nonempty f) (funext point)

#print axioms solve_correct

/-- Decode the raw output into the ordinary rational certificate interface.
The charged oracle returns unreduced fractions. This interpretation uses
Lean's rational division, whose normalization is outside the oracle ticks. -/
def certificate (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : Certificate A (1/(N : ℚ)) := by
  let out := (solve A N).value
  let x := fun i : Fin m => rat (out.rowNumerators[i], out.rowDen)
  let y := fun j : Fin n => rat (out.colNumerators[j], out.colDen)
  let ref := solveCached A N hN ha
  have h := solve_correct A N hN ha
  have hx : x = ref.x := funext h.row
  have hy : y = ref.y := funext h.col
  refine ⟨x, y, ?_, ?_, ?_, ?_, rat out.lower, rat out.upper, ?_, ?_, ?_⟩
  · rw [hx]
    exact ref.x_nonneg
  · rw [hx]
    exact ref.x_sum
  · rw [hy]
    exact ref.y_nonneg
  · rw [hy]
    exact ref.y_sum
  · rw [hy, h.upper]
    exact ref.primal
  · rw [hx, h.lower]
    exact ref.dual
  · rw [h.lower, h.upper]
    exact ref.gap

omit [NeZero m] [NeZero n] in
private theorem certificate_ext {A : Fin m → Fin n → ℚ} {ε : ℚ}
    (z w : Certificate A ε) (hx : z.x = w.x) (hy : z.y = w.y)
    (hl : z.lower = w.lower) (hu : z.upper = w.upper) : z = w := by
  cases z
  cases w
  simp_all

theorem certificate_eq_cached (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    certificate A N hN ha = solveCached A N hN ha := by
  have h := solve_correct A N hN ha
  exact certificate_ext _ _ (funext h.row) (funext h.col) h.lower h.upper

theorem certificate_eq_solve (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    certificate A N hN ha = ApproximateLP.solve A N hN ha :=
  (certificate_eq_cached A N hN ha).trans (solveCached_eq_solve A N hN ha)

#print axioms certificate_eq_solve

end Feedback.ApproximateEncodedOracle
