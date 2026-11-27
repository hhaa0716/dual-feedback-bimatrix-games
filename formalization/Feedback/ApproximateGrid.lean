import Feedback.ClockRational
import Feedback.Matrix
import Feedback.AlgorithmExit
import Mathlib.Data.Rat.Floor

/-! Executable clock and largest-remainder update over the rationals.
Agreements with the real model hold for each coordinate, including ties.
All schedule identities are symbolic in the number of filters. -/

namespace Feedback.ApproximateGrid
open scoped BigOperators

abbrev qK (c : Clock) : ℕ := c.K
abbrev qT := ClockRational.stepCount
abbrev qD := ClockRational.gridDen

def qh (c : Clock) : ℚ := ((ClockRational.scaleNat c : ℚ) * 64^(qK c-1)) / qT c
def qrate (c : Clock) (k : ℕ) : ℚ := qh c * (1/64 : ℚ)^k

theorem qK_eq (c : Clock) : qK c = c.K := rfl
theorem qT_eq (c : Clock) : qT c = c.T := ClockRational.stepCount_eq c
theorem qD_eq (c : Clock) (m : ℕ) : qD c m = c.D m := ClockRational.gridDen_eq c m

theorem qh_cast (c : Clock) : ((qh c : ℚ) : ℝ) = c.h := by
  simp only [qh, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, ClockRational.scaleNat_cast, qT_eq, qK_eq, Clock.h, Clock.S]

theorem qrate_cast (c : Clock) (k : ℕ) : ((qrate c k : ℚ) : ℝ) = rate c.h k := by
  simp only [qrate, Rat.cast_mul, qh_cast, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, rate]

variable {m K : ℕ}

def qmix (p : ℚ) (x q : Fin m → ℚ) : Fin m → ℚ := fun i => (1-p)*x i+p*q i

def qanchor (a : Fin m → ℚ) (b : Fin K → Fin m → ℚ) : Fin m → ℚ :=
  fun i => a i / 4 + 3 / (4 * (K : ℚ)) * ∑ k, b k i

theorem qmix_cast (p : ℚ) (x q : Fin m → ℚ) :
    (fun i => (qmix p x q i : ℝ)) =
      mixRows (p : ℝ) (fun i => (x i : ℝ)) (fun i => (q i : ℝ)) := by
  funext i
  simp [qmix, mixRows]

theorem qanchor_cast (a : Fin m → ℚ) (b : Fin K → Fin m → ℚ) :
    (fun i => (qanchor a b i : ℝ)) =
      anchoredRows (fun i => (a i : ℝ)) (fun k i => (b k i : ℝ)) := by
  funext i
  simp [qanchor, anchoredRows]

def qcenter (c : Clock) (a : Fin m → ℚ) (b : ℕ → Fin m → ℚ) : Fin m → ℚ :=
  qanchor a (fun k : Fin (qK c) => b k.val)

theorem qcenter_cast (c : Clock) (a : Fin m → ℚ) (b : ℕ → Fin m → ℚ) :
    (fun i => (qcenter c a b i : ℝ)) =
    anchoredRows (fun i => (a i : ℝ)) (fun k : Fin c.K => fun i => (b k.val i : ℝ)) :=
  qanchor_cast a _

theorem mixed_cast_iff (x : Fin m → ℚ) :
    isRowMix (fun i => (x i : ℝ)) ↔ AlgorithmExit.mixed x := by
  simp [isRowMix, AlgorithmExit.mixed, ← Rat.cast_sum]
  intro _
  constructor <;> intro h <;> exact_mod_cast h

theorem qanchor_mixed {a : Fin m → ℚ} {b : Fin K → Fin m → ℚ} (hK : 0 < K)
    (ha : AlgorithmExit.mixed a) (hb : ∀ k, AlgorithmExit.mixed (b k)) :
    AlgorithmExit.mixed (qanchor a b) := by
  apply (mixed_cast_iff _).mp
  rw [qanchor_cast]
  exact rowMix_anchor hK ((mixed_cast_iff _).mpr ha) (fun k => (mixed_cast_iff _).mpr (hb k))

theorem qcenter_mixed (c : Clock) (a : Fin m → ℚ) (b : ℕ → Fin m → ℚ)
    (ha : AlgorithmExit.mixed a) (hb : ∀ k, AlgorithmExit.mixed (b k)) :
    AlgorithmExit.mixed (qcenter c a b) :=
  qanchor_mixed c.K_pos ha (fun k => hb k.val)

def qfloor (D : ℕ) (x : Fin m → ℚ) (i : Fin m) : ℕ := ⌊(D : ℚ) * x i⌋₊
def qleft (D : ℕ) (x : Fin m → ℚ) : ℕ := D - ∑ i, qfloor D x i
def qrem (D : ℕ) (x : Fin m → ℚ) (i : Fin m) : ℚ := (D : ℚ) * x i - qfloor D x i

/-- Descending fractional part, with increasing input index on a tie. -/
def qrank (D : ℕ) (x : Fin m → ℚ) : List (Fin m) :=
  (List.finRange m).mergeSort
    (fun i j => decide (qrem D x j < qrem D x i ∨ qrem D x j = qrem D x i ∧ i.val ≤ j.val))

def qindices (D : ℕ) (x : Fin m → ℚ) : Finset (Fin m) :=
  ((qrank D x).take (qleft D x)).toFinset

def qgrid (D : ℕ) (x : Fin m → ℚ) : Fin m → ℚ :=
  let chosen := qindices D x
  fun i => ((qfloor D x i + if i ∈ chosen then 1 else 0 : ℕ) : ℚ) / D

theorem qfloor_eq (D : ℕ) (x : Fin m → ℚ) (i : Fin m) :
    qfloor D x i = gridFloors D (fun k => (x k : ℝ)) i := by
  have he : (((D : ℚ) * x i : ℚ) : ℝ) = (D : ℝ) * (x i : ℝ) := by simp
  simp only [qfloor, gridFloors, ← he, ← Int.floor_toNat, Rat.floor_cast]

theorem qleft_eq (D : ℕ) (x : Fin m → ℚ) :
    qleft D x = gridLeft D (fun k => (x k : ℝ)) := by
  simp only [qleft, gridLeft, qfloor_eq]

theorem qrem_cast (D : ℕ) (x : Fin m → ℚ) (i : Fin m) :
    (qrem D x i : ℝ) = (D : ℝ) * (x i : ℝ) - gridFloors D (fun k => (x k : ℝ)) i := by
  simp only [qrem, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, qfloor_eq]

theorem qrank_eq (D : ℕ) (x : Fin m → ℚ) :
    qrank D x = rankedGridIndices D (fun k => (x k : ℝ)) := by
  simp only [qrank, rankedGridIndices, ← qrem_cast, Rat.cast_lt, Rat.cast_inj]

theorem qindices_eq (D : ℕ) (x : Fin m → ℚ) :
    qindices D x = roundedGridIndices D (fun k => (x k : ℝ)) := by
  simp only [qindices, roundedGridIndices, qrank_eq, qleft_eq]

theorem qgrid_cast (D : ℕ) (x : Fin m → ℚ) :
    (fun i => (qgrid D x i : ℝ)) = gridRow D (fun i => (x i : ℝ)) := by
  funext i
  simp only [qgrid, gridRow, gridCount, qfloor_eq, qindices_eq, Rat.cast_div, Rat.cast_natCast]

/-- One branch step for either fixed schedule. -/
def qstep (c : Clock) (k : ℕ) (x q : Fin m → ℚ) : Fin m → ℚ :=
  qgrid (qD c m) (qmix (qrate c k) x q)

theorem qstep_cast (c : Clock) (k : ℕ) (x q : Fin m → ℚ) :
    (fun i => (qstep c k x q i : ℝ)) =
    gridRow (c.D m) (mixRows (rate c.h k) (fun i => (x i : ℝ)) (fun i => (q i : ℝ))) := by
  unfold qstep
  rw [qgrid_cast, qD_eq, qmix_cast, qrate_cast]

theorem qgrid_mixed (D : ℕ) (hD : 0 < D) (x : Fin m → ℚ)
    (hx : isRowMix (fun i => (x i : ℝ))) : isRowMix (fun i => (qgrid D x i : ℝ)) := by
  rw [qgrid_cast]
  have h := largestRemainder_spec _ hD hx.1 hx.2
  exact ⟨h.2.2.1, h.2.1⟩

theorem qstep_mixed [NeZero m] (c : Clock) (k : ℕ) (x q : Fin m → ℚ)
    (hx : AlgorithmExit.mixed x) (hq : AlgorithmExit.mixed q) :
    AlgorithmExit.mixed (qstep c k x q) := by
  apply (mixed_cast_iff _).mp
  unfold qstep
  apply qgrid_mixed
  · rw [qD_eq]
    exact c.D_pos (NeZero.pos m)
  · rw [qmix_cast, qrate_cast]
    exact rowMix_mixture _ ⟨(rate_pos c.h_pos _).le, rate_le_one c.h_pos c.h_le_one _⟩
      ((mixed_cast_iff _).mpr hx) ((mixed_cast_iff _).mpr hq)

#print axioms qh_cast
#print axioms qstep_cast
#print axioms qgrid_mixed
#print axioms qstep_mixed

end Feedback.ApproximateGrid
