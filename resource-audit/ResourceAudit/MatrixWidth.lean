import ResourceAudit.QueryLengthBounds
import Mathlib.Data.Nat.Log

/-! The bit-width passed to a value-oracle packet is computed from the
actual rational matrix. The two finite maxima also cover empty action
types, whose required exponent is zero. -/
namespace Feedback.MatrixWidth

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The smallest exponent B bounding each canonical numerator magnitude
and denominator by 2^B. Both finite maxima use zero on an empty index. -/
def width (M : ι → κ → ℚ) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j =>
    Nat.clog 2 (max (M i j).num.natAbs (M i j).den)

private theorem entry_le_iff (q : ℚ) (b : ℕ) :
    Nat.clog 2 (max q.num.natAbs q.den) ≤ b ↔ BasicSaddle.Fits b q := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), max_le_iff]
  constructor
  · rintro ⟨hN,hD⟩
    have h : ((q.num.natAbs : ℕ) : ℤ) ≤ (2:ℤ)^b := by exact_mod_cast hN
    exact ⟨by simpa only [Int.natCast_natAbs] using h, hD⟩
  · rintro ⟨hN,hD⟩
    rw [← Int.natCast_natAbs] at hN
    exact ⟨by exact_mod_cast hN, hD⟩

theorem width_le_iff (M : ι → κ → ℚ) (b : ℕ) :
    width M ≤ b ↔ ∀ i j, BasicSaddle.Fits b (M i j) := by
  simp only [width, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, entry_le_iff]

theorem fits (M : ι → κ → ℚ) : ∀ i j, BasicSaddle.Fits (width M) (M i j) :=
  (width_le_iff M _).mp le_rfl

theorem width_le (M : ι → κ → ℚ) {b : ℕ} (hM : ∀ i j, BasicSaddle.Fits b (M i j)) :
    width M ≤ b := (width_le_iff M _).mpr hM

end Feedback.MatrixWidth

namespace Feedback.QueryEncodingLength

/-- Replacing an externally known matrix bound by the minimal measured
exponent can only decrease the full-size cap for any prefix query. -/
theorem cap_mono (m n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    cap m n a ≤ cap m n b := by
  have he : BasicSaddle.exponent m n a ≤ BasicSaddle.exponent m n b := by
    simp only [BasicSaddle.exponent]
    gcongr
  have hw : width m n a ≤ width m n b := max_le_max hab he
  unfold cap wireSize
  gcongr

theorem measured_cap_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℚ)
    (m n : ℕ) {b : ℕ} (hM : ∀ i j, BasicSaddle.Fits b (M i j)) :
    cap m n (MatrixWidth.width M) ≤ cap m n b :=
  cap_mono m n (MatrixWidth.width_le M hM)

#print axioms Feedback.MatrixWidth.width_le_iff
#print axioms measured_cap_le

end Feedback.QueryEncodingLength
