import OracleCost.EncodedExtremaCost
import Mathlib.Algebra.Order.GroupWithZero.Finset

/-! A positive common denominator can be restored after the encoded tournament. -/

namespace Feedback.ReadbackExtrema

open EncodedExtremaCost

theorem max_fraction {n : ℕ} [NeZero n] (f : Fin n → Frac) (W : ℤ)
    (hW : 0 < W) (hp : ∀ i, 0 < (f i).2) :
    ((runPos .maximum f).winner.1 : ℚ) / (((runPos .maximum f).winner.2 : ℚ) * W) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ((f i).1 : ℚ) / (((f i).2 : ℚ) * W)) := by
  let divide := OrderIso.divRight₀ (W : ℚ) (by exact_mod_cast hW)
  calc
    _ = value (runPos .maximum f).winner / (W : ℚ) := (div_div _ _ _).symm
    _ = _ := by
      rw [runPos_max f hp]
      simpa only [Function.comp_def, divide, OrderIso.divRight₀_apply, value, div_div] using
        (map_finset_sup' divide Finset.univ_nonempty (fun i => value (f i)))

theorem min_fraction {n : ℕ} [NeZero n] (f : Fin n → Frac) (W : ℤ)
    (hW : 0 < W) (hp : ∀ i, 0 < (f i).2) :
    ((runPos .minimum f).winner.1 : ℚ) / (((runPos .minimum f).winner.2 : ℚ) * W) =
      Finset.univ.inf' Finset.univ_nonempty (fun i => ((f i).1 : ℚ) / (((f i).2 : ℚ) * W)) := by
  let divide := OrderIso.divRight₀ (W : ℚ) (by exact_mod_cast hW)
  calc
    _ = value (runPos .minimum f).winner / (W : ℚ) := (div_div _ _ _).symm
    _ = _ := by
      rw [runPos_min f hp]
      simpa only [Function.comp_def, divide, OrderIso.divRight₀_apply, value, div_div] using
        (map_finset_inf' divide Finset.univ_nonempty (fun i => value (f i)))

#print axioms max_fraction
#print axioms min_fraction

end Feedback.ReadbackExtrema
