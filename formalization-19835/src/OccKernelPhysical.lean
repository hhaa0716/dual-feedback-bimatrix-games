import OccKernelDef
import OccDensityWeights

/-! The three lag expectations use the actual clock, its geometric branch
rates and the integrated slow-tail cell probabilities. -/

namespace Feedback.OccKernel

noncomputable section

abbrev G (c : Clock) (i : Fin c.K) : LagKernel := geom (rate c.h i.val)
abbrev W (c : Clock) : LagKernel := uniformKernel (G c)
abbrev M (c : Clock) : LagKernel := weightedKernel (Occ35.tailMass c) (G c)
def errUnit (c : Clock) : ℝ := 65 / (63*(c.K:ℝ))

theorem G_unit (c : Clock) (i : Fin c.K) (f : Signal) (hf : UnitSignal f) :
    UnitSignal (G c i f) := by
  exact geom_unit (rate_pos c.h_pos i.val) (rate_le_one c.h_pos c.h_le_one i.val) hf

theorem G_smul (c : Clock) (i : Fin c.K) (a : ℝ) (f : Signal) (n : ℕ) :
    G c i (fun t => a*f t) n = a*G c i f n := by
  unfold G geom
  simp only [mul_left_comm (rate c.h i.val * _) a, tsum_mul_left]

theorem W_smul (c : Clock) (a : ℝ) (f : Signal) :
    W c (fun t => a*f t) = fun t => a*W c f t :=
  uniformKernel_mul (G c) (G_smul c) a f

theorem W_iterate_smul (c : Clock) (a : ℝ) (f : Signal) (k : ℕ) :
    (W c)^[k] (fun t => a*f t) = fun t => a*((W c)^[k] f) t :=
  iterate_mul (W c) (W_smul c) a f k

theorem M_smul (c : Clock) (a : ℝ) (f : Signal) (n : ℕ) :
    M c (fun t => a*f t) n = a*M c f n :=
  weightedKernel_mul (G c) (G_smul c) (Occ35.tailMass c) a f n

end
end Feedback.OccKernel
