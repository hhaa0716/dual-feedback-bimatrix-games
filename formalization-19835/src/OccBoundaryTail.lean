import OccBoundaryGeom
import OccBoundaryMass
import OccKernelPhysical

noncomputable section
open scoped BigOperators
namespace Feedback.OccBoundary

/-- Exact boundary probability for one randomly chosen branch of the
slow-tail observation. The bound includes the mass of the slowest 32
branches, whose decay time can exceed the time elapsed. -/
theorem outer_raw {c : Clock} {t : ℕ} (ht : SlowWarmup.P c ≤ t) :
    (∑ i : Fin c.K, Occ35.tailMass c i *
      (∑' d : ℕ, rate c.h i.val * (1-rate c.h i.val)^d * invalid t (0+(d+1)))) ≤
      1/(10:ℝ)^16 + 192/(c.K:ℝ) := by
  simp_rw [invalid_eq_lt]
  apply weight_profile
  · intro i hi
    let p := rate c.h i.val
    have hp : 0 < p := rate_pos c.h_pos _
    have h1 : p ≤ 1 := rate_le_one c.h_pos c.h_le_one _
    change (∑' d : ℕ, p*(1-p)^d * (if t<0+(d+1) then 1 else 0)) ≤ _
    rw [geometric_tail hp h1 t]
    refine (geometric_markov hp.le h1 t).trans ?_
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [retained_time ht i hi]
  · intro i
    let p := rate c.h i.val
    have hp : 0 < p := rate_pos c.h_pos _
    have h1 : p ≤ 1 := rate_le_one c.h_pos c.h_le_one _
    change (∑' d : ℕ, p*(1-p)^d * (if t<0+(d+1) then 1 else 0)) ≤ _
    rw [geometric_tail hp h1 t]
    exact pow_le_one₀ (by linarith) (by linarith)

theorem boundary_error (c : Clock) {k : ℕ} (hk : k ≤ 33) :
    (1 + (k:ℝ)/6)*(1/(10:ℝ)^16 + 192/(c.K:ℝ)) +
      (k:ℝ) * (65 / (63*(c.K:ℝ))) ≤ 1/(10:ℝ)^14 := by
  have hk' : (k:ℝ) ≤ 33 := by exact_mod_cast hk
  calc
    _ ≤ (1 + (33:ℝ)/6)*(1/(10:ℝ)^16 + 192/(c.K:ℝ)) +
        33 * (65 / (63*(c.K:ℝ))) := by gcongr
    _ ≤ _ := by cases c <;> norm_num [Clock.K]

open OccKernel

theorem outer_invalid_le {c : Clock} {t : ℕ} (ht : SlowWarmup.P c ≤ t) :
    M c (invalid t) 0 ≤ 1/(10:ℝ)^16 + 192/(c.K:ℝ) :=
  outer_raw ht

theorem boundary_bound_of_collapse {c : Clock} {t k : ℕ} (ht : SlowWarmup.P c ≤ t)
    (hk : k ≤ 33)
    (hdom : M c ((W c)^[k] (invalid t)) 0 ≤
      (1+(k:ℝ)/6)*M c (invalid t) 0 + (k:ℝ)*errUnit c) :
    M c ((W c)^[k] (invalid t)) 0 ≤ 1/(10:ℝ)^14 := by
  refine hdom.trans (le_trans ?_ (boundary_error c hk))
  exact add_le_add_left (mul_le_mul_of_nonneg_left (outer_invalid_le ht) (by positivity)) _

end Feedback.OccBoundary
