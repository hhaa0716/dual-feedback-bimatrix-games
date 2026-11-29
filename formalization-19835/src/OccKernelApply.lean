import OccKernelPhysical
import OccKernelFiniteMix
import OccKernelGeom
import OccKernelRate
import OccKernelRank

/-! Joint estimates for the kernel of the actual long or short clock. -/

namespace Feedback.OccKernel
noncomputable section

private def pairRate (c : Clock) (i j : Fin c.K) : ℝ :=
  min (rate c.h i.val) (rate c.h j.val) / max (rate c.h i.val) (rate c.h j.val)

private theorem min_rate_max (c : Clock) (i j : Fin c.K) :
    min (rate c.h i.val) (rate c.h j.val) = rate c.h (max i j).val := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, min_eq_right (rate_antitone c.h_pos (show i.val ≤ j.val from h))]
  · rw [max_eq_left h, min_eq_left (rate_antitone c.h_pos (show j.val ≤ i.val from h))]

private theorem G_pair (c : Clock) (i j : Fin c.K) (f : Signal) (hf : UnitSignal f) (n : ℕ) :
    |G c i (G c j f) n - G c (max i j) f n| ≤ pairRate c i j := by
  unfold G pairRate
  rw [← min_rate_max]
  exact geom_pair (rate_pos c.h_pos i.val) (rate_le_one c.h_pos c.h_le_one i.val)
    (rate_pos c.h_pos j.val) (rate_le_one c.h_pos c.h_le_one j.val) hf n

private theorem rate_mean (c : Clock) (i : Fin c.K) :
    meanRank (pairRate c i) ≤ errUnit c := by
  unfold meanRank pairRate errUnit rate
  simpa only [min_comm, max_comm]
    using rateRatio_uniform c.K c.h c.h_pos i

theorem geom_merge (c : Clock) (f : Signal) (hf : UnitSignal f) (k n : ℕ) (i : Fin c.K) :
    |G c i ((W c)^[k] f) n - maxTransition^[k] (fun j => G c j f n) i|
      ≤ (k:ℝ)*errUnit c := by
  let _ : NeZero c.K := ⟨c.K_pos.ne'⟩
  exact merge_bound (G c) (pairRate c) (errUnit c) (G_unit c) (physical_meanRank c)
    (G_pair c) (rate_mean c) f hf k n i

theorem tail_iterate_le (c : Clock) (f : Signal) (hf : UnitSignal f) (k n : ℕ) :
    M c ((W c)^[k] f) n ≤ (1+(k:ℝ)/6)*M c f n + (k:ℝ)*errUnit c := by
  let _ : NeZero c.K := ⟨c.K_pos.ne'⟩
  have h := weighted_merge_bound (G c) (pairRate c) (errUnit c) (G_unit c)
    (physical_meanRank c) (G_pair c) (rate_mean c) (Occ35.tailMass c) (Occ35.tailMass_nonneg c)
    (Occ35.tailMass_sum c) f hf k n
  have hr := tail_maxTransition_le c (fun i => G c i f n)
    (fun i => (G_unit c i f hf n).1) k
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans h)).trans (add_le_add hr le_rfl)

/-- A bounded nonnegative excess can be measured in its original units. -/
theorem tail_iterate_le_scaled (c : Clock) (f : Signal) {b : ℝ} (hb : 0 < b)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ b) (k n : ℕ) :
    M c ((W c)^[k] f) n ≤ (1+(k:ℝ)/6)*M c f n + b*(k:ℝ)*errUnit c := by
  let d : Signal := fun t => f t / b
  have hd : UnitSignal d :=
    fun t => ⟨div_nonneg (hf t).1 hb.le, (div_le_one hb).mpr (hf t).2⟩
  have hfd : (fun t => b*d t) = f := by
    funext t
    dsimp only [d]
    exact mul_div_cancel₀ (f t) hb.ne'
  have h := mul_le_mul_of_nonneg_left (tail_iterate_le c d hd k n) hb.le
  rw [← M_smul c b ((W c)^[k] d), ← W_iterate_smul, hfd] at h
  have hM := M_smul c b d n
  rw [hfd] at hM
  rw [hM]
  linarith only [h]

end
end Feedback.OccKernel
