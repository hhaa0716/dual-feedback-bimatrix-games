import OccFrozen
import OccKernel

/-! A normalized positive sum over elapsed times is a linear average on all
bounded, possibly signed signals. This includes the signed security drift.
Uniform and nonuniform mixtures retain the same laws. -/

noncomputable section
open scoped BigOperators
namespace Feedback.OccKernel
open OccFrozen

theorem lag_summable {p : ℕ → ℝ} (hpos : ∀ i, 0 ≤ p i) (hp : Summable p)
    {f : Signal} (hf : Bounded f) (n : ℕ) :
    Summable (fun d => p d * f (n + (d+1))) := by
  obtain ⟨b,hb⟩ := hf
  apply Summable.of_norm_bounded (hp.mul_right b)
  intro d
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos d)]
  exact mul_le_mul_of_nonneg_left (hb _) (hpos d)

theorem lag_average {p : ℕ → ℝ} (hpos : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    IsAverage (fun (f : Signal) n => ∑' d, p d * f (n + (d+1))) := by
  constructor
  · intro r n
    simpa only [one_mul] using (hs.mul_right r).tsum_eq
  · intro f g hf hg n
    simp only [mul_add]
    exact (lag_summable hpos hs.summable hf n).tsum_add (lag_summable hpos hs.summable hg n)
  · intro r f _ n
    simp only [mul_left_comm _ r, tsum_mul_left]
  · intro f g hf hg hfg n
    exact (lag_summable hpos hs.summable hf n).tsum_le_tsum
      (fun d => mul_le_mul_of_nonneg_left (hfg _) (hpos d))
      (lag_summable hpos hs.summable hg n)

theorem uniform_average {K : ℕ} [NeZero K] (G : Fin K → LagKernel)
    (hG : ∀ i, IsAverage (G i)) : IsAverage (uniformKernel G) := by
  constructor
  · intro r n
    simpa only [uniformKernel, fun i => (hG i).const r n] using meanRank_const (K := K) r
  · intro f g hf hg n
    simp only [uniformKernel, fun i => (hG i).add hf hg n, meanRank_add]
  · intro r f hf n
    simp only [uniformKernel, meanRank, fun i => (hG i).smul r hf n, ← Finset.mul_sum, mul_div_assoc]
  · intro f g hf hg hfg n
    exact meanRank_mono fun i => (hG i).mono hf hg hfg n

theorem weighted_average {K : ℕ} (G : Fin K → LagKernel)
    (hG : ∀ i, IsAverage (G i)) (μ : Fin K → ℝ)
    (hpos : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) : IsAverage (weightedKernel μ G) := by
  constructor
  · intro r n
    simp only [weightedKernel, fun i => (hG i).const r n, ← Finset.sum_mul, hμ, one_mul]
  · intro f g hf hg n
    simp only [weightedKernel, fun i => (hG i).add hf hg n, mul_add, Finset.sum_add_distrib]
  · intro r f hf n
    simp only [weightedKernel, fun i => (hG i).smul r hf n, mul_left_comm _ r, ← Finset.mul_sum]
  · intro f g hf hg hfg n
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hG i).mono hf hg hfg n) (hpos i)

end Feedback.OccKernel
