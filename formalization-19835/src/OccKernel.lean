import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Collapsing a succession of geometric backward kernels to its slowest rank.

The comparison is stated for any probability-preserving kernels with the
two explicit single-step estimates below. The geometric instantiation is
separate from this finite induction. All functions are functions of total
lag, so expressions also apply to a fixed outer time and a fixed column.
-/

namespace Feedback.OccKernel
open scoped BigOperators
noncomputable section

abbrev Signal := ℕ → ℝ
abbrev LagKernel := Signal → Signal
def UnitSignal (f : Signal) : Prop := ∀ n, 0 ≤ f n ∧ f n ≤ 1

def meanRank {K : ℕ} (f : Fin K → ℝ) : ℝ := (∑ j, f j) / (K : ℝ)
def uniformKernel {K : ℕ} (G : Fin K → LagKernel) (f : Signal) (n : ℕ) :=
  meanRank (fun j => G j f n)
def weightedKernel {K : ℕ} (μ : Fin K → ℝ) (G : Fin K → LagKernel)
    (f : Signal) (n : ℕ) := ∑ i, μ i * G i f n
def maxTransition {K : ℕ} (v : Fin K → ℝ) (i : Fin K) : ℝ :=
  meanRank (fun j => v (max i j))

theorem meanRank_mono {K : ℕ} {f g : Fin K → ℝ} (h : ∀ i, f i ≤ g i) :
    meanRank f ≤ meanRank g := by
  unfold meanRank
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem meanRank_const {K : ℕ} [NeZero K] (c : ℝ) :
    meanRank (fun _ : Fin K => c) = c := by
  simp [meanRank, mul_div_cancel_left₀, NeZero.ne K]

theorem meanRank_sub {K : ℕ} (f g : Fin K → ℝ) :
    meanRank f - meanRank g = meanRank (fun i => f i - g i) := by
  simp [meanRank, Finset.sum_sub_distrib, sub_div]

theorem meanRank_add {K : ℕ} (f g : Fin K → ℝ) :
    meanRank (fun i => f i + g i) = meanRank f + meanRank g := by
  simp [meanRank, Finset.sum_add_distrib, add_div]

theorem abs_meanRank_le {K : ℕ} (f : Fin K → ℝ) :
    |meanRank f| ≤ meanRank (fun i => |f i|) := by
  unfold meanRank
  rw [abs_div, show |(K:ℝ)| = (K:ℝ) from abs_of_nonneg (Nat.cast_nonneg K)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg K)

theorem uniformKernel_unit {K : ℕ} [NeZero K] {G : Fin K → LagKernel}
    (hG : ∀ i f, UnitSignal f → UnitSignal (G i f))
    {f : Signal} (hf : UnitSignal f) : UnitSignal (uniformKernel G f) := by
  intro n
  change 0 ≤ meanRank _ ∧ meanRank _ ≤ 1
  constructor
  · exact (meanRank_const (K:=K) 0).symm.le.trans
      (meanRank_mono fun i => (hG i f hf n).1)
  · exact (meanRank_mono fun i => (hG i f hf n).2).trans (meanRank_const (K:=K) 1).le

theorem uniformKernel_iterate_unit {K : ℕ} [NeZero K] {G : Fin K → LagKernel}
    (hG : ∀ i f, UnitSignal f → UnitSignal (G i f))
    (k : ℕ) {f : Signal} (hf : UnitSignal f) : UnitSignal ((uniformKernel G)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact uniformKernel_unit hG ih

theorem uniformKernel_mul {K : ℕ} (G : Fin K → LagKernel)
    (hG : ∀ i (a : ℝ) (f : Signal) n, G i (fun t => a*f t) n = a*G i f n)
    (a : ℝ) (f : Signal) :
    uniformKernel G (fun t => a*f t) = fun t => a*uniformKernel G f t := by
  funext n
  simp only [uniformKernel, meanRank, hG, ← Finset.mul_sum, mul_div_assoc]

theorem weightedKernel_mul {K : ℕ} (G : Fin K → LagKernel)
    (hG : ∀ i (a : ℝ) (f : Signal) n, G i (fun t => a*f t) n = a*G i f n)
    (μ : Fin K → ℝ) (a : ℝ) (f : Signal) (n : ℕ) :
    weightedKernel μ G (fun t => a*f t) n = a*weightedKernel μ G f n := by
  simp only [weightedKernel, hG, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem iterate_mul (H : LagKernel)
    (hH : ∀ (a : ℝ) (f : Signal), H (fun t => a*f t) = fun t => a*H f t)
    (a : ℝ) (f : Signal) (k : ℕ) :
    H^[k] (fun t => a*f t) = fun t => a*(H^[k] f) t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hH, Function.iterate_succ_apply']

/-- All preceding kernels may be collapsed to their greatest rank before
the next independent uniform rank is averaged. Each additional rank costs
at most one copy of the uniform one-step error. -/
theorem merge_bound {K : ℕ} [NeZero K] (G : Fin K → LagKernel)
    (err : Fin K → Fin K → ℝ) (δ : ℝ)
    (hG : ∀ i f, UnitSignal f → UnitSignal (G i f))
    (hlinear : ∀ i f, UnitSignal f → ∀ n,
      G i (uniformKernel G f) n = meanRank (fun j => G i (G j f) n))
    (hpair : ∀ i j f, UnitSignal f → ∀ n,
      |G i (G j f) n - G (max i j) f n| ≤ err i j)
    (hrate : ∀ i, meanRank (err i) ≤ δ)
    (f : Signal) (hf : UnitSignal f) (k n : ℕ) (i : Fin K) :
    |G i ((uniformKernel G)^[k] f) n -
      maxTransition^[k] (fun j => G j f n) i| ≤ (k : ℝ) * δ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f:=uniformKernel G),
        Function.iterate_succ_apply' (f:=maxTransition)]
    rw [hlinear i _ (uniformKernel_iterate_unit hG k hf)]
    unfold maxTransition
    rw [meanRank_sub]
    refine (abs_meanRank_le _).trans ?_
    calc
      _ ≤ meanRank (fun j => err i j + (k:ℝ) * δ) := by
        apply meanRank_mono
        intro j
        exact (abs_sub_le _ (G (max i j) ((uniformKernel G)^[k] f) n) _).trans
          (add_le_add (hpair i j _ (uniformKernel_iterate_unit hG k hf) n) (ih _))
      _ = meanRank (err i) + (k:ℝ) * δ := by rw [meanRank_add, meanRank_const]
      _ ≤ δ + (k:ℝ)*δ := add_le_add_left (hrate i) _
      _ = ((k+1:ℕ):ℝ)*δ := by push_cast; ring

theorem weighted_merge_bound {K : ℕ} [NeZero K] (G : Fin K → LagKernel)
    (err : Fin K → Fin K → ℝ) (δ : ℝ)
    (hG : ∀ i f, UnitSignal f → UnitSignal (G i f))
    (hlinear : ∀ i f, UnitSignal f → ∀ n,
      G i (uniformKernel G f) n = meanRank (fun j => G i (G j f) n))
    (hpair : ∀ i j f, UnitSignal f → ∀ n,
      |G i (G j f) n - G (max i j) f n| ≤ err i j)
    (hrate : ∀ i, meanRank (err i) ≤ δ)
    (μ : Fin K → ℝ) (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (f : Signal) (hf : UnitSignal f) (k n : ℕ) :
    |weightedKernel μ G ((uniformKernel G)^[k] f) n -
      ∑ i, μ i * maxTransition^[k] (fun j => G j f n) i| ≤ (k:ℝ)*δ := by
  unfold weightedKernel
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, μ i * ((k:ℝ)*δ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ i)]
      exact mul_le_mul_of_nonneg_left (merge_bound G err δ hG hlinear hpair hrate f hf k n i) (hμ i)
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

end
end Feedback.OccKernel
