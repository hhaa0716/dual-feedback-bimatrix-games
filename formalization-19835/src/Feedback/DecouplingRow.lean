import Feedback.Kernel
import Feedback.DecouplingPair

/-! Finite geometric-scale collapse of the row kernel in Step 3. The
weights may be chosen separately at each observation time. -/
open MeasureTheory Set
open scoped BigOperators Interval
noncomputable section
namespace Feedback.Decoupling

/-- Ordered cross-scale mass, in units of the slower scale. -/
def ray (i j : ℕ) : ℝ := if i < j then 4*(1/64:ℝ)^(j-i) else 0

private theorem ray_sum (K : ℕ) (i : Fin K) : (∑ j : Fin K, ray i.val j.val) ≤ 4/63 := by
  rw [Fin.sum_univ_eq_sum_range]
  let N := K - (i.val+1)
  have hK : i.val+1+N=K := by have := i.isLt; dsimp [N]; omega
  rw [show Finset.range K = Finset.range (i.val+1+N) from congrArg Finset.range hK.symm,
    Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range (i.val+1), ray i.val j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    simp [ray, show ¬i.val < j by omega]
  have ht (j : ℕ) : ray i.val (i.val+1+j) = (4/64:ℝ)*(1/64:ℝ)^j := by
    rw [ray, if_pos (by omega), show i.val+1+j-i.val = j+1 by omega, pow_succ]
    ring
  rw [hz, zero_add]
  simp only [ht, ← Finset.mul_sum]
  have hg := geom_sum_mul_neg (1/64:ℝ) N
  have hp : (0:ℝ) ≤ (1/64:ℝ)^N := by positivity
  linarith only [hg, hp]

/-- The diagonal contributes K, and each strict half of the scale square
contributes at most 4K/63, irrespective of the number of scales. -/
theorem pair_majorant_sum (K : ℕ) :
    (∑ i : Fin K, ∑ j : Fin K, ((if i = j then (1:ℝ) else 0) +
       ray i.val j.val + ray j.val i.val)) ≤ (K:ℝ)*(1+8/63) := by
  have hr : (∑ i : Fin K, ∑ j : Fin K, ray i.val j.val) ≤ (K:ℝ)*(4/63) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin K) _ => ray_sum K i)
  have ht : (∑ i : Fin K, ∑ j : Fin K, ray j.val i.val) ≤ (K:ℝ)*(4/63) := by
    rw [Finset.sum_comm]
    exact hr
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith only [hr, ht]

/-- Keep the slower exponential in an off-diagonal pair. Diagonal pairs
are accounted for entirely in the error. -/
def slower {K : ℕ} (d : Fin K → ℝ) (i j : Fin K) : ℝ :=
  (if i < j then d j else 0) + (if j < i then d i else 0)

def prefixWeight {K : ℕ} (w : Fin K → ℝ) (j : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.filter (· < j), w i) + (j.val:ℝ)*w j

theorem slower_sum {K : ℕ} (w d : Fin K → ℝ) :
    (∑ i, ∑ j, w i * slower d i j) = ∑ j, prefixWeight w j * d j := by
  classical
  have hfirst : (∑ i, ∑ j, w i*(if i < j then d j else 0)) =
      ∑ j, (∑ i ∈ Finset.univ.filter (· < j), w i)*d j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_mul, Finset.sum_filter, mul_ite, mul_zero, ite_mul, zero_mul]
  have hsecond : (∑ i, ∑ j, w i*(if j < i then d i else 0)) =
      ∑ i, ((i.val:ℝ)*w i)*d i := by
    apply Finset.sum_congr rfl
    intro i _
    have hset : (Finset.univ.filter (· < i)) = Finset.Iio i := by ext; simp
    simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.sum_const, hset,
      Fin.card_Iio, nsmul_eq_mul]
    ring
  simp only [slower, mul_add, Finset.sum_add_distrib, hfirst, hsecond,
    prefixWeight, add_mul]

private theorem weighted_sum_error {K : ℕ} (hK : 0 < K) {S : ℝ} (hS : 0 ≤ S)
    (w : Fin K → ℝ) (hw : ∀ i, |w i| ≤ 3) (e : Fin K → Fin K → ℝ → ℝ)
    (he : ∀ i j, Continuous (e i j))
    (hL : ∀ i j, (∫ u in (0:ℝ)..S, |e i j u|) ≤
      (if i=j then (1:ℝ) else 0) + ray i.val j.val + ray j.val i.val) :
    (∫ u in (0:ℝ)..S, |(∑ i, ∑ j, w i*e i j u)/(K:ℝ)^2|) ≤ 4/(K:ℝ) := by
  let major := fun (i j : Fin K) =>
    (if i=j then (1:ℝ) else 0) + ray i.val j.val + ray j.val i.val
  have hcoef : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hei (i j : Fin K) : Continuous (fun u => 3*|e i j u|) := continuous_const.mul (he i j).abs
  have heis (i : Fin K) : Continuous (fun u => ∑ j, 3*|e i j u|) :=
    continuous_finsetSum _ (fun j _ => hei i j)
  have outer := intervalIntegral.integral_mono_on (μ := volume) hS
    (f := fun u => |(∑ i, ∑ j, w i*e i j u)/(K:ℝ)^2|)
    (g := fun u => (∑ i, ∑ j, 3*|e i j u|)/(K:ℝ)^2)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  have hab (u : ℝ) : |∑ i, ∑ j, w i*e i j u| ≤ ∑ i, ∑ j, 3*|e i j u| := calc
    _ ≤ ∑ i, |∑ j, w i*e i j u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _))
  have bound := outer (fun u _ => by
    rw [abs_div, abs_of_nonneg (sq_nonneg (K:ℝ))]
    exact div_le_div_of_nonneg_right (hab u) (sq_nonneg _))
  have hsimp (i : Fin K) : (∫ u in (0:ℝ)..S, ∑ j, 3*|e i j u|) =
      ∑ j, 3*(∫ u in (0:ℝ)..S, |e i j u|) := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hei i j).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun i _ => (heis i).intervalIntegrable _ _)] at bound
  simp_rw [hsimp] at bound
  refine bound.trans ?_
  have hnum : (∑ i, ∑ j, 3*(∫ u in (0:ℝ)..S, |e i j u|)) ≤
      3 * ((K:ℝ)*(1+8/63)) := calc
    _ ≤ ∑ i, ∑ j, 3*major i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun j _ => mul_le_mul_of_nonneg_left (hL i j) (by norm_num)
    _ = 3*∑ i, ∑ j, major i j := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_majorant_sum _) (by norm_num)
  apply (div_le_iff₀ (sq_pos_of_pos hcoef)).mpr
  have hc : 4/(K:ℝ) * (K:ℝ)^2 = 4*(K:ℝ) := by field_simp
  rw [hc]
  exact hnum.trans (by linarith only [hcoef])

def scaleDensity (i : ℕ) : ℝ → ℝ := density ((1/64:ℝ)^i)

def scalePair (i j : ℕ) : ℝ → ℝ := pair ((1/64:ℝ)^i) ((1/64:ℝ)^j)

def pairResidual {K : ℕ} (i j : Fin K) (u : ℝ) : ℝ :=
  slower (fun r : Fin K => scaleDensity r.val u) i j - scalePair i.val j.val u

private theorem pairResidual_cont {K : ℕ} (i j : Fin K) :
    Continuous (pairResidual i j) := by
  unfold pairResidual slower scaleDensity scalePair
  split_ifs <;> apply Continuous.sub _ (continuous_pair ..) <;>
    apply Continuous.add <;> first | exact continuous_density _ | exact continuous_const

private theorem pairResidual_majorant {K : ℕ} (i j : Fin K) {S : ℝ} (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, |pairResidual i j u|) ≤
      (if i=j then (1:ℝ) else 0) + ray i.val j.val + ray j.val i.val := by
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [pairResidual, slower, scaleDensity, scalePair, ray, h, h.ne,
      not_lt_of_ge h.le, show i.val < j.val from h, not_lt_of_ge (show i.val ≤ j.val from h.le)]
      using scale_pair_error (i := i.val) (j := j.val) h hS
  · simpa [pairResidual, slower, scalePair, ray] using
      diagonal_integral (α := (1/64:ℝ)^i.val) (by positivity) hS
  · have hp (u : ℝ) : pair ((1/64:ℝ)^j.val) ((1/64:ℝ)^i.val) u =
        pair ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) u := pair_comm ..
    have hpair := scale_pair_error (i := j.val) (j := i.val) h hS
    simp_rw [hp] at hpair
    simpa [pairResidual, slower, scaleDensity, scalePair, ray, h, h.ne',
      not_lt_of_ge h.le, show j.val < i.val from h, not_lt_of_ge (show j.val ≤ i.val from h.le)]
      using hpair

def weightedRowResidual {K : ℕ} (w : Fin K → ℝ) (u : ℝ) : ℝ :=
  (∑ i, ∑ j, w i * pairResidual i j u)/(K:ℝ)^2

theorem weightedRowResidual_continuous {K : ℕ} (w : Fin K → ℝ) :
    Continuous (weightedRowResidual w) :=
  (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (pairResidual_cont i j)))).div_const _

/-- Joint continuity for observation-dependent continuous gates. -/
theorem weightedRowResidual_continuous_joint {K : ℕ} (w : Fin K → ℝ → ℝ)
    (hw : ∀ i, Continuous (w i)) :
    Continuous (fun p : ℝ × ℝ => weightedRowResidual (fun i => w i p.1) (p.1-p.2)) :=
  (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    ((hw i).comp continuous_fst).mul
      ((pairResidual_cont i j).comp (continuous_fst.sub continuous_snd))))).div_const _

/-- Joint measurability when weights depend on the observation time. -/
theorem weightedRowResidual_measurable {K : ℕ} (w : Fin K → ℝ → ℝ)
    (hw : ∀ i, Measurable (w i)) :
    Measurable (fun p : ℝ × ℝ => weightedRowResidual (fun i => w i p.1) (p.1-p.2)) :=
  (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    ((hw i).comp measurable_fst).mul
      ((pairResidual_cont i j).measurable.comp (measurable_fst.sub measurable_snd))))).div_const _

/-- Full weighted row-kernel residual, for any frozen observation-time gate. -/
theorem weightedRowResidual_integral {K : ℕ} (hK : 0 < K)
    (w : Fin K → ℝ) (hw : ∀ i, |w i| ≤ 3) {S : ℝ} (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, |weightedRowResidual w u|) ≤ 4/(K:ℝ) :=
  weighted_sum_error hK hS w hw _ pairResidual_cont (fun i j => pairResidual_majorant i j hS)

/-- The row-convolution contribution in physical source time at a fixed
observation, including the factor 3a(t)/4 from the actual comparison. -/
theorem rowResidual_source_bound {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ)
    (hw : ∀ i, |w i| ≤ 3) {a t : ℝ} (ha : a ∈ Icc 0 4) (ht : 0 ≤ t) :
    (∫ v in (0:ℝ)..t, |(3/4)*a*weightedRowResidual w (t-v)|) ≤ 12/(K:ℝ) := by
  simp_rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4), abs_of_nonneg ha.1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => |weightedRowResidual w u|),
    sub_self, sub_zero]
  calc
    _ ≤ ((3/4)*a)*(4/(K:ℝ)) := mul_le_mul_of_nonneg_left (weightedRowResidual_integral hK w hw ht)
      (mul_nonneg (by norm_num) ha.1)
    _ ≤ 3*(4/(K:ℝ)) := mul_le_mul_of_nonneg_right (by linarith [ha.2]) (by positivity)
    _ = _ := by ring

theorem rowResidual_mean_bound {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ → ℝ)
    (hw : ∀ i t, |w i t| ≤ 3) (a : ℝ → ℝ) (ha : ∀ t, a t ∈ Icc 0 4)
    {S : ℝ} (hS : 0 < S) :
    (∫ t in (0:ℝ)..S, ∫ v in (0:ℝ)..t,
      |(3/4)*a t*weightedRowResidual (fun i => w i t) (t-v)|)/S ≤ 12/(K:ℝ) := by
  rw [intervalIntegral.integral_of_le hS.le]
  apply (div_le_iff₀ hS).mpr
  calc
    _ ≤ ∫ _t in Ioc (0:ℝ) S, 12/(K:ℝ) := by
      apply integral_mono_of_nonneg _ (by simp) _
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact intervalIntegral.integral_nonneg ht.1.le fun v _ => abs_nonneg _
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact rowResidual_source_bound hK _ (fun i => hw i t) (ha t) ht.1.le
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc]; simp [max_eq_left hS.le, mul_comm]

def densityBank {K : ℕ} (w : Fin K → ℝ) (u : ℝ) : ℝ :=
  (∑ i, w i * scaleDensity i.val u)/(K:ℝ)

def rowCoeff {K : ℕ} (w : Fin K → ℝ) (i : Fin K) : ℝ :=
  w i - 3/(4*(K:ℝ)) * prefixWeight w i

private theorem bank_convolution {K : ℕ} (w : Fin K → ℝ) (u : ℝ) :
    (∫ v in (0:ℝ)..u, densityBank w (u-v) * densityBank (fun _ : Fin K => 1) v) =
      (∑ i, ∑ j : Fin K, w i*scalePair i.val j.val u)/(K:ℝ)^2 := by
  let H (i j : Fin K) (v : ℝ) := w i*(scaleDensity i.val (u-v)*scaleDensity j.val v)
  have hc (i j : Fin K) : Continuous (H i j) := continuous_const.mul
    (((continuous_density _).comp (continuous_const.sub continuous_id)).mul (continuous_density _))
  have hconv (v : ℝ) : densityBank w (u-v)*densityBank (fun _ : Fin K => 1) v =
      (∑ i, ∑ j, H i j v)/(K:ℝ)^2 := by
    simp only [densityBank, one_mul, div_mul_div_comm, sq]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, H, mul_assoc]
    exact Finset.sum_comm
  simp_rw [hconv]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun i _ => (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
  apply congrArg (fun q : ℝ => q/(K:ℝ)^2)
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul _ _

/-- Exact finite-scale decomposition of the observation-time row kernel.
The convolution on the left uses the original weighted exponential mixture. -/
theorem rowKernel_eq {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ) (u : ℝ) :
    densityBank w u - (3/4) * (∫ v in (0:ℝ)..u,
      densityBank w (u-v) * densityBank (fun _ : Fin K => 1) v) =
      densityBank (rowCoeff w) u + (3/4)*weightedRowResidual w u := by
  have h0 : (K:ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have her : weightedRowResidual w u =
      ((∑ i, prefixWeight w i * scaleDensity i.val u) -
        ∑ i, ∑ j : Fin K, w i*scalePair i.val j.val u)/(K:ℝ)^2 := by
    simp only [weightedRowResidual, pairResidual, mul_sub, Finset.sum_sub_distrib, slower_sum]
  have hrow : densityBank (rowCoeff w) u =
      ((∑ i, w i * scaleDensity i.val u) - 3/(4*(K:ℝ))*
        (∑ i, prefixWeight w i * scaleDensity i.val u))/(K:ℝ) := by
    simp only [densityBank, rowCoeff, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [bank_convolution, her, hrow, densityBank]
  field_simp
  ring

end Feedback.Decoupling
