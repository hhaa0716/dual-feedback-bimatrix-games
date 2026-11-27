import Feedback.Failure
import Feedback.TailIntegrals
import Feedback.ScaleCoefficients
import Feedback.PaperGate
import Mathlib.MeasureTheory.Function.Floor

/-! Exact prefix and suffix sums of the scale-step profile, including the
partial cell containing the evaluation point. Values at grid nodes may be
assigned either neighboring value without changing any integral. -/
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.ScaleIntegrals
noncomputable section

def node (K i : ℕ) : ℝ := (i:ℝ)/K
def extendByZero {K : ℕ} (A : Fin K → ℝ) (i : ℕ) : ℝ :=
  if h : i < K then A ⟨i,h⟩ else 0
def stepProfile {K : ℕ} (A : Fin K → ℝ) (x : ℝ) : ℝ :=
  extendByZero A (⌈x*K⌉₊-1)
def average {K : ℕ} (φ : ℝ → ℝ) (i : Fin K) : ℝ :=
  K * ∫ x in node K i.val..node K (i.val+1), φ x

def gate (f x : ℝ) : ℝ :=
  if x ≤ 2/3 then (3/4)*f else 3/(16*(1-3*x/4)^2)

theorem gate_measurable (f : ℝ) : Measurable (gate f) := by
  unfold gate
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem gate_bounds {f : ℝ} (hf : f ∈ Icc 0 2) {x : ℝ} (hx : x ∈ Icc 0 1) :
    gate f x ∈ Icc 0 3 := by
  unfold gate
  split_ifs
  · constructor <;> linarith [hf.1,hf.2]
  · have hr : 1/4 ≤ 1-3*x/4 := by linarith [hx.2]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hr 2
    constructor
    · positivity
    · apply (div_le_iff₀ (by nlinarith : 0 < 16*(1-3*x/4)^2)).mpr
      nlinarith

private theorem node_mono (K : ℕ) : Monotone (node K) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)

theorem average_gate_head {K : ℕ} (f : ℝ) (i : Fin K) (hi : node K (i.val+1) ≤ 2/3) :
    average (gate f) i = (3/4)*f := by
  have h := (Nat.cast_pos (α := ℝ).mpr (Fin.pos i)).ne'
  unfold average
  rw [intervalIntegral.integral_congr_Ioo_of_le (f := gate f) (node_mono K i.val.le_succ)
    (g := fun _ => (3/4)*f) (fun _ ht => if_pos (ht.2.le.trans hi))]
  simp [node, smul_eq_mul]
  field_simp
  ring

theorem average_gate_tail {K : ℕ} (f : ℝ) (i : Fin K) (hi : 2/3 ≤ node K i.val) :
    average (gate f) i =
      (K:ℝ)/4 * ((1-3*node K (i.val+1)/4)⁻¹-(1-3*node K i.val/4)⁻¹) := by
  let l := node K i.val
  let r := node K (i.val+1)
  let d := fun t : ℝ => 3/(16*(1-3*t/4)^2)
  have hlr : l ≤ r := node_mono K i.val.le_succ
  have hr : r ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Fin.pos i))).mpr (by exact_mod_cast i.isLt)
  have hn (t : ℝ) (ht : t ∈ uIcc l r) : 1-3*t/4 ≠ 0 := by
    rw [uIcc_of_le hlr] at ht
    linarith [ht.2]
  have hd : ContinuousOn d (uIcc l r) := by
    unfold d
    fun_prop (disch := intro t ht; positivity [sq_pos_of_ne_zero (hn t ht)])
  have deriv (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun y : ℝ => (1/4)*(1-3*y/4)⁻¹) (d t) t := by
    have hl := (((hasDerivAt_id t).const_mul 3).div_const 4).const_sub 1
    convert (hl.inv (hn t ht)).const_mul (1/4) using 1 <;>
      first | rfl | (simp only [d, id_eq]; field_simp [hn t ht]; ring)
  unfold average
  rw [intervalIntegral.integral_congr_Ioo_of_le (f := gate f) hlr (g := d)
    (fun t ht => if_neg (not_le.mpr (hi.trans_lt ht.1))),
    intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hd.intervalIntegrable]
  dsimp [l,r]
  ring

theorem step_eq_cell {K : ℕ} (A : Fin K → ℝ) (i : Fin K) {x : ℝ}
    (hx : x ∈ Ioc (node K i.val) (node K (i.val+1))) : stepProfile A x = A i := by
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have h₁ := (div_lt_iff₀ hK).mp hx.1
  have h₂ := (le_div_iff₀ hK).mp hx.2
  have he : ⌈x*K⌉₊ = i.val+1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr ⟨by simpa using h₁, h₂⟩
  rw [stepProfile, he, Nat.add_sub_cancel]
  simp [extendByZero]

private theorem step_eq {K : ℕ} (A : Fin K → ℝ) (i : Fin K) {x : ℝ}
    (hx : x ∈ Ioo (node K i.val) (node K (i.val+1))) : stepProfile A x = A i :=
  step_eq_cell A i ⟨hx.1,hx.2.le⟩

private theorem step_measurable {K : ℕ} (A : Fin K → ℝ) : Measurable (stepProfile A) :=
  (measurable_from_nat (f := fun k => extendByZero A (k-1))).comp
    ((measurable_id.mul_const (K:ℝ)).nat_ceil)

private theorem sum_over_cells {K m n : ℕ} (hn : n ≤ K) (f : Fin K → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => m ≤ i.val ∧ i.val < n), f i) =
      ∑ j ∈ Finset.Ico m n, extendByZero f j := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  · intro i hi j hj h
    exact Fin.ext h
  · intro b hb
    obtain ⟨hm,hb'⟩ := Finset.mem_Ico.mp hb
    exact ⟨⟨b,hb'.trans_le hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hb'⟩,rfl⟩
  · intro i _
    simp [extendByZero]

private theorem step_int {K : ℕ} (A : Fin K → ℝ) (hA : ∀ i, |A i| ≤ 4) (a b : ℝ) :
    IntervalIntegrable (stepProfile A) volume a b := by
  have hm := step_measurable A
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, stepProfile, extendByZero]
      split_ifs <;> first | exact hA _ | norm_num)

/-- Arbitrary complete cells, with the discrete gate equal to the true cell
mean. The endpoint convention for the profile is immaterial. -/
theorem integral_cells {K m n : ℕ} (hK : 0 < K) (hmn : m ≤ n) (hn : n ≤ K)
    (A : Fin K → ℝ) (φ : ℝ → ℝ)
    (hi : ∀ i : Fin K, IntervalIntegrable (fun t => φ t * stepProfile A t) volume
      (node K i.val) (node K (i.val+1))) :
    (∫ t in node K m..node K n, φ t * stepProfile A t) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin K => m ≤ i.val ∧ i.val < n),
        average φ i * A i)/K := by
  have hKR : (K:ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [sum_over_cells hn, Finset.sum_div]
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := node K) hmn
    (fun j hj => hi ⟨j, hj.2.trans_le hn⟩)]
  apply Finset.sum_congr rfl
  intro j hj
  have hJK := (Finset.mem_Ico.mp hj).2.trans_le hn
  let i : Fin K := ⟨j,hJK⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le (node_mono K j.le_succ)
    (g := fun x => φ x * A i) (fun x hx => by rw [step_eq A i hx])]
  rw [intervalIntegral.integral_mul_const]
  simp [extendByZero, hJK, average, i]
  field_simp

private theorem subunit {K : ℕ} (hK : 0 < K) (j : ℕ) (hj : j ≤ K) :
    node K j ∈ Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hK)).mpr (by exact_mod_cast hj)⟩

private theorem prod_int {K : ℕ} (A : Fin K → ℝ) (hA : ∀ i, A i ∈ Icc 0 4)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 3)
    {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    IntervalIntegrable (fun t => φ t * stepProfile A t) volume p q := by
  have hm := step_measurable A
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top (hφ.mul hm).aestronglyMeasurable 12
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  obtain ⟨hl,hu⟩ := hb x ((uIcc_subset_Icc hp hq) (uIoc_subset_uIcc hx))
  have hs : stepProfile A x ∈ Icc 0 4 := by
    simp only [stepProfile, extendByZero]
    split_ifs <;> first | exact hA _ | constructor <;> norm_num
  change ‖φ x * stepProfile A x‖ ≤ 12
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl hs.1)]
  exact (mul_le_mul hu hs.2 hs.1 (by norm_num)).trans (by norm_num)

/-- The suffix omits precisely the rest of the current scale cell.
For the paper's gate and profile this residue lies between zero and 12/K. -/
theorem suffix_error {K : ℕ} (A : Fin K → ℝ) (hA : ∀ i, A i ∈ Icc 0 4)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 3)
    (i : Fin K) {x : ℝ} (hx : x ∈ Icc (node K i.val) (node K (i.val+1))) :
    let suffix := (∑ j ∈ Finset.univ.filter (i < ·), average φ j * A j)/(K:ℝ)
    (∫ t in x..1, φ t * stepProfile A t) - suffix ∈ Icc 0 (12/(K:ℝ)) := by
  let F := fun t => φ t * stepProfile A t
  have hK := Fin.pos i
  have hKR := Nat.cast_pos (α := ℝ).mpr hK
  have hl := subunit hK i.val i.isLt.le
  have hr := subunit hK (i.val+1) i.isLt
  have xx := Icc_subset_Icc hl.1 hr.2 hx
  have sum := integral_cells hK i.isLt (le_refl K) A φ
    (fun j => prod_int A hA φ hφ hb (subunit hK _ j.isLt.le) (subunit hK _ j.isLt))
  have hset : Finset.univ.filter (fun j : Fin K => i.val+1 ≤ j.val ∧ j.val < K) =
      Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, and_true, Nat.succ_le_iff]
    rfl
  rw [hset, show node K K=1 by exact div_self hKR.ne'] at sum
  dsimp only
  rw [← sum, ← intervalIntegral.integral_add_adjacent_intervals
    (prod_int A hA φ hφ hb xx hr) (prod_int A hA φ hφ hb hr ⟨by norm_num,le_rfl⟩),
    add_sub_cancel_right]
  have bounds (t : ℝ) (ht : t ∈ Icc x (node K (i.val+1))) : F t ∈ Icc 0 12 := by
    obtain ⟨hp,hp'⟩ := hb t ((Icc_subset_Icc xx.1 hr.2) ht)
    have hs : stepProfile A t ∈ Icc 0 4 := by
      simp only [stepProfile, extendByZero]
      split_ifs <;> first | exact hA _ | constructor <;> norm_num
    exact ⟨mul_nonneg hp hs.1, (mul_le_mul hp' hs.2 hs.1 (by norm_num)).trans (by norm_num)⟩
  refine ⟨intervalIntegral.integral_nonneg hx.2 (fun t ht => (bounds t ht).1), ?_⟩
  have H := intervalIntegral.integral_mono_on hx.2 (prod_int A hA φ hφ hb xx hr)
    (g := fun _ => (12:ℝ)) intervalIntegrable_const (fun t ht => (bounds t ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at H
  have hh := hx.1
  apply H.trans
  unfold node at hh ⊢
  push_cast
  calc
    (((i.val:ℝ)+1)/K - x) * 12 ≤ (((i.val:ℝ)+1)/K - (i.val:ℝ)/K)*12 := by linarith
    _ = _ := by ring

/-- The unweighted prefix differs from its sum over preceding scales by
exactly the length of the partial cell multiplied by its single slope. -/
theorem prefix_exact {K : ℕ} (A : Fin K → ℝ) (hA : ∀ i, |A i| ≤ 4)
    (i : Fin K) {x : ℝ} (hx : x ∈ Icc (node K i.val) (node K (i.val+1))) :
    (∫ t in (0:ℝ)..x, stepProfile A t) =
      (∑ j ∈ Finset.univ.filter (· < i), A j)/(K:ℝ) + (x-node K i.val)*A i := by
  have hK := Fin.pos i
  have hKR := (Nat.cast_pos (α := ℝ).mpr hK).ne'
  have hav (j : Fin K) : average (fun _ => 1) j = 1 := by
    simp [average, node, smul_eq_mul]
    field_simp
    ring
  have H := integral_cells hK (Nat.zero_le i.val) i.isLt.le A (fun _ => 1)
    (fun j => by simpa only [one_mul] using step_int A hA (node K j.val) (node K (j.val+1)))
  simp only [hav, one_mul, zero_le, true_and] at H
  have h' : node K 0=0 := by simp [node]
  rw [h'] at H
  rw [← intervalIntegral.integral_add_adjacent_intervals (step_int A hA 0 (node K i.val))
    (step_int A hA (node K i.val) x), H]
  congr 1
  rw [intervalIntegral.integral_congr_Ioo_of_le hx.1 (g := fun _ => A i)
    (fun y hy => step_eq A i ⟨hy.1,hy.2.trans_le hx.2⟩)]
  simp [smul_eq_mul]

theorem average_gate_eq_cellGate {K H : ℕ} (hH : 3*H=2*K) (f : ℝ) (i : Fin K) :
    average (gate f) i = ScaleCoefficients.cellGate K H f i := by
  have hk := Nat.cast_pos (α := ℝ).mpr (Fin.pos i)
  have hh : 3*(H:ℝ)=2*K := by exact_mod_cast hH
  by_cases hi : i.val < H
  · rw [ScaleCoefficients.cellGate_head f i hi]
    apply average_gate_head
    apply (div_le_iff₀ hk).mpr
    have h : ((i.val+1:ℕ):ℝ) ≤ H := by exact_mod_cast hi
    linarith
  · rw [ScaleCoefficients.cellGate_tail f i (Nat.le_of_not_gt hi), average_gate_tail]
    · simp only [node, Nat.cast_add, Nat.cast_one]
      congr 2 <;> ring
    · apply (le_div_iff₀ hk).mpr
      have h : (H:ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_gt hi)
      linarith

/-- At each positive scale coordinate in a cell, replace the signed
discrete column coefficient by the true prefix/suffix integral coefficient.
At the head-to-tail breakpoint the preceding cell supplies the gate. -/
theorem column_integral_error {K H : ℕ} (hH : 3*H=2*K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc 0 4) (f : ℝ) (hf : f ∈ Icc 0 2) (i : Fin K)
    {x : ℝ} (hx : x ∈ Ioc (node K i.val) (node K (i.val+1))) :
    |ScaleCoefficients.column (ScaleCoefficients.cellGate K H f) A i -
      (3/4)*((∫ t in x..1, gate f t * stepProfile A t) -
        gate f x * ∫ t in (0:ℝ)..x, stepProfile A t)| ≤ 72/(K:ℝ) := by
  let P := (∑ j ∈ Finset.univ.filter (· < i), A j)/(K:ℝ)
  let V := (∑ j ∈ Finset.univ.filter (i < ·), average (gate f) j * A j)/(K:ℝ)
  let inc := (x-node K i.val)*A i
  let rem := (∫ t in x..1, gate f t * stepProfile A t) - V
  have hK := Fin.pos i
  have hk := Nat.cast_pos (α := ℝ).mpr hK
  have hp : P ∈ Icc 0 4 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j _ => (hA j).1) hk.le
    · apply (div_le_iff₀ hk).mpr
      calc
        _ ≤ ∑ j, A j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => (hA j).1
        _ ≤ ∑ _j : Fin K, (4:ℝ) := Finset.sum_le_sum fun j _ => (hA j).2
        _ = _ := by simp [mul_comm]
  have hh : node K (i.val+1) = node K i.val+1/(K:ℝ) := by simp [node]; ring
  have hinc : inc ∈ Icc 0 (4/(K:ℝ)) := by
    refine ⟨mul_nonneg (sub_nonneg.mpr hx.1.le) (hA i).1, ?_⟩
    have hlen : x-node K i.val ≤ 1/(K:ℝ) := by linarith [hx.2]
    calc
      _ ≤ (1/(K:ℝ))*4 := mul_le_mul hlen (hA i).2 (hA i).1 (by positivity)
      _ = _ := by ring
  have hl := subunit hK i.val i.isLt.le
  have hr := subunit hK (i.val+1) i.isLt
  have hm := gate_measurable f
  have hi : IntervalIntegrable (gate f) volume (node K i.val) (node K (i.val+1)) := by
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 3
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have h := gate_bounds hf ((uIcc_subset_Icc hl hr) (uIoc_subset_uIcc ht))
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hx' : x ∈ Ioc ((i.val:ℝ)/K) (((i.val:ℝ)+1)/K) := by simpa [node] using hx
  have hclose : |gate f x-average (gate f) i| ≤ 18/(K:ℝ) := by
    simpa [average,node] using ScaleCoefficients.gate_cell_error hH f i hx' (gate f)
      (by simpa [node] using hi) (fun _ => rfl)
  have localBound := ScaleCoefficients.column_cell_error hK hp
    (gate_bounds hf ⟨hl.1.trans hx.1.le,hx.2.trans hr.2⟩) hclose
    (V := V) (dV := rem) (suffix_error A hA (gate f) hm (fun _ ht => gate_bounds hf ht)
      i ⟨hx.1.le,hx.2⟩) hinc
  have pre := prefix_exact A (fun j => (abs_of_nonneg (hA j).1).symm ▸ (hA j).2) i
    ⟨hx.1.le,hx.2⟩
  have hd : ScaleCoefficients.column (ScaleCoefficients.cellGate K H f) A i =
      (3/4)*(V-average (gate f) i*P) := by
    simp only [ScaleCoefficients.column, ← average_gate_eq_cellGate hH, V, P]
    ring
  rw [hd, pre]
  simpa only [rem, add_sub_cancel, inc, P, add_sub_cancel_left] using localBound

def discreteSupport {K : ℕ} (H : ℕ) (A : Fin K → ℝ) (f η b κ : ℝ) (i : Fin K) : ℝ :=
  A i*(κ*Support.value η b (ScaleCoefficients.row K H i.val f)
    (ScaleCoefficients.column (ScaleCoefficients.cellGate K H f) A i))

def continuumSupport {K : ℕ} (A : Fin K → ℝ) (f η b κ x : ℝ) : ℝ :=
  stepProfile A x * (κ*Support.value η b
    (if x ≤ 2/3 then 3/4*f*(1-3*x/2) else 0)
    ((3/4)*((∫ t in x..1, gate f t * stepProfile A t) -
      gate f x * ∫ t in (0:ℝ)..x, stepProfile A t)))

/-- The source-time halfplane is held fixed for every scale in the
replacement. The support itself is replaced before any saving is removed. -/
theorem support_error_on_cell {K H : ℕ} (hH : 3*H=2*K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc 0 4) {f η b κ : ℝ} (hf : f ∈ Icc 0 2)
    (hη : 0 < η) (hη' : η < 1) (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η)
    (hκ : κ ∈ Icc 0 1) (i : Fin K) {x : ℝ} (hx : x ∈ Ioc (node K i.val) (node K (i.val+1))) :
    |discreteSupport H A f η b κ i - continuumSupport A f η b κ x| ≤ 297/(K:ℝ) := by
  have hk := Nat.cast_pos (α := ℝ).mpr (Fin.pos i)
  have hh : 3*(H:ℝ)=2*K := by exact_mod_cast hH
  have hiff : i.val < H ↔ x ≤ 2/3 := by
    constructor
    · intro h
      apply hx.2.trans
      apply (div_le_iff₀ hk).mpr
      have hi : ((i.val+1:ℕ):ℝ) ≤ H := by exact_mod_cast h
      linarith
    · intro h
      by_contra! hn
      have hi : (H:ℝ) ≤ i.val := by exact_mod_cast hn
      have hl : 2/3 ≤ node K i.val := (le_div_iff₀ hk).mpr (by linarith)
      linarith [hx.1]
  unfold discreteSupport continuumSupport
  simp only [step_eq_cell A i hx, ← hiff]
  apply ScaleCoefficients.scaled_cell_error (K:=K) hη hη' hb hbη hbη' hκ (hA i)
  · exact ScaleCoefficients.row_cell_error (Fin.pos i) i hf hx.1.le (by simpa [node] using hx.2)
  · exact column_integral_error hH A hA f hf i hx

theorem bank_support_error {K H : ℕ} (hK : 0 < K) (hH : 3*H=2*K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc 0 4) {f η b κ : ℝ} (hf : f ∈ Icc 0 2)
    (hη : 0 < η) (hη' : η < 1) (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η)
    (hκ : κ ∈ Icc 0 1) :
    |∑ i : Fin K, ∫ x in node K i.val..node K (i.val+1),
      discreteSupport H A f η b κ i - continuumSupport A f η b κ x| ≤ 297/(K:ℝ) := by
  simpa only [node,Nat.cast_add,Nat.cast_one] using
    ScaleCoefficients.bank_cell_replacement hK
      (fun i x => discreteSupport H A f η b κ i - continuumSupport A f η b κ x)
      (fun i x hx => support_error_on_cell hH A hA hf hη hη' hb hbη hbη' hκ i
        (by simpa only [node,Nat.cast_add,Nat.cast_one] using hx))

theorem paperGate_eq_cellGate (c : Clock) (buf : ℝ → ℝ) (i : Fin c.K) (t : ℝ) :
    paperGate c buf i t =
      ScaleCoefficients.cellGate c.K (2*c.K/3) (paperGateFactor (buf t)) i := by
  have hH : 3*(2*c.K/3)=2*c.K := by cases c <;> norm_num [Clock.K]
  unfold paperGate
  split_ifs with hi
  · exact (ScaleCoefficients.cellGate_head _ i hi).symm
  rw [← average_gate_eq_cellGate hH]
  unfold paperTailGate average
  congr 1
  have hh : 3*((2*c.K/3:ℕ):ℝ)=2*c.K := by exact_mod_cast hH
  have hi' : ((2*c.K/3:ℕ):ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_gt hi)
  have hl : 2/3 ≤ node c.K i.val :=
    (le_div_iff₀ (Nat.cast_pos.mpr c.K_pos)).mpr (by linarith)
  simp only [node,Nat.cast_add,Nat.cast_one]
  apply intervalIntegral.integral_congr_Ioo_of_le
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro x hx
  exact (if_neg (not_le.mpr (hl.trans_lt hx.1))).symm

/-- The full discrete support average and the single continuous-scale
integral. Local measurability follows from the two integral primitives;
the estimate does not require regularity of the source-time choice of η. -/
theorem support_average_error {K H : ℕ} (hK : 0 < K) (hH : 3*H=2*K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc 0 4) {f η b κ : ℝ} (hf : f ∈ Icc 0 2)
    (hη : 0 < η) (hη' : η < 1) (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η)
    (hκ : κ ∈ Icc 0 1) :
    |(∑ i, discreteSupport H A f η b κ i)/(K:ℝ) -
      ∫ x in (0:ℝ)..1, continuumSupport A f η b κ x| ≤ 297/(K:ℝ) := by
  let F := continuumSupport A f η b κ
  let d := discreteSupport H A f η b κ
  have hk := Nat.cast_pos (α := ℝ).mpr hK
  have hpre := intervalIntegral.continuousOn_primitive_interval' (step_int A (fun j => by
    simpa only [abs_of_nonneg (hA j).1] using (hA j).2) 0 1) left_mem_uIcc
  have hsuf := intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp
    (prod_int A hA (gate f) (gate_measurable f) (fun _ ht => gate_bounds hf ht)
      (p := 0) (q := 1) ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩))
  have hi (i : Fin K) : IntervalIntegrable F volume (node K i.val) (node K (i.val+1)) := by
    let s := Ioc (node K i.val) (node K (i.val+1))
    have hsub : s ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (subunit hK _ i.isLt.le).1
        (subunit hK _ i.isLt).2)
    have hp := (hpre.mono hsub).aemeasurable (μ := volume) measurableSet_Ioc
    have hs := (hsuf.mono hsub).aemeasurable (μ := volume) measurableSet_Ioc
    have hm := step_measurable A
    have hg := gate_measurable f
    have hr : Measurable (fun x : ℝ => if x ≤ 2/3 then 3/4*f*(1-3*x/2) else 0) :=
      Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
    have hfm : AEMeasurable F (volume.restrict s) := by
      have hU := (hr.aemeasurable (μ := volume.restrict s)).max
        (aemeasurable_const (b := (0:ℝ)))
      have hV := ((aemeasurable_const (b := (3/4:ℝ))).mul
        (hs.sub (hg.aemeasurable.mul hp))).max (aemeasurable_const (b := (0:ℝ)))
      exact hm.aemeasurable.mul (aemeasurable_const.mul ((hU.add hV).sub
        (aemeasurable_const.mul ((hU.div_const (1-η)).min (hV.div_const η)))))
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (node_mono K i.val.le_succ)).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hfm.aestronglyMeasurable (|d i|+297/(K:ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have he := support_error_on_cell hH A hA hf hη hη' hb hbη hbη' hκ i hx
    change |d i-F x| ≤ _ at he
    rw [Real.norm_eq_abs]
    calc
      |F x| = |d i + (F x-d i)| := by rw [add_sub_cancel]
      _ ≤ |d i|+|F x-d i| := abs_add_le _ _
      _ ≤ _ := add_le_add_right (by rwa [abs_sub_comm]) _
  have cells : (∑ i : Fin K, ∫ x in node K i.val..node K (i.val+1), F x) = ∫ x in (0:ℝ)..1, F x := by
    rw [Fin.sum_univ_eq_sum_range (f := fun i => ∫ x in node K i..node K (i+1), F x),
      intervalIntegral.sum_integral_adjacent_intervals (a := node K) (fun j hj => hi ⟨j,hj⟩)]
    simp [node, hk.ne']
  have E := bank_support_error hK hH A hA hf hη hη' hb hbη hbη' hκ
  change |∑ i : Fin K, ∫ x in node K i.val..node K (i.val+1), d i-F x| ≤ _ at E
  have elem (i : Fin K) : (∫ x in node K i.val..node K (i.val+1), d i-F x) =
      d i/(K:ℝ)-(∫ x in node K i.val..node K (i.val+1), F x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi i),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [node,Nat.cast_add,Nat.cast_one]
    ring
  simpa only [elem, Finset.sum_sub_distrib, ← Finset.sum_div, cells] using E

end
end Feedback.ScaleIntegrals
