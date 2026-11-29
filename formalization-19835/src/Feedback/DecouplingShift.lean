import Feedback.DecouplingColumnSum
import Feedback.PaperMomentFilter
import Feedback.PaperGate

/-! Moving the surviving signed column coefficient to the source time. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback.ColumnDecoupling

private theorem slow_rate_sum {K : ℕ} (r : Fin K) :
    (∑ k ∈ Finset.univ.filter (r < ·), paperRate k.val) ≤ paperRate r.val/63 := by
  let p (n : ℕ) := paperRate (max (r.val+1) n)
  have step (n : ℕ) : (if r.val < n then paperRate n else 0) =
      (64/63:ℝ)*(p n-p (n+1)) := by
    by_cases hn : r.val < n
    · simp only [if_pos hn,p,max_eq_right (show r.val+1 ≤ n by omega),
        max_eq_right (show r.val+1 ≤ n+1 by omega),paperRate,pow_succ]
      ring
    · simp [hn,p,max_eq_left (show n ≤ r.val+1 by omega),
        max_eq_left (show n+1 ≤ r.val+1 by omega)]
  rw [Finset.sum_filter]
  change (∑ k : Fin K, if r.val < k.val then paperRate k.val else 0) ≤ _
  rw [Fin.sum_univ_eq_sum_range (f := fun n => if r.val < n then paperRate n else 0)]
  simp_rw [step]
  rw [← Finset.mul_sum]
  first | rw [Finset.sum_range_sub] | rw [Finset.sum_range_sub']
  have hK : 0 ≤ p K := (paperRate_pos _).le
  have h0 : p 0 = paperRate r.val/64 := by simp [p,paperRate,pow_succ]; ring
  rw [h0]
  linarith

/-- Displacement of a column coefficient. Forward filters vary at their
individual physical rates, and only the head gate varies. B is unrestricted. -/
theorem coefficient_shift (c : Clock) (r : Fin c.K) {dt β : ℝ}
    (hdt : 0 ≤ dt) (hβ : 0 ≤ β)
    (gs gv As Av Bv : Fin c.K → ℝ)
    (hg : ∀ k, |gs k| ≤ 3) (hA : ∀ k, |Av k| ≤ 4)
    (hmove : ∀ k, |As k-Av k| ≤ 4*paperRate k.val*dt)
    (hgate : ∀ k, |gs k-gv k| ≤
      3*(if k.val < 2*c.K/3 then β else 0)*dt) :
    |coefficient gs As Bv r - coefficient gv Av Av r| ≤
      (12/((c.K:ℝ)*63)*paperRate r.val +
       24*(if r.val < 2*c.K/3 then β else 0))*dt +
      3/(c.K:ℝ)*∑ j ∈ Finset.univ.filter (· < r), |Bv j-Av j| := by
  let E := if r.val < 2*c.K/3 then β else 0
  let lo := Finset.univ.filter (· < r)
  let hi := Finset.univ.filter (r < ·)
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  have he : 0 ≤ E := by dsimp [E]; split <;> positivity
  have loc (k : Fin c.K) (hk : k ∈ hi) : |gs k-gv k| ≤ 3*E*dt := by
    have hkr : r < k := (Finset.mem_filter.mp hk).2
    apply (hgate k).trans
    dsimp [E]
    by_cases hhead : r.val < 2*c.K/3
    · rw [if_pos hhead]
      by_cases hk' : k.val < 2*c.K/3
      · simp [hk']
      · simp only [if_neg hk', mul_zero, zero_mul]
        positivity
    · have hk' : ¬ k.val < 2*c.K/3 := fun hh => hhead ((show r.val < k.val from hkr).trans hh)
      simp [hhead, hk']
  have plus (k : Fin c.K) (hk : k ∈ hi) :
      |gs k*As k-gv k*Av k| ≤ (12*dt)*paperRate k.val + 12*E*dt := by
    rw [show gs k*As k-gv k*Av k = gs k*(As k-Av k)+(gs k-gv k)*Av k by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have hu := mul_le_mul (hg k) (hmove k) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    have hv := mul_le_mul (loc k hk) (hA k) (abs_nonneg _) (by positivity : 0 ≤ 3*E*dt)
    linarith
  have card (u : Finset (Fin c.K)) : (u.card:ℝ) ≤ c.K := by
    exact_mod_cast (show u.card ≤ c.K by simpa using Finset.card_le_univ u)
  have hplus : |(∑ k ∈ hi, gs k*As k) - ∑ k ∈ hi, gv k*Av k| ≤
      (12*dt)*(paperRate r.val/63) + (c.K:ℝ)*(12*E*dt) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ hi, |gs k*As k-gv k*Av k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ hi, ((12*dt)*paperRate k.val+12*E*dt) := Finset.sum_le_sum plus
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (slow_rate_sum r) (by positivity))
          (mul_le_mul_of_nonneg_right (card hi) (by positivity))
  have hlo : |∑ j ∈ lo, Av j| ≤ (c.K:ℝ)*4 := calc
    _ ≤ ∑ j ∈ lo, |Av j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ lo, (4:ℝ) := Finset.sum_le_sum (fun j _ => hA j)
    _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; linarith [card lo]
  have hsub : |(∑ j ∈ lo, Bv j) - ∑ j ∈ lo, Av j| ≤ ∑ j ∈ lo, |Bv j-Av j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hminus : |gs r*(∑ j ∈ lo, Bv j) - gv r*(∑ j ∈ lo, Av j)| ≤
      3*(∑ j ∈ lo, |Bv j-Av j|) + (c.K:ℝ)*(12*E*dt) := by
    rw [show gs r*(∑ j ∈ lo, Bv j)-gv r*(∑ j ∈ lo, Av j) =
      gs r*((∑ j ∈ lo, Bv j)-(∑ j ∈ lo, Av j)) + (gs r-gv r)*(∑ j ∈ lo, Av j) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have hu := mul_le_mul (hg r) hsub (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    have hv := mul_le_mul (hgate r) hlo (abs_nonneg _) (by positivity : 0 ≤ 3*E*dt)
    change _ ≤ (3*E*dt)*((c.K:ℝ)*4) at hv
    linarith
  unfold coefficient
  rw [← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK]
  rw [show ((∑ k ∈ hi, gs k*As k)-gs r*(∑ j ∈ lo, Bv j)) -
          ((∑ k ∈ hi, gv k*Av k)-gv r*(∑ j ∈ lo, Av j)) =
       ((∑ k ∈ hi, gs k*As k)-(∑ k ∈ hi, gv k*Av k)) -
       (gs r*(∑ j ∈ lo, Bv j)-gv r*(∑ j ∈ lo, Av j)) by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add hplus hminus).trans
  change _ ≤ ((12/((c.K:ℝ)*63)*paperRate r.val+24*E)*dt+
    3/(c.K:ℝ)*∑ j ∈ lo, |Bv j-Av j|)*c.K
  apply le_of_eq
  field_simp
  ring

private theorem ac_displacement {S v s C : ℝ} {F : ℝ → ℝ} (hS : 0 ≤ S)
    (hv : 0 ≤ v) (hvs : v ≤ s) (hs : s ≤ S) (hF : AbsolutelyContinuousOnInterval F 0 S)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv F t| ≤ C) :
    |F s - F v| ≤ C*(s-v) := by
  have hsub : uIcc v s ⊆ uIcc 0 S := by
    rw [uIcc_of_le hvs, uIcc_of_le hS]
    exact Icc_subset_Icc hv hs
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := v) (b := s) (f := deriv F) (C := C) (by
      filter_upwards [hd] with t ht hm
      exact (Real.norm_eq_abs _).symm ▸ ht (hsub (uIoc_subset_uIcc hm)))
  simpa only [(hF.mono hsub).integral_deriv_eq_sub, Real.norm_eq_abs, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hvs)] using h

/-- Physical-time shift for exactly the first-dual slope filters and their
published buffer gate. No Lipschitz bound or gate variation is assumed. -/
theorem paper_coefficient_shift {m n : ℕ} {s₀ value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s₀ value)
    (hs₀ : 99/500 ≤ s₀) (hs₁ : s₀ ≤ 1/5) (r : Fin c.K)
    {v s : ℝ} (hv : 0 ≤ v) (hvs : v ≤ s) (hs : s ≤ c.S) (Bv : Fin c.K → ℝ) :
    let A := fun k : Fin c.K => MatrixRun.paperBranch c z k.val
    let g := paperGate c (MatrixRun.paperBranch c z (paperBuffer c))
    |coefficient (fun k => g k s) (fun k => A k s) Bv r -
      coefficient (fun k => g k v) (fun k => A k v) (fun k => A k v) r| ≤
      (12/((c.K:ℝ)*63)*paperRate r.val +
       24*(if r.val < 2*c.K/3 then paperRate (paperBuffer c) else 0))*(s-v) +
      3/(c.K:ℝ)*∑ j ∈ Finset.univ.filter (· < r), |Bv j-A j v| := by
  intro A g
  have hreg := MatrixRun.paperBranch_regular c z hs₀ hs₁
  have hder := MatrixRun.paperBranch_deriv_bound c z hs₀ hs₁
  apply coefficient_shift c r (sub_nonneg.mpr hvs) (paperRate_pos _).le
  · intro k
    obtain ⟨h0,h3⟩ := paperGate_range c _ k s
    exact (abs_of_nonneg h0).trans_le h3
  · intro k
    obtain ⟨h0,h4⟩ := MatrixRun.paperBranch_range c z hs₀ hs₁ k.val hv
    exact (abs_of_nonneg (by linarith : 0 ≤ A k v)).trans_le h4
  · intro k
    exact ac_displacement c.S_pos.le hv hvs hs (hreg k.val).1 (hder k.val)
  · intro k
    have hgAC := paperGate_ac c k (hreg (paperBuffer c)).1
    have hgD := paperGate_deriv_bound c k c.S_pos (paperRate_pos _).le
      (hreg (paperBuffer c)).1 (hder (paperBuffer c))
    have h := ac_displacement c.S_pos.le hv hvs hs hgAC hgD
    simpa only [gateDerivativeBound, mul_ite, mul_zero] using h

end Feedback.ColumnDecoupling



namespace Feedback
theorem impulse_firstMoment_le {α v S : ℝ} (ha : 0 < α) (hvS : v ≤ S) :
    (∫ t in v..S, (t-v)*impulse α v t) ≤ 1/α := by
  let F (t : ℝ) := -(t-v+1/α) * Real.exp (-α*(t-v))
  have hd (t : ℝ) : HasDerivAt F ((t-v)*impulse α v t) t := by
    have h := ((((hasDerivAt_id t).sub_const v).add_const (1/α)).neg).mul
      (((hasDerivAt_id t).sub_const v).const_mul (-α)).exp
    apply h.congr_deriv
    change -1*Real.exp (-α*(t-v)) + (-(t-v+1/α))*(Real.exp (-α*(t-v))*(-α*1)) =
      (t-v)*(α*Real.exp (-α*(t-v)))
    field_simp [ha.ne']
    ring
  have hc : Continuous (fun t => (t-v)*impulse α v t) := by unfold impulse; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable v S)]
  have h0 : 0 ≤ (S-v+1/α)*Real.exp (-α*(S-v)) := by positivity [sub_nonneg.mpr hvS]
  dsimp only [F]
  simp only [sub_self, mul_zero, Real.exp_zero, zero_add, mul_one, sub_neg_eq_add, neg_mul] at h0 ⊢
  linarith only [h0]

/-- A pointwise linear-in-age shift, integrated over the physical observation
times at any fixed source time. No regularity of the unknown difference is
needed for this upper estimate of the nonnegative Bochner integral. -/
theorem impulse_shift_integral {α v S b rem : ℝ} (ha : 0 < α) (hvS : v ≤ S)
    (hb : 0 ≤ b) (hr : 0 ≤ rem) (a D : ℝ → ℝ)
    (ha4 : ∀ t ∈ Ioc v S, a t ∈ Icc 0 4)
    (hD : ∀ t ∈ Ioc v S, |D t| ≤ b*(t-v)+rem) :
    (∫ t in v..S, (3/4)*a t*impulse α v t*|D t|) ≤ 3*b/α + 3*rem := by
  have hi : Continuous (impulse α v) := by unfold impulse; fun_prop
  have hm : Continuous (fun t => (t-v)*impulse α v t) := by fun_prop
  have hc : Continuous (fun t => 3*b*((t-v)*impulse α v t)+3*rem*impulse α v t) := by fun_prop
  have hpos (t : ℝ) : 0 ≤ impulse α v t := mul_nonneg ha.le (Real.exp_pos _).le
  calc
    _ ≤ ∫ t in v..S, 3*b*((t-v)*impulse α v t)+3*rem*impulse α v t := by
      rw [intervalIntegral.integral_of_le hvS, intervalIntegral.integral_of_le hvS]
      apply integral_mono_of_nonneg _ (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc v S) measurableSet_Ioc] with t ht
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha4 t ht).1) (hpos t)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc v S) measurableSet_Ioc] with t ht
        have h1 : (3/4)*a t ≤ 3 := by linarith [(ha4 t ht).2]
        calc
          _ ≤ 3*impulse α v t*(b*(t-v)+rem) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (hpos t)) (hD t ht) (abs_nonneg _) (by positivity [hpos t])
          _ = _ := by ring
    _ = 3*b*(∫ t in v..S, (t-v)*impulse α v t)+3*rem*(∫ t in v..S, impulse α v t) := by
      rw [intervalIntegral.integral_add ((hm.intervalIntegrable v S).const_mul _)
        ((hi.intervalIntegrable v S).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ ≤ 3*b*(1/α)+3*rem*1 := by
      apply add_le_add (mul_le_mul_of_nonneg_left (impulse_firstMoment_le ha hvS) (by positivity))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [impulse_mass]
      linarith [Real.exp_pos (-α*(S-v))]
    _ = _ := by ring

/-- The normalized coefficients and the rate ratio give the published
scale-uniform constants; the terminal-filter discrepancy is left explicit. -/
theorem impulse_shift_budget {α K β σ M : ℝ} (ha : 0 < α) (hK : 0 < K)
    (hβ : β ≤ α*σ) :
    3*(12/(K*63)*α+24*β)/α + 3*(3/K*M) ≤ 1/K+72*σ+9/K*M := by
  have split : 3*(12/(K*63)*α+24*β)/α = 36/(K*63) + 72*β/α := by
    field_simp
    ring
  have small : 36/(K*63) ≤ 1/K := by
    apply (div_le_div_iff₀ (by positivity) hK).mpr
    linarith
  have gate : 72*β/α ≤ 72*σ := (div_le_iff₀ ha).mpr (by linarith)
  rw [split, show 3*(3/K*M) = 9/K*M by ring]
  exact add_le_add (add_le_add small gate) le_rfl

/-- Time averaging after the physical observation-time integration. E_r(v)
can be the integral at source time v; the input only needs the pointwise
one-scale estimate and integrability of the lag on the majorant side. -/
theorem impulse_shift_mean {K : ℕ} (hK : 0 < K) {S σ : ℝ} (hS : 0 < S)
    (E : Fin K → ℝ → ℝ) (M : ℝ → ℝ) (hM : IntervalIntegrable M volume 0 S)
    (hE : ∀ v ∈ Ioc 0 S, ∀ r, 0 ≤ E r v ∧ E r v ≤ 1/(K:ℝ)+72*σ+9/(K:ℝ)*M v) :
    (∫ v in (0:ℝ)..S, (∑ r, E r v) / K)/S ≤
      1/(K:ℝ)+72*σ + 9/(K:ℝ)*((∫ v in (0:ℝ)..S, M v)/S) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  apply (div_le_iff₀ hS).mpr
  calc
    _ ≤ ∫ v in (0:ℝ)..S, (1/(K:ℝ)+72*σ) + (9/(K:ℝ))*M v := by
      rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le]
      apply integral_mono_of_nonneg _
        ((IntervalIntegrable.add intervalIntegrable_const (hM.const_mul _)).1) _
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) S) measurableSet_Ioc] with v hv
        exact div_nonneg (Finset.sum_nonneg fun r _ => (hE v hv r).1) hk.le
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) S) measurableSet_Ioc] with v hv
        apply (div_le_iff₀ hk).mpr
        have hx := Finset.sum_le_sum (s := Finset.univ) fun r _ => (hE v hv r).2
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_comm (K:ℝ)] using hx
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hM.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      field_simp

end Feedback

namespace Feedback.ColumnDecoupling

variable {m n : ℕ} {s₀ value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s₀ value)

def paperShift (B : Fin c.K → ℝ → ℝ) (r : Fin c.K) (v t : ℝ) : ℝ :=
  let A := fun k : Fin c.K => MatrixRun.paperBranch c z k.val
  let g := paperGate c (MatrixRun.paperBranch c z (paperBuffer c))
  coefficient (fun k => g k t) (fun k => A k t) (fun k => B k v) r -
    coefficient (fun k => g k v) (fun k => A k v) (fun k => A k v) r

def paperShiftError (B : Fin c.K → ℝ → ℝ) (r : Fin c.K) (v : ℝ) : ℝ :=
  ∫ t in v..c.S, (3/4)*MatrixRun.heldSlope c z t * impulse (paperRate r.val) v t *
    |paperShift c z B r v t|

theorem paper_shift_source (hs₀ : 99/500 ≤ s₀) (hs₁ : s₀ ≤ 1/5)
    (B : Fin c.K → ℝ → ℝ) (r : Fin c.K) {v : ℝ} (hv : 0 ≤ v) (hvS : v ≤ c.S) :
    0 ≤ paperShiftError c z B r v ∧ paperShiftError c z B r v ≤
      1/(c.K:ℝ) + 72*ErrorLedger.h₁ +
      9/(c.K:ℝ)*∑ j : Fin c.K, |B j v - MatrixRun.paperBranch c z j.val v| := by
  let M (j : Fin c.K) := |B j v - MatrixRun.paperBranch c z j.val v|
  let α := paperRate r.val
  let β := if r.val < 2*c.K/3 then paperRate (paperBuffer c) else 0
  have hk : 0 < (c.K:ℝ) := Nat.cast_pos.mpr c.K_pos
  have ha : 0 < α := paperRate_pos _
  have hb : 0 ≤ β := by dsimp [β]; split <;> first | exact (paperRate_pos _).le | exact le_rfl
  have hr : β ≤ α*ErrorLedger.h₁ := by
    dsimp only [β,α]
    split_ifs with h
    · exact (div_le_iff₀' ha).mp (paperRate_buffer_ratio c r h)
    · exact mul_nonneg ha.le (by unfold ErrorLedger.h₁; positivity)
  constructor
  · apply intervalIntegral.integral_nonneg hvS
    intro t _
    have h1 := (MatrixRun.heldSlope_range c z hs₀ hs₁ t).1
    have h2 : 0 ≤ impulse α v t := mul_nonneg ha.le (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) (abs_nonneg _)
  · have hM : (∑ j ∈ Finset.univ.filter (· < r), M j) ≤ ∑ j, M j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => abs_nonneg _)
    apply le_trans _ (impulse_shift_budget (M := ∑ j, M j) ha hk hr)
    have hsum0 : 0 ≤ ∑ j, M j := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    apply impulse_shift_integral ha hvS (by positivity) (by positivity)
    · exact fun t _ => MatrixRun.heldSlope_range c z hs₀ hs₁ t
    · intro t ht
      exact (paper_coefficient_shift c z hs₀ hs₁ r hv ht.1.le ht.2 (fun j => B j v)).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 3/(c.K:ℝ))))

/-- Average integrated displacement of the actual signed column coefficient.
The mismatch can be instantiated with any terminal filter. -/
theorem paper_shift_mean (hs₀ : 99/500 ≤ s₀) (hs₁ : s₀ ≤ 1/5)
    (B : Fin c.K → ℝ → ℝ)
    (hM : IntervalIntegrable (fun v => ∑ j : Fin c.K, |B j v - MatrixRun.paperBranch c z j.val v|)
      volume 0 c.S) :
    (∫ v in (0:ℝ)..c.S, (∑ r : Fin c.K, paperShiftError c z B r v)/c.K)/c.S ≤
      1/(c.K:ℝ) + 72*ErrorLedger.h₁ +
      9/(c.K:ℝ)*((∫ v in (0:ℝ)..c.S, ∑ j : Fin c.K, |B j v - MatrixRun.paperBranch c z j.val v|)/c.S) :=
  impulse_shift_mean c.K_pos c.S_pos (paperShiftError c z B) _ hM
    (fun _ hv r => paper_shift_source c z hs₀ hs₁ B r hv.1.le hv.2)

end Feedback.ColumnDecoupling



