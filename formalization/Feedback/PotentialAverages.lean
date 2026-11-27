import Feedback.PotentialTracking

/-! Time averages of the two potential corrections in the finite filter bank.
The head uses an arithmetic mean. The tail uses the original cell weights
and sums the omitted near-tail error before dividing by the total mass. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section

namespace Feedback
namespace PotentialAverages

private theorem mean_abs_bound {f : ℝ → ℝ} {S C : ℝ} (hS : 0 < S)
    (hf : ∀ t ∈ Icc 0 S, |f t| ≤ C) : |timeMean S f| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (0:ℝ)) (b := S) (f := f) (C := C) (Filter.Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hS.le] at ht
      exact (Real.norm_eq_abs _).symm ▸ hf t ⟨ht.1.le, ht.2⟩)
  rw [timeMean, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hS] using h

private theorem mean_perturb {f g : ℝ → ℝ} {S C B : ℝ} (hS : 0 < S)
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S)
    (hfg : ∀ t ∈ Icc 0 S, |f t - g t| ≤ C) (hb : |timeMean S g| ≤ B) :
    |timeMean S f| ≤ B + C := by
  have h := mean_abs_bound hS hfg
  simp only [timeMean, intervalIntegral.integral_sub hf hg, sub_div] at h
  change |timeMean S f - timeMean S g| ≤ C at h
  calc
    |timeMean S f| = |(timeMean S f - timeMean S g) + timeMean S g| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ B+C := by linarith only [h,hb]

private theorem weighted_timeMean {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    {S : ℝ} (f : ι → ℝ → ℝ) (hint : ∀ k ∈ I, IntervalIntegrable (f k) volume 0 S) :
    timeMean S (fun t => ∑ k ∈ I, w k*f k t) = ∑ k ∈ I, w k*timeMean S (f k) := by
  unfold timeMean
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hint i hi).const_mul _), Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by rw [intervalIntegral.integral_const_mul]; ring)

private theorem abs_weighted_sum {ι : Type*} (I : Finset ι) (w f : ι → ℝ) {B : ℝ}
    (hw : ∀ k ∈ I, 0 ≤ w k) (hf : ∀ k ∈ I, |f k| ≤ B) :
    |∑ k ∈ I, w k*f k| ≤ (∑ k ∈ I, w k)*B := by
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul, abs_of_nonneg (hw k hk)]
  exact mul_le_mul_of_nonneg_left (hf k hk) (hw k hk)

private theorem mean_head {N : ℕ} (hN : 0 < N) {S B : ℝ}
    (G Z : ℝ → ℝ) (A : Fin N → ℝ → ℝ)
    (hi : ∀ k, IntervalIntegrable (fun t => G t*(A k t-Z t)) volume 0 S)
    (hb : ∀ k, |timeMean S (fun t => G t*(A k t-Z t))| ≤ B) :
    |timeMean S (fun t => G t*((∑ k, A k t)/(N:ℝ)-Z t))| ≤ B := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  let f (k : Fin N) (t : ℝ) := G t*(A k t-Z t)
  have eq : (fun t => G t*((∑ k, A k t)/(N:ℝ)-Z t)) =
      fun t => ∑ k : Fin N, (1/(N:ℝ))*f k t := by
    funext t
    simp only [f, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [eq, weighted_timeMean Finset.univ _ f (fun k _ => hi k)]
  apply (abs_weighted_sum _ _ _ (fun _ _ => by positivity) (fun k _ => hb k)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hn.ne', one_mul]

private theorem mean_tail {ι : Type*} (I Far Near : Finset ι) (w : ι → ℝ)
    {K S B M : ℝ} (hK : 0 < K) (hS : 0 < S) (f : ι → ℝ → ℝ)
    (hsub : Far ⊆ I) (hW : ∀ k ∈ I, 0 ≤ w k)
    (hWN : ∀ k ∈ Near, 0 ≤ w k) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hsplit : ∀ g : ι → ℝ, (∑ k ∈ I, g k) = (∑ k ∈ Far, g k) + ∑ k ∈ Near, g k)
    (hmass : (∑ k ∈ I, w k) = K/2) (hnear : (∑ k ∈ Near, w k) ≤ 120)
    (hi : ∀ k ∈ I, IntervalIntegrable (f k) volume 0 S)
    (hf : ∀ k ∈ Far, |timeMean S (f k)| ≤ B)
    (hn : ∀ k ∈ Near, ∀ t ∈ Icc 0 S, |f k t| ≤ M*(15/4)) :
    |timeMean S (fun t => 2/K * ∑ k ∈ I, w k*f k t)| ≤ B + 48*M*20/K := by
  have hfar : (∑ k ∈ Far, w k) ≤ K/2 := hmass ▸
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hW i hi)
  have far := (abs_weighted_sum Far w (fun k => timeMean S (f k))
    (fun k hk => hW k (hsub hk)) hf).trans (mul_le_mul_of_nonneg_right hfar hB)
  have near := (abs_weighted_sum Near w (fun k => timeMean S (f k)) hWN
    (fun k hk => mean_abs_bound hS (hn k hk))).trans
    (mul_le_mul_of_nonneg_right hnear (by positivity : 0 ≤ M*(15/4)))
  have eq : timeMean S (fun t => 2/K * ∑ k ∈ I, w k*f k t) =
      2/K * timeMean S (fun t => ∑ k ∈ I, w k*f k t) := by
    simp only [timeMean, intervalIntegral.integral_const_mul]; ring
  rw [eq, weighted_timeMean I w f hi, hsplit, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/K)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add far near))
    (by positivity : 0 ≤ 2/K)).trans
  field_simp
  nlinarith

end PotentialAverages
namespace MatrixRun
open PotentialFunctions

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Arithmetic mean of the first 2K/3 physical filters. -/
def paperHeadMean (t : ℝ) : ℝ :=
  (∑ i : Fin (2*c.K/3), paperBranch c z i.val t)/((2*c.K/3:ℕ):ℝ)

theorem paperHeadMean_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperHeadMean c z) := by
  unfold paperHeadMean
  exact (continuous_finsetSum _ fun k _ => paperBranch_continuous c z hs hs' k.val).div_const _

theorem paperHeadMean_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    paperHeadMean c z t ∈ Icc (1/4) 4 := by
  let N := 2*c.K/3
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (show 0 < N by dsimp [N]; have := c.K_large; omega)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun (k : Fin N) _ =>
    (paperBranch_range c z hs hs' k.val ht).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun (k : Fin N) _ =>
    (paperBranch_range c z hs hs' k.val ht).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl hu
  exact ⟨(le_div_iff₀ hN).mpr (by linarith only [hl]), (div_le_iff₀ hN).mpr (by linarith only [hu])⟩

/-- Average a per-scale head inequality and replace the buffered tail mean. -/
theorem paper_head_weighted_transfer (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {H : ℝ → ℝ → ℝ} {B L : ℝ} (hL : 0 ≤ L)
    (hc : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hl : ∀ x ∈ Icc (1/4:ℝ) 4, ∀ v ∈ Icc (1/4:ℝ) 4, ∀ w ∈ Icc (1/4:ℝ) 4,
      |H x v-H x w| ≤ L*|v-w|)
    (hscale : ∀ k : Fin c.K, k.val < 2*c.K/3 →
      |timeMean c.S (fun t => H (paperBranch c z (paperBuffer c) t) (paperBufferedTail c z t) *
        (paperBranch c z k.val t - paperBranch c z (paperBuffer c) t))| ≤ B) :
    |timeMean c.S (fun t => H (paperBranch c z (paperBuffer c) t) (paperFullTail c z t) *
      (paperHeadMean c z t - paperBranch c z (paperBuffer c) t))| ≤
      B + 180*L*20/(c.K:ℝ) := by
  let Z := paperBranch c z (paperBuffer c)
  let V := paperFullTail c z
  let W := paperBufferedTail c z
  let A (k : Fin (2*c.K/3)) := paperBranch c z k.val
  let G := fun t => H (Z t) (V t)
  let F := fun t => H (Z t) (W t)
  have hZ := paperBranch_continuous c z hs hs' (paperBuffer c)
  have hG : Continuous G := hc.comp (hZ.prodMk (paperFullTail_continuous c z hs hs'))
  have hF : Continuous F := hc.comp (hZ.prodMk (paperBufferedTail_continuous c z hs hs'))
  have hN : 0 < 2*c.K/3 := by have := c.K_large; omega
  have hA (k : Fin (2*c.K/3)) : Continuous (A k) := paperBranch_continuous c z hs hs' k.val
  have hi (k : Fin (2*c.K/3)) : IntervalIntegrable (fun t => G t*(A k t-Z t)) volume 0 c.S :=
    (hG.mul ((hA k).sub hZ)).intervalIntegrable ..
  apply PotentialAverages.mean_head hN G Z A hi
  intro k
  have hK : k.val < c.K := by have := k.isLt; omega
  have hb := hscale ⟨k.val,hK⟩ k.isLt
  apply PotentialAverages.mean_perturb c.S_pos (hi k) ((hF.mul ((hA k).sub hZ)).intervalIntegrable ..) _ hb
  intro t ht
  change |G t*(A k t-Z t) - F t*(A k t-Z t)| ≤ _
  rw [← sub_mul, abs_mul]
  have h1 := (hl _ (paperBranch_range c z hs hs' (paperBuffer c) ht.1)
    _ (paperFullTail_range c z hs hs' ht.1) _ (paperBufferedTail_range c z hs hs' ht.1)).trans
    (mul_le_mul_of_nonneg_left (paperFullTail_close c z hs hs' ht.1) hL)
  have hr := paperBranch_range c z hs hs' k.val ht.1
  have hz := paperBranch_range c z hs hs' (paperBuffer c) ht.1
  have h2 : |A k t - Z t| ≤ 15/4 := by
    dsimp only [A,Z]; exact abs_le.mpr ⟨by linarith [hr.1,hz.2], by linarith [hr.2,hz.1]⟩
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- A tail correction integrated over every tail cell at its original mass. -/
def paperTailCorrection (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2/(c.K:ℝ))*∑ k ∈ paperTailScales c, paperTailGate c k *
    (φ (paperBranch c z k.val t) *
      (paperBranch c z (paperBuffer c) t - paperBranch c z k.val t))

theorem paperTailCorrection_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (paperTailCorrection c z φ) := by
  unfold paperTailCorrection
  refine continuous_const.mul (continuous_finsetSum _ ?_)
  intro k _
  have hk := paperBranch_continuous c z hs hs' k.val
  exact continuous_const.mul ((hφ.comp hk).mul ((paperBranch_continuous c z hs hs' _).sub hk))

theorem paper_tail_weighted_transfer (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {φ : ℝ → ℝ} {B M : ℝ} (hc : Continuous φ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hφ : ∀ x ∈ Icc (1/4:ℝ) 4, |φ x| ≤ M)
    (hscale : ∀ k : Fin c.K, paperBuffer c+20 ≤ k.val →
      |timeMean c.S (fun t => φ (paperBranch c z k.val t) *
        (paperBranch c z (paperBuffer c) t-paperBranch c z k.val t))| ≤ B) :
    |timeMean c.S (paperTailCorrection c z φ)| ≤ B + 48*M*20/(c.K:ℝ) := by
  let Z := paperBranch c z (paperBuffer c)
  let A (k : Fin c.K) := paperBranch c z k.val
  let f (k : Fin c.K) (t : ℝ) := φ (A k t)*(Z t-A k t)
  have hA (k : Fin c.K) : Continuous (A k) := paperBranch_continuous c z hs hs' k.val
  have hZ : Continuous Z := paperBranch_continuous c z hs hs' _
  apply PotentialAverages.mean_tail (paperTailScales c) (paperFarScales c) (paperNearScales c)
    (paperTailGate c) (Nat.cast_pos.mpr c.K_pos) c.S_pos f (Finset.filter_subset ..)
    (fun k _ => (paperTailGate_range c k).1) (fun k _ => (paperTailGate_range c k).1)
    hB hM (paperTail_split c) (paperTail_mass c) (paperNear_mass_le c)
  · exact fun k _ => ((hc.comp (hA k)).mul (hZ.sub (hA k))).intervalIntegrable ..
  · exact fun k hk => hscale k (Finset.mem_filter.mp hk).2
  · intro k _ t ht
    dsimp only [f]
    rw [abs_mul]
    have ha := paperBranch_range c z hs hs' k.val ht.1
    have hz := paperBranch_range c z hs hs' (paperBuffer c) ht.1
    apply mul_le_mul (hφ _ ha) _ (abs_nonneg _) hM
    dsimp only [Z,A]
    exact abs_le.mpr ⟨by linarith [ha.2,hz.1], by linarith [ha.1,hz.2]⟩

/-- The full head correction for the numerical certificate. -/
theorem paper_head_potential_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    |timeMean c.S (fun t => P (paperBranch c z (paperBuffer c) t) (paperFullTail c z t) *
      (paperHeadMean c z t - paperBranch c z (paperBuffer c) t))| ≤
      16*0.521585*ErrorLedger.h₀ c + 48*0.1073058*ErrorLedger.h₁ + 180*0.1040155*20/(c.K:ℝ) := by
  apply paper_head_weighted_transfer c z hs hs' (H := P) (L := 0.1040155) (by norm_num)
    ((p₁_continuous.comp continuous_fst).add (p₂_continuous.comp continuous_snd)) _
    (paper_head_potential_scale c z hs hs')
  intro x _ v _ w _
  simpa only [P, add_sub_add_left_eq_sub] using p₂_lip v w

def paperTailPotential := paperTailCorrection c z (Q c)

/-- The full tail correction for the numerical certificate. -/
theorem paper_tail_potential_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    |timeMean c.S (paperTailPotential c z)| ≤
      12*ErrorLedger.MQ c*ErrorLedger.h₀ c + 16*0.0120799*ErrorLedger.h₁ + 48*ErrorLedger.MQ c*20/(c.K:ℝ) := by
  have hMQ : 0 ≤ ErrorLedger.MQ c := by cases c <;> norm_num [ErrorLedger.MQ]
  have h0 : 0 ≤ ErrorLedger.h₀ c := (div_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (mul_nonneg c.S_pos.le (paperRate_pos 0).le)).trans (paperRate_boundary c ⟨0,c.K_pos⟩)
  have h1 : 0 ≤ ErrorLedger.h₁ := by unfold ErrorLedger.h₁; positivity
  exact paper_tail_weighted_transfer c z hs hs' (Q_continuous c) (by positivity) hMQ
    (fun _ h => Q_abs c h) (paper_tail_potential_scale c z hs hs')

end MatrixRun
end Feedback
