import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact equal-mass panels for the descending coefficient in Appendix B. -/
noncomputable section
namespace Feedback.Head
open MeasureTheory Set

def prefixMass (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, c y

private theorem interval_sub {L x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L)
    (hxy : x ≤ y) : uIcc x y ⊆ uIcc 0 L := by
  rw [uIcc_of_le hxy, uIcc_of_le (hx.1.trans hx.2)]
  exact Icc_subset_Icc hx.1 hy.2

private theorem prefix_sub {L x y : ℝ} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 L) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L)
    (hxy : x ≤ y) :
    ∫ w in x..y, c w = prefixMass c y-prefixMass c x := by
  have had := intervalIntegral.integral_add_adjacent_intervals
    (hc.mono_set (interval_sub ⟨le_refl 0, hx.1.trans hx.2⟩ hx hx.1))
    (hc.mono_set (interval_sub hx hy hxy))
  unfold prefixMass
  linarith only [had]

private theorem strictMono_prefix {L : ℝ} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 L) (hl : ∀ x ∈ Icc 0 L, 1/4 ≤ c x) :
    StrictMonoOn (prefixMass c) (Icc 0 L) := by
  intro x hx y hy hxy
  have hb := intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const
    (hc.mono_set (interval_sub hx hy hxy.le)) (fun t ht => hl t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
  rw [prefix_sub hc hx hy hxy.le, intervalIntegral.integral_const, smul_eq_mul] at hb
  linarith

/-- A proportion p counts up from the low outgoing endpoint. Thus p=0
is located at the end of the head and p=1 at its beginning. -/
structure HeadCuts (c : ℝ → ℝ) (L : ℝ) where
  cut : ℝ → ℝ
  mem : ∀ p ∈ Icc 0 1, cut p ∈ Icc 0 L
  mass : ∀ p ∈ Icc 0 1, prefixMass c (cut p) = (1-p)*prefixMass c L
  strictAnti : StrictAntiOn cut (Icc 0 1)
  start : cut 1 = 0
  finish : cut 0 = L

/-- Construct the partition from the actual profile by inversion of its
continuous, strictly increasing mass integral. -/
def equalMassCuts {L : ℝ} {c : ℝ → ℝ} (hL : 0 < L) (hc : IntervalIntegrable c volume 0 L)
    (hl : ∀ x ∈ Icc 0 L, 1/4 ≤ c x) : HeadCuts c L := by
  classical
  have h0 : prefixMass c 0 = 0 := by simp [prefixMass]
  have hm := strictMono_prefix hc hl
  have ht : 0 < prefixMass c L := by
    simpa only [h0] using hm (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL
  have hci : ContinuousOn (prefixMass c) (Icc 0 L) := by
    change ContinuousOn (fun x => ∫ y in (0:ℝ)..x, c y) (Icc 0 L)
    simpa only [uIcc_of_le hL.le] using
      (hc.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).continuousOn
  have hex (p : ℝ) (hp : p ∈ Icc 0 1) : ∃ x ∈ Icc 0 L,
      prefixMass c x = (1-p)*prefixMass c L := by
    apply intermediate_value_Icc hL.le hci
    rw [h0]
    refine ⟨mul_nonneg (sub_nonneg.mpr hp.2) ht.le, ?_⟩
    nlinarith only [mul_nonneg hp.1 ht.le]
  let cut (p : ℝ) := if hp : p ∈ Icc (0:ℝ) 1 then (hex p hp).choose else 0
  have spec (p : ℝ) (hp : p ∈ Icc 0 1) :
      cut p ∈ Icc 0 L ∧ prefixMass c (cut p) = (1-p)*prefixMass c L := by
    simpa only [cut, dif_pos hp] using (hex p hp).choose_spec
  refine ⟨cut, fun p hp => (spec p hp).1, fun p hp => (spec p hp).2, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    apply (hm.lt_iff_lt (spec q hq).1 (spec p hp).1).mp
    rw [(spec q hq).2, (spec p hp).2]
    exact mul_lt_mul_of_pos_right (by linarith) ht
  · have h := spec 1 (right_mem_Icc.mpr zero_le_one)
    exact hm.injOn h.1 (left_mem_Icc.mpr hL.le) (by simp [h.2, h0])
  · have h := spec 0 (left_mem_Icc.mpr zero_le_one)
    exact hm.injOn h.1 (right_mem_Icc.mpr hL.le) (by simp [h.2])

/-- Every pair of panel boundaries carries precisely its share of head mass. -/
theorem HeadCuts.panelMass {c : ℝ → ℝ} {L l h : ℝ} (q : HeadCuts c L)
    (hc : IntervalIntegrable c volume 0 L) (hl : l ∈ Icc 0 1)
    (hh : h ∈ Icc 0 1) (hlh : l ≤ h) :
    (∫ x in q.cut h..q.cut l, c x) = (h-l)*prefixMass c L := by
  rw [prefix_sub hc (q.mem h hh) (q.mem l hl) (q.strictAnti.antitoneOn hl hh hlh),
    q.mass h hh, q.mass l hl]
  ring

/-- A point between the two cuts has its raw column coefficient between
the exact t-coordinate endpoints. -/
theorem HeadCuts.coefficient_mem {c : ℝ → ℝ} {L D H l h x : ℝ} (q : HeadCuts c L)
    (hc : IntervalIntegrable c volume 0 L) (hcmin : ∀ w ∈ Icc 0 L, 1/4 ≤ c w)
    (hH : 0 ≤ H) (hl : l ∈ Icc 0 1) (hh : h ∈ Icc 0 1)
    (hx : x ∈ Icc (q.cut h) (q.cut l)) :
    D-H*prefixMass c x ∈ Icc (D-H*(1-l)*prefixMass c L) (D-H*(1-h)*prefixMass c L) := by
  have hw : x ∈ Icc 0 L := ⟨(q.mem h hh).1.trans hx.1, hx.2.trans (q.mem l hl).2⟩
  have mono := (strictMono_prefix hc hcmin).monotoneOn
  have h1 := mul_le_mul_of_nonneg_left (mono hw (q.mem l hl) hx.2) hH
  have h2 := mul_le_mul_of_nonneg_left (mono (q.mem h hh) hw hx.1) hH
  rw [q.mass l hl] at h1
  rw [q.mass h hh] at h2
  constructor <;> linarith only [h1,h2]

/-- On the manuscript's 32 equal t-panels the common factor is 2u/96
when u denotes 3/2 times the total head mass. -/
theorem HeadCuts.panelMass32 {c : ℝ → ℝ} {L : ℝ} (q : HeadCuts c L)
    (hc : IntervalIntegrable c volume 0 L) (i : Fin 32) :
    (∫ x in q.cut ((((i:ℕ):ℝ)+1)/32)..q.cut (((i:ℕ):ℝ)/32), c x) =
      2*((3/2)*prefixMass c L)/96 := by
  have hi : (i.val : ℝ) < 32 := by exact_mod_cast i.isLt
  have hj : (i.val : ℝ)+1 ≤ 32 := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have h := q.panelMass hc (l := ((i:ℕ):ℝ)/32) (h := (((i:ℕ):ℝ)+1)/32)
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  rw [h]
  ring

/-- Lower bounds on the actual integrand on the 32 closed panels sum to
a bound on the full integral. Endpoints require no independent assumption. -/
theorem HeadCuts.panel_lower_sum {c g : ℝ → ℝ} {L : ℝ} (q : HeadCuts c L)
    (hc : IntervalIntegrable c volume 0 L) (hg : IntervalIntegrable g volume 0 L)
    (w : Fin 32 → ℝ) (hw : ∀ i : Fin 32, ∀ x ∈
      Icc (q.cut ((((i:ℕ):ℝ)+1)/32)) (q.cut (((i:ℕ):ℝ)/32)), w i*c x ≤ g x) :
    (∑ i : Fin 32, w i * (2*((3/2)*prefixMass c L)/96)) ≤ ∫ x in (0:ℝ)..L, g x := by
  let a := fun k : ℕ => q.cut ((k:ℝ)/32)
  have frac (k : ℕ) (hk : k ≤ 32) : (k:ℝ)/32 ∈ Icc (0:ℝ) 1 := by
    have h' : (k:ℝ) ≤ 32 := by exact_mod_cast hk
    exact ⟨by positivity, by linarith⟩
  have amem (k : ℕ) (hk : k ≤ 32) : a k ∈ Icc 0 L := q.mem _ (frac k hk)
  have ale (k : ℕ) (hk : k < 32) : a (k+1) ≤ a k := by
    apply q.strictAnti.antitoneOn (frac k hk.le) (frac (k+1) hk)
    push_cast
    linarith
  have hpoint (i : Fin 32) :
      w i*(2*((3/2)*prefixMass c L)/96) ≤
        -(∫ x in a i.val..a (i.val+1), g x) := by
    have sub := interval_sub (amem (i.val+1) i.isLt) (amem i.val i.isLt.le) (ale i.val i.isLt)
    rw [← intervalIntegral.integral_symm]
    have hmass : (∫ x in a (i.val+1)..a i.val, c x) =
        2*((3/2)*prefixMass c L)/96 := by simpa [a] using q.panelMass32 hc i
    rw [← hmass, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (ale i.val i.isLt) ((hc.mono_set sub).const_mul _)
      (hg.mono_set sub) (by simpa [a] using hw i)
  calc
    _ ≤ ∑ i : Fin 32, -(∫ x in a i.val..a (i.val+1), g x) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = -(∫ x in a 0..a 32, g x) := by
      rw [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range
        (fun k => ∫ x in a k..a (k+1), g x)]
      congr 1
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro k hk
      exact (hg.mono_set
        (interval_sub (amem (k+1) hk) (amem k hk.le) (ale k hk))).symm
    _ = _ := by
      have ea : a 0 = L := by simpa [a] using q.finish
      have eb : a 32 = 0 := by simpa [a] using q.start
      rw [ea, eb, ← intervalIntegral.integral_symm]

end Feedback.Head
