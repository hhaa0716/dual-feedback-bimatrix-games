import Feedback.Branch
import Feedback.Drift
import Feedback.Profile
import Feedback.Transfer

import Feedback.Trace

namespace Feedback

open scoped BigOperators

namespace HistoryTrace
variable {J : Type*} {K T : ℕ} {h ε s value : ℝ}
variable (z : HistoryTrace J K T h ε s value)

private theorem col_drift (hh : 0 < h) (hh' : h ≤ 1) (hε : 0 ≤ ε)
    {i v t : ℕ} (hi : i < K) (hvt : v ≤ t) (ht : t < T)
    (hd : t-v ≤ window h i) (j : J) :
    |z.colValue t j - z.colValue v j| ≤
      (3/4:ℝ)*(((i+1:ℕ):ℝ)/K + (1/(7*(K:ℝ)) + (T:ℝ)*ε)) := by
  let d := t-v
  have ht' : v+d = t := by dsimp [d]; omega
  have hmove (k : ℕ) (hk : k < K) :
      |z.c k t j - z.c k v j| ≤ min 1 ((d:ℝ)*rate h k) + d*ε := by
    have mov := branch_distance (fun n => z.c k n j) (fun n => z.qc n j) (rate h k) ε v d
      (rate_pos hh k).le hε (fun n => z.c_unit k hk n j) (fun n => z.qc_unit n j)
      (fun n _ hn => z.c_step k hk n (by omega) j)
    simpa only [ht'] using mov
  have hcenter := anchored_drift hh hh' hi hd (fun k => z.c k t j - z.c k v j) hmove
  have hdiff : z.colValue t j - z.colValue v j =
      (3/4:ℝ)*((∑ k ∈ Finset.range K, (z.c k t j - z.c k v j))/K) := by
    unfold colValue anchoredMean
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hdT : (d:ℝ) ≤ T := by exact_mod_cast (show d ≤ T by dsimp [d]; omega)
  linarith only [hcenter, mul_le_mul_of_nonneg_right hdT hε]

private theorem old_regret (hh : 0 < h) (hh' : h ≤ 1) (hε : 0 ≤ ε)
    {i v t : ℕ} (hi : i < K) (hvt : v ≤ t) (ht : t < T)
    (hd : t-v ≤ window h i) :
    z.colValue v (z.best v) - z.colValue v (z.best t) ≤
      (3/2:ℝ)*(((i+1:ℕ):ℝ)/K + (1/(7*(K:ℝ)) + (T:ℝ)*ε)) := by
  have ha := (abs_le.mp (z.col_drift hh hh' hε hi hvt ht hd (z.best v))).1
  have hb := (abs_le.mp (z.col_drift hh hh' hε hi hvt ht hd (z.best t))).2
  have hc : z.colValue t (z.best v) ≤ z.colValue t (z.best t) := z.best_col t ht _
  linarith

theorem history_cap (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (hh : 0 < h) (hh' : h ≤ 1) (hε : 0 ≤ ε) (hK : 0 < K) (hdiv : 256 ∣ K)
    (hβ : 1/(7*(K:ℝ))+(T:ℝ)*ε ≤ 1/65536)
    (t : ℕ) (ht : t<T) (hwarm : window h (3*K/16 - 1) ≤ t) :
    z.slope t < 1/s-5/4-3/20 := by
  let H := 3*K/16
  let β := 1/(7*(K:ℝ))+(T:ℝ)*ε
  let F := fun i : ℕ => profile (((i:ℝ)+1)/K+β)
  have hpos : 0 < s := by linarith
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hH : H ≤ K := by dsimp [H]; omega
  have hfast (i : ℕ) (hi : i < H) :
      (2499/2500:ℝ)*s*F i - (T:ℝ)*ε ≤ z.r i t (z.best t) := by
    have hiK := lt_of_lt_of_le hi hH
    let d := window h i
    let v := t-d
    have hdt : d ≤ t := (window_mono hh (show i ≤ 3*K/16-1 by dsimp [H] at hi; omega)).trans hwarm
    have hvd : v+d=t := Nat.sub_add_cancel hdt
    have hlow (n : ℕ) (hnv : v ≤ n) (hnt : n < v+d) : s*F i ≤ z.qr n (z.best t) := by
      have hn : n < t := hvd ▸ hnt
      have hnT := hn.trans ht
      have hd : t-n ≤ window h i := by change t-n ≤ d; dsimp [v] at hnv; omega
      have hD := z.old_regret hh hh' hε hiK hn.le ht hd
      have hD' : z.colValue n (z.best n) - z.colValue n (z.best t) ≤
          (3/2:ℝ)*(((i:ℝ)+1)/K + β) := by simpa [Nat.cast_add,β] using hD
      have hsep := z.separation n hnT (z.best t)
      change z.rowValue n (z.best t) + s + z.slope n *
        (s - (z.colValue n (z.best n) - z.colValue n (z.best t))) < _ at hsep
      have hfloor : s/4 ≤ z.rowValue n (z.best t) := by linarith [z.anchor_floor n (z.best t)]
      have harg : 0 ≤ ((i:ℝ)+1)/K+β := by positivity
      have h := history_lower hs hs' harg (z.slope_lower n hnT) (z.raw_slope_bound hpos hv n hnT)
        hfloor (z.qr_unit n (z.best t)).1 hD' hsep
      simpa only [F,profile] using h
    have hret := branch_retention (fun n => z.r i n (z.best t)) (fun n => z.qr n (z.best t))
      (rate h i) ε (s*F i) v d (rate_pos hh i).le (rate_le_one hh hh' i) hε
      (z.r_unit i hiK v (z.best t)).1 (fun n _ hn => z.r_step i hiK n (by omega) _) hlow
    rw [hvd] at hret
    have hnF : 0 ≤ s*F i :=
      mul_nonneg hpos.le (show 0 ≤ F i from le_max_left _ _)
    have weight := branch_mass (rate h i) d (rate_pos hh i) (rate_le_one hh hh' i)
      (eight_le_window_mul hh i)
    have dT : (d:ℝ) ≤ T := by exact_mod_cast (hdt.trans ht.le)
    linarith only [hret, mul_le_mul_of_nonneg_right weight hnF, mul_le_mul_of_nonneg_right dT hε]
  have hsum := Finset.sum_le_sum (s := Finset.range H)
    (fun i hi => hfast i (Finset.mem_range.mp hi))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hprof : (202/1000:ℝ)*K ≤ ∑ i ∈ Finset.range H, F i :=
    profile_sum_lower hK hdiv hβ
  have hgain := mul_le_mul_of_nonneg_left hprof (show 0 ≤ (2499/2500:ℝ)*s by positivity)
  have htail : (∑ k ∈ Finset.range H, z.r k t (z.best t)) ≤
      ∑ k ∈ Finset.range K, z.r k t (z.best t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hH)
      (fun k hk _ => (z.r_unit k (Finset.mem_range.mp hk) t (z.best t)).1)
  have err : (T:ℝ)*ε ≤ 1/65536 := by
    have h := show (0:ℝ) ≤ 1/(7*(K:ℝ)) by positivity
    linarith only [hβ,h]
  have hHin : (H:ℝ) ≤ K := by exact_mod_cast hH
  have count_err := mul_le_mul_of_nonneg_right hHin (show 0 ≤ (T:ℝ)*ε by positivity)
  have avg : (2499/2500:ℝ)*s*(202/1000) - (T:ℝ)*ε ≤
      (∑ k ∈ Finset.range K, z.r k t (z.best t))/K := by
    apply (le_div_iff₀ hKr).mpr
    linarith only [hsum, htail, hgain, count_err]
  have hmargin : 3*s/20 ≤ (3/4:ℝ)*((2499/2500:ℝ)*s*(202/1000) - (T:ℝ)*ε) := by
    linarith only [hs,err]
  have final_gain : value/4 + 3*s/20 ≤ z.rowValue t (z.best t) := by
    unfold rowValue anchoredMean
    linarith only [z.security (z.best t), avg, hmargin]
  exact cap_from_gain hpos hv final_gain (z.qr_unit t (z.best t)).2 (z.best_separation t ht)

end HistoryTrace
end Feedback
