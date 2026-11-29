import OccFrozen
import OccKernel

/-! An upper bound for the earlier center's column deficit. At each outer
lag the same column indexes all inner payoffs. The column may change
between different outer lags. -/

namespace Feedback.OccFrozen
open OccKernel

theorem IsAverage.affine {α β : Type*} {H : (α → ℝ) → β → ℝ}
    (h : IsAverage H) (a b : ℝ) {f : α → ℝ} (hf : Bounded f) (d : β) :
    H (fun i => a+b*f i) d = a+b*H f d := by
  rw [h.add (b_const a) (b_mul b hf), h.const, h.smul b hf]

private theorem average_unit_range {H : LagKernel} (h : IsAverage H) {f : Signal}
    (hf : UnitSignal f) (d : ℕ) : H f d ∈ Set.Icc 0 1 := by
  constructor
  · simpa only [h.const] using h.mono (b_const 0) (b_unit hf) (fun i => (hf i).1) d
  · simpa only [h.const] using h.mono (b_unit hf) (b_const 1) (fun i => (hf i).2) d

/-- Average the rounded earlier center across the inner kernels, use the
winner estimate, then integrate its affine tangent across the outer
kernel. The only scalar information at the outer time is the **mean**
best-column deficit `M η n`. -/
theorem delayed_center_deficit {J : Type*} (M W : LagKernel)
    (hM : IsAverage M) (hW : IsAverage W) (j : ℕ → J)
    (a : J → ℝ) (x q : J × ℕ → ℝ) (η : Signal) (k n : ℕ)
    {ν err z e slope : ℝ} (hslope : 0 ≤ slope)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ p, x p ∈ Set.Icc 0 1)
    (hq : ∀ p, q p ∈ Set.Icc 0 1) (hη : UnitSignal η)
    (hround : ∀ i d, x (i,d) ≤ (a i/4+ν)+(3/4)*W (fun b => q (i,b)) d)
    (hbest : ∀ d, a (j d)/4+(3/4)*W (fun b => q (j d,b)) d ≤ η d+ν)
    (hwinner : ∀ i d, W^[k+1] (fun b => q (i,b)) d ≤
      1-(1-W (fun b => q (i,b)) d)^(k+1)+err)
    (htangent : ∀ A u : ℝ, 0 ≤ A → u ∈ Set.Icc 0 1 →
      A/4+(3/4)*(1-(1-u)^(k+1)) ≤ (3/4)*(1-(1-z)^(k+1)) +
        slope * (A/4+(3/4)*u-e))
    (hcap : M η n+ν ≤ e) :
    delayed M W j k x n ≤ (3/4)*(1-(1-z)^(k+1))+ν+(3/4)*err := by
  let v : ℝ := (3/4)*(1-(1-z)^(k+1))+ν+(3/4)*err
  let c : ℝ := v+slope*(ν-e)
  have inner (d : ℕ) : frozen (W^[k]) j x d ≤ c+slope*η d := by
    let i := j d
    let f := fun b => q (i,b)
    have hf : UnitSignal f := fun b => hq (i,b)
    have hx₀ : Bounded (fun b => x (i,b)) := b_unit fun b => hx (i,b)
    have hv := (hW.iter k).mono hx₀
      (b_add (b_const (a i/4+ν)) (b_mul (3/4) (hW.bounded (b_unit hf))))
      (hround i) d
    rw [(hW.iter k).affine (a i/4+ν) (3/4) (hW.bounded (b_unit hf))] at hv
    have hi : (W^[k]) (W f) d = (W^[k+1]) f d := by
      rw [Function.iterate_succ_apply]
    change (W^[k]) (fun b => x (i,b)) d ≤ (a i/4+ν)+(3/4)*(W^[k] (W f)) d at hv
    rw [hi] at hv
    have hwin := hwinner i d
    have ht := htangent (a i) (W f d) (ha i) (average_unit_range hW hf d)
    have hmul := mul_le_mul_of_nonneg_left (hbest d) hslope
    change slope*(a i/4+(3/4)*W f d) ≤ _ at hmul
    change W^[k+1] f d ≤ 1-(1-W f d)^(k+1)+err at hwin
    change (W^[k]) (fun b => x (i,b)) d ≤ _
    dsimp only [c,v]
    linarith
  have havg := hM.mono ((frozen_average (W^[k]) (hW.iter k) j).bounded (b_unit hx))
    (b_add (b_const c) (b_mul slope (b_unit hη))) inner n
  rw [hM.affine c slope (b_unit hη)] at havg
  have hmul := mul_le_mul_of_nonneg_left hcap hslope
  change M (frozen (W^[k]) j x) n ≤ v
  dsimp only [c] at havg
  linarith

end Feedback.OccFrozen
