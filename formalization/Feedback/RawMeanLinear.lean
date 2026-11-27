import Feedback.RawWindow

/-! Linear bookkeeping for the signed row and column kernels of (4.9). -/
noncomputable section
open MeasureTheory Set
namespace Feedback

private theorem rawMean_add {S : ℝ} {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 S) (hq : IntervalIntegrable q volume 0 S) :
    timeMean S (fun t => p t+q t) = timeMean S p+timeMean S q := by
  simp only [timeMean,intervalIntegral.integral_add hp hq,add_div]

private theorem rawMean_sub {S : ℝ} {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 S) (hq : IntervalIntegrable q volume 0 S) :
    timeMean S (fun t => p t-q t) = timeMean S p-timeMean S q := by
  simp only [timeMean,intervalIntegral.integral_sub hp hq,sub_div]

private theorem rawMean_scale (S b : ℝ) (p : ℝ → ℝ) :
    timeMean S (fun t => b*p t) = b*timeMean S p := by
  simp only [timeMean,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem raw_mean_bookkeeping {S : ℝ} (hS : 0 ≤ S)
    {p r b e v f q x y : ℝ → ℝ} {K : ℝ → ℝ} {M A I : ℝ}
    (ip : IntervalIntegrable p volume 0 S) (ir : IntervalIntegrable r volume 0 S)
    (ib : IntervalIntegrable b volume 0 S) (ie : IntervalIntegrable e volume 0 S)
    (iv : IntervalIntegrable v volume 0 S) (iF : IntervalIntegrable f volume 0 S)
    (iq : IntervalIntegrable q volume 0 S) (ix : IntervalIntegrable x volume 0 S)
    (iy : IntervalIntegrable y volume 0 S)
    (point : ∀ t ∈ Icc 0 S, p t+f t-q t ≤ r t+b t+e t+v t-(1/4)*x t-(1/5)*y t)
    (kernel : ∀ t ∈ Icc 0 S, r t+b t = K t)
    (max_transfer : timeMean S q ≤ timeMean S f + M)
    (anchor : timeMean S e ≤ A) (initial : timeMean S v ≤ I) :
    timeMean S p ≤ timeMean S K - (1/4)*timeMean S x - (1/5)*timeMean S y + M + A + I := by
  have iX := ix.const_mul (1/4)
  have iY := iy.const_mul (1/5)
  have h := mean_on_window_mono hS ((ip.add iF).sub iq)
    (((((ir.add ib).add ie).add iv).sub iX).sub iY) point
  change timeMean S (fun t => p t+f t-q t) ≤
    timeMean S (fun t => r t+b t+e t+v t-(1/4)*x t-(1/5)*y t) at h
  rw [rawMean_sub (ip.add iF) iq,rawMean_add ip iF,
    rawMean_sub ((((ir.add ib).add ie).add iv).sub iX) iY,
    rawMean_sub (((ir.add ib).add ie).add iv) iX,
    rawMean_add ((ir.add ib).add ie) iv,rawMean_add (ir.add ib) ie,
    rawMean_scale,rawMean_scale] at h
  have hK : timeMean S (fun t => r t+b t) = timeMean S K := by
    unfold timeMean
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hS] at ht
    exact kernel t ht
  rw [hK] at h
  linarith only [h,max_transfer,anchor,initial]

end Feedback
