import OccFrozen
import OccKernel
import OccTraceLocal

/-! Smoothing the security drift. Keeping the signed deficit loses only the
one-sided excess of the outer mixture after one further uniform delay. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

/-- Averaging the pointwise security inequality; the integrability
hypotheses are supplied by boundedness of every lag signal. -/
theorem mean_energy (M W : LagKernel) (hM : IsAverage M) (hW : IsAverage W)
    (eta delta defic bad : Signal) (s e ν : ℝ)
    (he : Bounded eta) (hD : Bounded delta)
    (hdef : UnitSignal defic) (hbad : UnitSignal bad)
    (hp : ∀ i, e*eta i ≤ (1-s)*delta i +
      (3/4)*(W defic i) - defic i + ν + 2*bad i)
    (n : ℕ) (ζ : ℝ) (hρ : (3/4)*M (W defic) n ≤ M defic n + ζ) :
    e*M eta n ≤ (1-s)*M delta n + ν + ζ + 2*M bad n := by
  have hf := b_unit hdef
  have hb := b_unit hbad
  have hw := hW.bounded hf
  have ha := b_mul (1-s) hD
  have hc := b_mul (3/4) hw
  have hd := b_sub (b_add ha hc) hf
  have huv := hM.mono (b_mul e he)
    (b_add (b_add hd (b_const ν)) (b_mul 2 hb)) hp n
  rw [hM.smul e he, hM.add (b_add hd (b_const ν)) (b_mul 2 hb),
    hM.add hd (b_const ν), hM.const, hM.smul 2 hb, hM.sub (b_add ha hc) hf,
    hM.add ha hc, hM.smul (1-s) hD, hM.smul (3/4) hw] at huv
  linarith only [hρ,huv]

/-- Truncating the raw excess at zero loses nothing in this direction,
including on the padded part of the history. -/
theorem mean_delta_le (M : LagKernel) (hM : IsAverage M)
    (delta b : Signal) (e : ℝ) (hD : Bounded delta) (hb : Bounded b)
    (hp : ∀ i, delta i ≤ 1/4-e+b i) (n : ℕ) :
    M delta n ≤ 1/4-e+M b n := by
  have h := hM.mono hD (b_add (b_const (1/4-e)) hb) hp n
  rwa [hM.add (b_const (1/4-e)) hb, hM.const] at h

/-- The largest-rank tail comparison for one uniform step charges at
most three quarters of its coupling error. -/
theorem one_step_drift {M W : LagKernel} (hM : IsAverage M)
    (f : Signal) (hf : UnitSignal f) (n : ℕ) (ζ : ℝ)
    (h : M (W f) n ≤ (1+1/6)*M f n + ζ) :
    (3/4)*M (W f) n ≤ M f n + (3/4)*ζ := by
  have hnon := hM.mono (b_const 0) (b_unit hf) (fun i => (hf i).1) n
  rw [hM.const] at hnon
  linarith only [h,hnon]

end Feedback.OccTrace
