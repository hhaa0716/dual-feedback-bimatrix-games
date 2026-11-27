import HostCost.HostPhysicalLimits
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Univariate natural polynomials for the exact widths used by a
physical round at its fixed resolution. -/

noncomputable section
namespace Feedback.HostRoundPolynomial
open Polynomial HostPhysicalRound

private def stepPoly (size : ℕ[X]) : ℕ[X] := size*C (oracleRate^2)

private def cachePoly (size : ℕ[X]) : ℕ[X] :=
  let steps := stepPoly size
  let rate : ℕ[X] := C oracleRate
  (size+1)+(steps+1)+(rate+1)+((size+1)+(steps+1)+(rate+1)+1)*(steps+1)

def strategyPoly (size : ℕ[X]) : ℕ[X] := cachePoly size + stepPoly size

def rowPoly (size bits : ℕ[X]) : ℕ[X] := 3*bits+2+80+strategyPoly size

def endpointPoly (size bits : ℕ[X]) : ℕ[X] := 3*rowPoly size bits+1

def upperPoly (size bits : ℕ[X]) : ℕ[X] :=
  size+1+cachePoly size+endpointPoly size bits*(size+1)+stepPoly size

private theorem eval_step (size : ℕ[X]) (x : ℕ) :
    (stepPoly size).eval x = oracleSteps (size.eval x) := by
  simp [stepPoly, oracleSteps]

private theorem eval_cache (size : ℕ[X]) (x : ℕ) :
    (cachePoly size).eval x = cacheWidth (size.eval x) := by
  simp [cachePoly, cacheWidth, ApproximateRoundMeter.polyWidth, eval_step]

theorem eval_strategy (size : ℕ[X]) (x : ℕ) :
    (strategyPoly size).eval x = strategyWidth (size.eval x) := by
  simp [strategyPoly, strategyWidth, eval_cache, eval_step]

theorem eval_row (size bits : ℕ[X]) (x : ℕ) :
    (rowPoly size bits).eval x = rowWidth (size.eval x) (bits.eval x) := by
  simp [rowPoly, rowWidth, eval_strategy]

theorem eval_endpoint (size bits : ℕ[X]) (x : ℕ) :
    (endpointPoly size bits).eval x = endpointWidth (size.eval x) (bits.eval x) := by
  simp [endpointPoly, endpointWidth, eval_row]

theorem eval_upper (size bits : ℕ[X]) (x : ℕ) :
    (upperPoly size bits).eval x = upperWidth (size.eval x) (bits.eval x) := by
  simp [upperPoly, upperWidth, EncodedReadout.width, eval_cache, eval_endpoint, eval_step]

private theorem step_mono {L M : ℕ} (hL : L ≤ M) : oracleSteps L ≤ oracleSteps M := by
  unfold oracleSteps
  gcongr

private theorem cache_mono {L M : ℕ} (hL : L ≤ M) : cacheWidth L ≤ cacheWidth M := by
  have h := step_mono hL
  unfold cacheWidth ApproximateRoundMeter.polyWidth
  gcongr

theorem strategy_mono {L M : ℕ} (hL : L ≤ M) : strategyWidth L ≤ strategyWidth M :=
  Nat.add_le_add (cache_mono hL) (step_mono hL)

theorem row_mono {L M B E : ℕ} (hL : L ≤ M) (hB : B ≤ E) : rowWidth L B ≤ rowWidth M E := by
  have h := strategy_mono hL
  unfold rowWidth
  gcongr

theorem endpoint_mono {L M B E : ℕ} (hL : L ≤ M) (hB : B ≤ E) :
    endpointWidth L B ≤ endpointWidth M E := by
  have h := row_mono hL hB
  unfold endpointWidth
  gcongr

theorem upper_mono {L M B E : ℕ} (hL : L ≤ M) (hB : B ≤ E) :
    upperWidth L B ≤ upperWidth M E := by
  have he := endpoint_mono hL hB
  have hc := cache_mono hL
  have hs := step_mono hL
  unfold upperWidth EncodedReadout.width
  gcongr

#print axioms eval_upper
#print axioms upper_mono

end Feedback.HostRoundPolynomial
