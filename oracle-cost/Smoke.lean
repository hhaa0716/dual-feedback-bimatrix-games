import OracleCost.ApproximateEncodedCost

open Feedback.ApproximateEncodedOracle

/-- On this signed 1 × 2 input the unique minimizing pure column is the
first one at every round. The two final endpoint fractions must coincide. -/
def signedInput (_ : Fin 1) (j : Fin 2) : ℚ := if j = 0 then -1/2 else 1/2

def main : IO Unit := do
  let z := solve signedInput 1
  let r := z.value
  let x := rat (r.rowNumerators[0],r.rowDen)
  let y₀ := rat (r.colNumerators[0],r.colDen)
  let y₁ := rat (r.colNumerators[1],r.colDen)
  unless x = 1 ∧ y₀ = 1 ∧ y₁ = 0 ∧ rat r.lower = -1/2 ∧ rat r.upper = -1/2 do
    throw (IO.userError "Unexpected encoded strategy or payoff")
  unless 0 < z.ticks ∧ z.ticks ≤ oraclePolynomial 2 2 3 6 do
    throw (IO.userError "Unexpected operand charges")
  IO.println s!"x=[{x}]; y=[{y₀},{y₁}]; lower={rat r.lower}; upper={rat r.upper}; ticks={z.ticks}"

#eval main

