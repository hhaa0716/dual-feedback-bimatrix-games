import HostCost.HostEndpointOracle

/-! One row, one column, two endpoint rows, and a small oracle resolution.
This finite run checks both sides of the exact-equality acceptance threshold. -/
open Feedback HostEndpointOracle HostEndpointCost

private def single : Table 1 1 := ⟨#v[#v[0]], #v[#v[0]], 1⟩

private def checkOne : Bool :=
  let z := run single 1
  let q := (mix z.value 1 5).value
  let y := column z.value
  decide (0 < z.ticks ∧ 0 < z.value.upper.2 ∧ z.value.upper.1 = 0 ∧
    0 < q.den ∧ q.nums[0] = q.den ∧ 0 < y.den ∧ y.nums[0] = y.den) &&
    (gate z.value 0).value && !(gate z.value (-1)).value

/-- info: true -/
#guard_msgs in
#eval checkOne
