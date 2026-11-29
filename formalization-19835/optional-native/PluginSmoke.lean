import FastCubeMachine

namespace OptionalPluginSmoke
open FastCubeMachine

private def env : Fin 3 → Interval := fun _ => Interval.literal 4 1

/-- sqrt(4)/1 gives the exact interval [2,2]. -/
theorem accepted : interval env [.var 0, .unary .sqrt 0, .const 1 1, .binary .div 1 2] 3 =
    some (Interval.literal 2 1) := by native_decide

/-- The same interval machine rejects a zero divisor. -/
theorem rejected : interval env [.const 1 1, .const 0 1, .binary .div 0 1] 2 = none := by
  native_decide

#print axioms accepted
#print axioms rejected
end OptionalPluginSmoke
