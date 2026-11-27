import Feedback.ApproximateCache
import Feedback.ApproximateMeter
import Feedback.ApproximateMinCost

/-! Executable, operand-metered integer kernel for a cached round. Array
passes and the least-price scan are evaluated once. The result projection
is the cache transition used in the readout proof. -/

namespace Feedback.ApproximateRoundMeter
open ApproximatePrimitives ApproximateMeter ApproximateCache
open Finset
variable {m n : ℕ}

theorem vec_ext {α : Type} {u v : Vector α m} (h : ∀ i : Fin m, u[i] = v[i]) : u = v :=
  Vector.ext fun i hi => h ⟨i,hi⟩

def clips (s : ApproximateLP.State m) := vector (fun i : Fin m => op .maximum s[i] 0)

theorem clips_value (s : ApproximateLP.State m) : (clips s).value = clip s := by
  apply vec_ext
  intro i
  change (vector _).value[i] = _
  rw [vector_value]
  simp [clip,op,eval]

theorem sum_eq_amount (w : Vector ℤ m) : (sum w).value = amount w := sum_value w

theorem dots_eq_prices (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) : (dots g w).value = prices g w := by
  apply vec_ext
  intro j
  rw [dots_value]
  simp [prices]

def chooseWeights (s : ApproximateLP.State m) : Charged (Vector ℤ m) :=
  let v := clips s
  let t := sum v.value
  let empty := op .eq t.value 0
  ⟨if empty.value = 1 then Vector.replicate m 1 else v.value, v.ticks + t.ticks + empty.ticks⟩

theorem weights_value (s : ApproximateLP.State m) : (chooseWeights s).value = weights s := by
  simp only [chooseWeights, clips_value, sum_value, op_value, eval, weights]
  split <;> simp_all

structure Data (m n : ℕ) where
  w : Vector ℤ m
  z : ℤ
  j : Fin n
  a : ℤ

def prepare [NeZero n] (g : Fin m → Fin n → ℤ) (s : ApproximateLP.State m) : Charged (Data m n) :=
  let w := chooseWeights s
  let z := sum w.value
  let d := dots g w.value
  let best := ApproximateMinCost.run d.value
  let a := op .ceilDiv d.value[best.1] z.value
  ⟨⟨w.value,z.value,best.1,a.value⟩,w.ticks+z.ticks+d.ticks+best.2+a.ticks⟩

theorem prepare_value [NeZero m] [NeZero n] (g : Fin m → Fin n → ℤ) (s : ApproximateLP.State m) :
    (prepare g s).value = ⟨weights s, ApproximateLP.total s, ApproximateLP.best g s, ApproximateLP.level g s⟩ := by
  have hmin : (ApproximateMinCost.run (prices g (weights s))).1 = lowest (prices g (weights s)) :=
    ApproximateMinCost.pick_eq_lowest _
  simp only [prepare, weights_value, sum_eq_amount, dots_eq_prices, hmin, chosen_eq, op_value, eval]
  rw [level_eq, amount_eq]

def scoreCell (old digit a : ℤ) : Charged ℤ :=
  let d := op .sub digit a
  let z := op .add old d.value
  ⟨z.value, d.ticks+z.ticks⟩

def numeratorCell (old w z denominator : ℤ) : Charged ℤ :=
  let a := op .mul old z
  let b := op .mul w denominator
  let c := op .add a.value b.value
  ⟨c.value, a.ticks+b.ticks+c.ticks⟩

def countCell (old i j : ℤ) : Charged ℤ :=
  let f := op .eq i j
  let z := op .add old f.value
  ⟨z.value, f.ticks+z.ticks⟩

def store (g : Fin m → Fin n → ℤ) (c : Cache m n) (u : Data m n) : Charged (Cache m n) :=
  let scores := vector fun i : Fin m => scoreCell c.scores[i] (g i u.j) u.a
  let nums := vector fun i : Fin m => numeratorCell c.numerators[i] u.w[i] u.z c.denominator
  let counts := vector fun j : Fin n => countCell c.counts[j] (j.val : ℤ) (u.j.val : ℤ)
  let den := op .mul c.denominator u.z
  ⟨⟨scores.value,counts.value,nums.value,den.value⟩,scores.ticks+nums.ticks+counts.ticks+den.ticks⟩

theorem store_value (g : Fin m → Fin n → ℤ) (c : Cache m n) (u : Data m n) :
    (store g c u).value = update g c u.w u.z u.j u.a := by
  have score : (vector fun i : Fin m => scoreCell c.scores[i] (g i u.j) u.a).value =
      Vector.ofFn (fun i : Fin m => c.scores[i] + (g i u.j - u.a)) := by
    apply vec_ext
    intro i
    rw [vector_value]
    simp [scoreCell,op,eval]
  have num : (vector fun i : Fin m => numeratorCell c.numerators[i] u.w[i] u.z c.denominator).value =
      Vector.ofFn (fun i : Fin m => c.numerators[i]*u.z+u.w[i]*c.denominator) := by
    apply vec_ext
    intro i
    rw [vector_value]
    simp [numeratorCell,op,eval]
  have count : (vector fun j : Fin n => countCell c.counts[j] (j.val : ℤ) (u.j.val : ℤ)).value =
      Vector.ofFn (fun j : Fin n => c.counts[j] + if j = u.j then 1 else 0) := by
    apply vec_ext
    intro i
    rw [vector_value]
    simp [countCell,op,eval,Fin.ext_iff]
  simp only [store, update, score, num, count, op_value, eval]

def round [NeZero n] (g : Fin m → Fin n → ℤ) (c : Cache m n) : Charged (Cache m n) :=
  let u := prepare g c.scores
  let v := store g c u.value
  ⟨v.value,u.ticks+v.ticks⟩

theorem round_value [NeZero m] [NeZero n] (g : Fin m → Fin n → ℤ) (c : Cache m n) :
    (round g c).value = step g c := by
  simp only [round, store_value, prepare_value, step_eq]

/-- A loop invokes the metered kernel on the previous materialized state.
The cost field accumulates forward and does not affect any choice. -/
def execute [NeZero n] (g : Fin m → Fin n → ℤ) : ℕ → Charged (Cache m n)
  | 0 => ⟨start m n,0⟩
  | t+1 =>
    let c := execute g t
    let d := round g c.value
    ⟨d.value,c.ticks + d.ticks⟩

theorem execute_value [NeZero m] [NeZero n] (g : Fin m → Fin n → ℤ) (t : ℕ) :
    (execute g t).value = run g t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [execute, run, ih, round_value]

#print axioms execute_value

end Feedback.ApproximateRoundMeter

