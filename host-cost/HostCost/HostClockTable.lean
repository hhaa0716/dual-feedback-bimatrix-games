import Feedback.ClockRational
import Feedback.ApproximateMeterBasic

/-! Integer clock preparation. A forward pass generates ascending
numerators by multiplication by 64. Reversing the materialized vector
places the entries in the scale order. Only the final multiplication by
the row dimension depends on the game. -/
namespace Feedback.HostClockTable
open ApproximatePrimitives ApproximateMeter ClockRational

set_option compiler.extract_closed false

private def times (a b : ℕ) : Charged ℕ :=
  let p := op .mul a b
  ⟨p.value.toNat,p.ticks⟩

private def plus (a b : ℕ) : Charged ℕ :=
  let p := op .add a b
  ⟨p.value.toNat,p.ticks⟩

/-- Keep the next numerator separately, so every vector entry is computed
once. The final unused multiplication is also charged. -/
private def ascending (a : ℕ) : (n : ℕ) → Charged (Vector ℕ n × ℕ)
  | 0 => ⟨(#v[],a),0⟩
  | n+1 =>
    let r := ascending a n
    let s := times r.value.2 64
    ⟨(r.value.1.push r.value.2,s.value),r.ticks+s.ticks⟩

private theorem ascending_next (a n : ℕ) : (ascending a n).value.2 = a*64^n := by
  induction n with
  | zero => simp [ascending]
  | succ n ih =>
    change (ascending a n).value.2*64 = _
    rw [ih,pow_succ,Nat.mul_assoc]

private theorem ascending_get (a n : ℕ) (i : ℕ) (hi : i<n) :
    (ascending a n).value.1[i] = a*64^i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((ascending a n).value.1.push (ascending a n).value.2)[i] = _
    by_cases h : i<n
    · rw [Vector.getElem_push_lt h,ih h]
    · obtain rfl : i=n := by omega
      rw [Vector.getElem_push_eq,ascending_next]

structure Table (c : Clock) where
  rates : Vector ℕ c.K
  steps : ℕ
  factor : ℕ

private def numeratorTable (c : Clock) : Charged (Vector ℕ c.K) :=
  let a := ascending (scaleNat c) c.K
  ⟨a.value.1.reverse,a.ticks⟩

private theorem numerator_get (c : Clock) (i : Fin c.K) :
    (numeratorTable c).value[i] = rateNum c i := by
  change ((ascending (scaleNat c) c.K).value.1.reverse)[i.val] = _
  rw [Vector.getElem_reverse i.isLt,ascending_get]
  rfl

private def first (c : Clock) : Fin c.K := ⟨0,c.K_pos⟩

def build (c : Clock) : Charged (Table c) :=
  let table := numeratorTable c
  let raw := times 40 table.value[first c]
  let horizon := times raw.value (invMuNat c)
  let steps := plus horizon.value 1
  let scale := times 100 steps.value
  let factor := times scale.value (invMuNat c)
  ⟨⟨table.value,steps.value,factor.value⟩,
   table.ticks+raw.ticks+horizon.ticks+steps.ticks+scale.ticks+factor.ticks⟩

theorem build_rate (c : Clock) (i : Fin c.K) :
    (build c).value.rates[i] = rateNum c i := numerator_get c i

theorem build_steps (c : Clock) : (build c).value.steps = stepCount c := by
  change 40*(numeratorTable c).value[first c]*invMuNat c+1=_
  rw [numerator_get]
  simp [first,rateNum,stepCount]

theorem build_factor (c : Clock) : (build c).value.factor = 100*stepCount c*invMuNat c := by
  change 100*(build c).value.steps*invMuNat c=_
  rw [build_steps]

def grid {c : Clock} (table : Table c) (m : ℕ) : Charged ℕ :=
  times table.factor m

theorem grid_value (c : Clock) (m : ℕ) :
    (grid (build c).value m).value = gridDen c m := by
  change (build c).value.factor*m=_
  rw [build_factor,gridDen]
  ring

/-- An input-independent exponent for all operands in clock preparation.
The first summand covers the small integer literals as well. -/
def fixedBits (c : Clock) : ℕ :=
  (100 + scaleNat c * 64^c.K + invMuNat c + 100*stepCount c*invMuNat c).size

private theorem ascending_ticks (a K B : ℕ) (ha : a*64^K ≤ 2^B) (h64 : 64 ≤ 2^B)
    (n : ℕ) (hn : n ≤ K) : (ascending a n).ticks ≤ n*(B+2)^2 := by
  induction n with
  | zero => simp [ascending]
  | succ n ih =>
    change (ascending a n).ticks + cost .mul ((ascending a n).value.2:ℤ) (64:ℤ) ≤ _
    rw [ascending_next]
    have hp : a*64^n ≤ 2^B :=
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega : n ≤ K))).trans ha
    have h := costBound .mul (↑(a*64^n):ℤ) 64 B hp (by simpa using h64)
    simpa only [Nat.succ_mul] using Nat.add_le_add (ih (by omega)) h

private theorem constants (c : Clock) :
    100 ≤ 2^(fixedBits c) ∧ scaleNat c*64^c.K ≤ 2^(fixedBits c) ∧
    invMuNat c ≤ 2^(fixedBits c) ∧ 100*stepCount c*invMuNat c ≤ 2^(fixedBits c) := by
  have h := (Nat.lt_size_self (100 + scaleNat c * 64^c.K + invMuNat c +
    100*stepCount c*invMuNat c)).le
  unfold fixedBits
  omega

theorem build_ticks (c : Clock) : (build c).ticks ≤ (c.K+5)*(fixedBits c+2)^2 := by
  obtain ⟨h100,hscale,hinv,hfactor⟩ := constants c
  have hpos : 0 < invMuNat c := by cases c <;> decide
  let F := (numeratorTable c).value[first c]
  have hstep : 40*F*invMuNat c+1 = stepCount c := build_steps c
  have h100P : 100*stepCount c ≤ 2^fixedBits c :=
    (Nat.le_mul_of_pos_right _ hpos).trans hfactor
  have hP : stepCount c ≤ 2^fixedBits c :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<100)).trans h100P
  have hraw' : 40*F*invMuNat c ≤ 2^fixedBits c := by omega
  have hraw : 40*F ≤ 2^fixedBits c := (Nat.le_mul_of_pos_right _ hpos).trans hraw'
  have hF : F ≤ 2^fixedBits c := (Nat.le_mul_of_pos_left _ (by decide : 0<40)).trans hraw
  have ch (o : Op) (x y : ℕ) (hx : x ≤ 2^fixedBits c) (hy : y ≤ 2^fixedBits c) :
      cost o x y ≤ (fixedBits c+2)^2 :=
    costBound o x y _ (by simpa using hx) (by simpa using hy)
  have h₀ := ascending_ticks (scaleNat c) c.K (fixedBits c) hscale (by omega) c.K le_rfl
  have h₁ := ch .mul 40 F (by omega) hF
  have h₂ := ch .mul (40*F) _ hraw hinv
  have h₃ := ch .add (40*F*invMuNat c) 1 hraw' (by omega)
  have h₄ := ch .mul 100 _ h100 hP
  have h₅ := ch .mul (100*stepCount c) _ h100P hinv
  change (ascending (scaleNat c) c.K).ticks + cost .mul 40 (F:ℤ) +
    cost .mul (↑(40*F):ℤ) (invMuNat c) + cost .add (↑(40*F*invMuNat c):ℤ) 1 +
    cost .mul 100 (↑(40*F*invMuNat c+1):ℤ) +
    cost .mul (↑(100*(40*F*invMuNat c+1)):ℤ) (invMuNat c) ≤ _
  rw [hstep,Nat.add_mul]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₁ h₃ h₄
  omega

theorem grid_ticks (c : Clock) (m b : ℕ) (hm : m ≤ 2^b) :
    (grid (build c).value m).ticks ≤ (max (fixedBits c) b + 2)^2 := by
  change cost .mul (↑(build c).value.factor:ℤ) m ≤ _
  rw [build_factor]
  apply costBound .mul _ _ (max (fixedBits c) b)
  · exact (constants c).2.2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  · simpa using hm.trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

theorem grid_bound (c : Clock) (m b : ℕ) (hm : m ≤ 2^b) :
    (grid (build c).value m).value ≤ 2^(fixedBits c + b) := by
  change (build c).value.factor*m ≤ _
  rw [build_factor,pow_add]
  exact Nat.mul_le_mul (constants c).2.2.2 hm

theorem build_rate_le_steps (c : Clock) (i : Fin c.K) :
    (build c).value.rates[i] ≤ (build c).value.steps := by
  rw [build_rate,build_steps,stepCount_eq]
  exact rateNum_le_T c i

theorem build_steps_bound (c : Clock) : (build c).value.steps ≤ 2^fixedBits c := by
  have hpos : 0 < invMuNat c := by cases c <;> decide
  rw [build_steps]
  exact ((Nat.le_mul_of_pos_left _ (by decide : 0<100)).trans
    (Nat.le_mul_of_pos_right _ hpos)).trans (constants c).2.2.2

/-- Size of every operand needed by the branch cells, from dimension width
and feedback width directly. -/
theorem branch_cap (c : Clock) (m Q b f : ℕ) (hm : m ≤ 2^b) (hQ : Q ≤ 2^f) :
    (build c).value.steps*(grid (build c).value m).value*Q ≤ 2^(2*fixedBits c+b+f) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (build_steps_bound c) (grid_bound c m b hm)) hQ
  convert h using 1
  rw [← pow_add, ← pow_add]
  congr 1
  omega

end Feedback.HostClockTable
