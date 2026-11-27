import Feedback.ApproximateMeterSum
import HostCost.HostGridBridge

/-! Compute an anchored center in a common integer representation. Each
coordinate reads one previously materialized bank column. Normalizing the
output fractions is unnecessary for the representation theorem. -/
namespace Feedback.HostCenterCost
open ApproximateMeter ApproximatePrimitives
open scoped BigOperators

variable {K m : ℕ}

private def cell (kd h3 anchor : ℤ) (counts : Vector ℤ K) : Charged ℤ :=
  let total := sum counts
  let left := op .mul kd anchor
  let right := op .mul h3 total.value
  let num := op .add left.value right.value
  ⟨num.value, total.ticks + left.ticks + right.ticks + num.ticks⟩

/-- Four shared products and K additions, two products and one final
addition per coordinate. Materialization evaluates each coordinate once. -/
def materialize (D H : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K) :
    Charged (Vector ℤ m × ℤ) :=
  let kd := op .mul K D
  let h3 := op .mul 3 H
  let kdh := op .mul kd.value H
  let den := op .mul 4 kdh.value
  let nums := vector (fun i : Fin m => cell kd.value h3.value a[i]
    (Vector.ofFn (fun k : Fin K => b[k][i])))
  ⟨(nums.value,den.value), kd.ticks+h3.ticks+kdh.ticks+den.ticks+nums.ticks⟩

theorem materialize_num (D H : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K) (i : Fin m) :
    (materialize D H a b).value.1[i] = ((K:ℤ)*D)*a[i] + (3*(H:ℤ))*(∑ k : Fin K, b[k][i]) := by
  simp [materialize, cell, op, eval, vector, sum_value]

theorem materialize_den (D H : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K) :
    (materialize D H a b).value.2 = 4*(((K:ℤ)*D)*H) := rfl

def decode (r : Vector ℤ m × ℤ) (i : Fin m) : ℚ := (r.1[i] : ℚ)/r.2

theorem qanchor_eq (D H : ℕ) (hD : 0<D) (hH : 0<H) (hK : 0<K)
    (a : Vector ℤ m) (b : Vector (Vector ℤ m) K) (i : Fin m) :
    decode (materialize D H a b).value i =
      ApproximateGrid.qanchor (fun j : Fin m => (a[j] : ℚ)/H)
        (fun (k : Fin K) (j : Fin m) => (b[k][j] : ℚ)/D) i := by
  have kd : (D:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have kh : (H:ℚ) ≠ 0 := by exact_mod_cast hH.ne'
  have kk : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [decode, materialize_num, materialize_den]
  simp only [ApproximateGrid.qanchor, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, Int.cast_ofNat, ← Finset.sum_div]
  field_simp

/-- The row exposed by the actual rational run, including the final vector
cache in storedRow, is the row decoded from the metered common denominator. -/
theorem center_eq (c : Clock) (H : ℕ) (hH : 0 < H) [NeZero m]
    (anchor : ApproximateRun.Row m) (bank : ApproximateRun.Bank m)
    (a : Vector ℤ m) (b : Vector (Vector ℤ m) c.K)
    (ha : ∀ i : Fin m, anchor.1 i = (a[i] : ℚ)/H)
    (hb : ∀ (k : Fin c.K) (i : Fin m), (bank k.val).1 i = (b[k][i] : ℚ)/ApproximateGrid.qD c m)
    (i : Fin m) :
    decode (materialize (ApproximateGrid.qD c m) H a b).value i =
      (ApproximateRun.center c anchor bank).1 i := by
  have hD : 0 < ApproximateGrid.qD c m := by rw [ApproximateGrid.qD_eq]; exact c.D_pos (NeZero.pos m)
  rw [qanchor_eq _ _ hD hH c.K_pos, ApproximateRun.center, ApproximateRun.storedRow_eq]
  simp only [ApproximateGrid.qcenter, ApproximateGrid.qanchor, ha, hb]

private theorem total_bounds (b : Vector (Vector ℤ m) K) (D : ℕ) (i : Fin m)
    (hb : ∀ (k : Fin K) (j : Fin m), 0 ≤ b[k][j] ∧ b[k][j] ≤ D) :
    0 ≤ ∑ k : Fin K, b[k][i] ∧ (∑ k : Fin K, b[k][i]) ≤ (K:ℤ)*D := by
  refine ⟨Finset.sum_nonneg (fun k _ => (hb k i).1), ?_⟩
  calc
    _ ≤ ∑ _k : Fin K, (D:ℤ) := Finset.sum_le_sum (fun k _ => (hb k i).2)
    _ = _ := by simp

theorem num_bounds (D H : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K)
    (ha : ∀ j : Fin m, 0 ≤ a[j] ∧ a[j] ≤ H)
    (hb : ∀ (k : Fin K) (j : Fin m), 0 ≤ b[k][j] ∧ b[k][j] ≤ D) (i : Fin m) :
    0 ≤ (materialize D H a b).value.1[i] ∧
      (materialize D H a b).value.1[i] ≤ (materialize D H a b).value.2 := by
  rw [materialize_num, materialize_den]
  obtain ⟨hn,hu⟩ := total_bounds b D i hb
  have hp : 0 ≤ (K:ℤ)*D := by positivity
  have hh : 0 ≤ 3*(H:ℤ) := by positivity
  constructor
  · exact add_nonneg (mul_nonneg hp (ha i).1) (mul_nonneg hh hn)
  · calc
      _ ≤ ((K:ℤ)*D)*H+(3*(H:ℤ))*((K:ℤ)*D) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha i).2 hp) (mul_le_mul_of_nonneg_left hu hh)
      _ = _ := by ring

theorem materialize_ticks (D H B : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K)
    (hK : K ≤ 2^B) (hD : D ≤ 2^B) (hH : H ≤ 2^B)
    (ha : ∀ j : Fin m, 0 ≤ a[j] ∧ a[j] ≤ H)
    (hb : ∀ (k : Fin K) (j : Fin m), 0 ≤ b[k][j] ∧ b[k][j] ≤ D) :
    (materialize D H a b).ticks ≤ (4+m*(K+3))*(3*B+4)^2 := by
  let P : ℤ := 2^B
  let E := 3*B+2
  have kp : (K:ℤ) ≤ P := by dsimp [P]; exact_mod_cast hK
  have dp : (D:ℤ) ≤ P := by dsimp [P]; exact_mod_cast hD
  have ap : (H:ℤ) ≤ P := by dsimp [P]; exact_mod_cast hH
  have p1 : 1 ≤ P := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
  have pn : 0 ≤ P := zero_le_one.trans p1
  have p2 : P ≤ P^2 := by simpa [sq] using mul_le_mul_of_nonneg_right p1 pn
  have p3 : P^2 ≤ P^3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left p1 (sq_nonneg P)
  have pc : (2:ℤ)^E = 4*P^3 := by
    dsimp [E,P]
    rw [pow_add, Nat.mul_comm 3 B, pow_mul]
    ring
  have KD : (K:ℤ)*D ≤ P^2 := by simpa [sq] using mul_le_mul kp dp (Int.natCast_nonneg D) pn
  have KDH : ((K:ℤ)*D)*H ≤ P^3 := by
    simpa [pow_succ] using mul_le_mul KD ap (Int.natCast_nonneg H) (sq_nonneg P)
  have costle (o : Op) (x y : ℤ) (nx : 0 ≤ x) (ny : 0 ≤ y)
      (xu : x ≤ 4*P^3) (yu : y ≤ 4*P^3) : cost o x y ≤ (E+2)^2 := by
    apply costBound_of_abs
    · rw [abs_of_nonneg nx,pc]; exact xu
    · rw [abs_of_nonneg ny,pc]; exact yu
  have h1 := costle .mul K D (by positivity) (by positivity) (by linarith) (by linarith)
  have h2 := costle .mul 3 H (by norm_num) (by positivity) (by linarith) (by linarith)
  have h3 := costle .mul ((K:ℤ)*D) H (by positivity) (by positivity) (by linarith) (by linarith)
  have h4 := costle .mul 4 (((K:ℤ)*D)*H) (by norm_num) (by positivity) (by linarith) (by linarith)
  have hc (i : Fin m) : (cell ((K:ℤ)*D) (3*(H:ℤ)) a[i]
      (Vector.ofFn (fun k : Fin K => b[k][i]))).ticks ≤ (K+3)*(E+2)^2 := by
    obtain ⟨lo,hi⟩ := total_bounds b D i hb
    let total := ∑ k : Fin K, b[k][i]
    have htotal : total ≤ P^2 := hi.trans KD
    let v := Vector.ofFn (fun k : Fin K => b[k][i])
    have hvsum : (sum v).value = total := by simp [v,total,sum_value]
    have hs := sum_ticks v E (fun k => by simpa [v] using (hb k i).1)
      (by simpa [v,total,pc] using (show total ≤ 4*P^3 by linarith))
    have hl := costle .mul ((K:ℤ)*D) a[i] (by positivity) (ha i).1 (by linarith) (by linarith [(ha i).2])
    have hr := costle .mul (3*(H:ℤ)) total (by positivity) lo (by linarith) (by linarith)
    have left : ((K:ℤ)*D)*a[i] ≤ P^3 := (mul_le_mul_of_nonneg_left (ha i).2 (by positivity)).trans KDH
    have right : (3*(H:ℤ))*total ≤ 3*P^3 := calc
      _ = 3*(total*H) := by ring
      _ ≤ 3*(P^2*P) := mul_le_mul_of_nonneg_left (mul_le_mul htotal ap (by positivity) (sq_nonneg P)) (by norm_num)
      _ = _ := by ring
    have hz := costle .add (((K:ℤ)*D)*a[i]) ((3*(H:ℤ))*total)
      (mul_nonneg (by positivity) (ha i).1) (mul_nonneg (by positivity) lo) (by linarith) (by linarith)
    change (sum v).ticks + cost .mul ((K:ℤ)*D) a[i] + cost .mul (3*(H:ℤ)) (sum v).value +
      cost .add (((K:ℤ)*D)*a[i]) ((3*(H:ℤ))*(sum v).value) ≤ _
    rw [hvsum]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs hl) hr) hz).trans_eq (by ring)
  have hv := vector_ticks_le _ _ hc
  change cost .mul K D + cost .mul 3 H + cost .mul ((K:ℤ)*D) H +
    cost .mul 4 (((K:ℤ)*D)*H) + _ ≤ _
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) hv).trans_eq
    (by dsimp [E]; ring)

/-- Every stored numerator, and their shared denominator, fit in the
signed width used by the schoolbook-cost bound. -/
theorem materialize_width (D H B : ℕ) (a : Vector ℤ m) (b : Vector (Vector ℤ m) K)
    (hK : K ≤ 2^B) (hD : D ≤ 2^B) (hH : H ≤ 2^B)
    (ha : ∀ j : Fin m, 0 ≤ a[j] ∧ a[j] ≤ H)
    (hb : ∀ (k : Fin K) (j : Fin m), 0 ≤ b[k][j] ∧ b[k][j] ≤ D) :
    bits (materialize D H a b).value.2 ≤ 3*B+4 ∧
    ∀ i : Fin m, bits (materialize D H a b).value.1[i] ≤ 3*B+4 := by
  have den : (materialize D H a b).value.2 ≤ (2:ℤ)^(3*B+2) := by
    rw [materialize_den, pow_add, Nat.mul_comm 3 B, pow_mul]
    have hk : (K:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hK
    have hd : (D:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hD
    have hh : (H:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hH
    calc
      4*(((K:ℤ)*D)*H) ≤ 4*(((2:ℤ)^B*(2:ℤ)^B)*(2:ℤ)^B) := by
        gcongr
      _ = _ := by ring
  have width (z : ℤ) (hn : 0 ≤ z) (hu : z ≤ (2:ℤ)^(3*B+2)) : bits z ≤ 3*B+4 := by
    apply bitsBound z (3*B+2)
    have hz : (z.natAbs : ℤ) = z := by rw [Int.natCast_natAbs,abs_of_nonneg hn]
    rw [← hz] at hu
    exact_mod_cast hu
  exact ⟨width _ (by rw [materialize_den]; positivity) den,
    fun i => width _ (num_bounds D H a b ha hb i).1 ((num_bounds D H a b ha hb i).2.trans den)⟩

/-- The persistent state uses natural grid counts. Promotion to the
signed representation preserves every numerator and needs no arithmetic. -/
def fromCounts (c : Clock) (H : ℕ) (a : Vector ℕ m) (b : HostGridBridge.Counts c m) :
    Charged (Vector ℤ m × ℤ) :=
  materialize (ApproximateGrid.qD c m) H (a.map Int.ofNat) (b.map (·.map Int.ofNat))

theorem fromCounts_eq [NeZero m] (c : Clock) (H : ℕ) (hH : 0<H)
    (a : Vector ℕ m) (b : HostGridBridge.Counts c m) (anchor : ApproximateRun.Row m)
    (bank : ApproximateRun.Bank m) (ha : HostGridBridge.RepresentsRow H a anchor)
    (hb : HostGridBridge.Represents c b bank) (i : Fin m) :
    decode (fromCounts c H a b).value i = (ApproximateRun.center c anchor bank).1 i := by
  exact center_eq c H hH anchor bank _ _ (fun j => by simpa using (ha j).symm)
    (fun k j => by simpa using (hb k j).symm) i

/-- At any encoded bank state the coordinate bounds used by the meter
are consequences of decoding to simplex rows. -/
theorem fromCounts_budget [NeZero m] (c : Clock) (H B : ℕ) (hH : 0<H)
    (a : Vector ℕ m) (b : HostGridBridge.Counts c m) (anchor : ApproximateRun.Row m)
    (bank : ApproximateRun.Bank m) (ha : HostGridBridge.RepresentsRow H a anchor)
    (hb : HostGridBridge.Represents c b bank) (hK : c.K ≤ 2^B)
    (hD : ApproximateGrid.qD c m ≤ 2^B) (hH' : H ≤ 2^B) :
    (fromCounts c H a b).ticks ≤ (4+m*(c.K+3))*(3*B+4)^2 ∧
    bits (fromCounts c H a b).value.2 ≤ 3*B+4 ∧
    ∀ i : Fin m, bits (fromCounts c H a b).value.1[i] ≤ 3*B+4 := by
  have hD' : 0 < ApproximateGrid.qD c m := by rw [ApproximateGrid.qD_eq]; exact c.D_pos (NeZero.pos m)
  have ah (i : Fin m) : 0 ≤ (a.map Int.ofNat)[i] ∧ (a.map Int.ofNat)[i] ≤ (H:ℤ) := by
    have ht := (HostGridBridge.counts_invariant hH _ anchor ha).2 i
    simpa using And.intro (Int.natCast_nonneg a[i]) (Int.ofNat_le.mpr ht)
  have bh (k : Fin c.K) (i : Fin m) :
      0 ≤ (b.map (·.map Int.ofNat))[k][i] ∧ (b.map (·.map Int.ofNat))[k][i] ≤ (ApproximateGrid.qD c m:ℤ) := by
    have ht := (HostGridBridge.counts_invariant hD' _ (bank k.val) (hb k)).2 i
    simpa using And.intro (Int.natCast_nonneg b[k][i]) (Int.ofNat_le.mpr ht)
  exact ⟨materialize_ticks _ H B _ _ hK hD hH' ah bh,
    materialize_width _ H B _ _ hK hD hH' ah bh⟩

end Feedback.HostCenterCost
