import Feedback.ApproximateLP
import Mathlib.Data.Rat.Floor

/-! Integer conversion and streaming dot products on an explicit rational
input table. The common output denominator is intentionally unreduced. -/
namespace Feedback.EncodedReadout

def digit (K : ℕ) (x : ℚ) : ℤ :=
  ((K:ℤ)*(x.num+x.den))/(↑(2*x.den):ℤ)

theorem digit_correct (K : ℕ) (x : ℚ) :
    digit K x = ⌊((K:ℚ)/2)*(x+1)⌋ := by
  unfold digit
  rw [← Rat.floor_intCast_div_natCast]
  congr 1
  push_cast
  conv_rhs => rw [← x.num_div_den]
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  field_simp

theorem digits_correct {m n : ℕ} (A : Fin m → Fin n → ℚ) (K : ℕ) (i : Fin m) (j : Fin n) :
    digit K (A i j) = ApproximateLP.digits A K i j := digit_correct K (A i j)

structure Term where
  num : ℤ
  den : ℕ
  weight : ℤ

def Term.value (e : Term) : ℚ := (e.weight : ℚ)*e.num/e.den

def push (e : Term) (r : ℤ × ℕ) : ℤ × ℕ :=
  (r.1*e.den + (r.2:ℤ)*e.weight*e.num,r.2*e.den)

def read : List Term → ℤ × ℕ := List.foldr push (0,1)

theorem read_den_pos (xs : List Term) (h : ∀ e ∈ xs, 0 < e.den) :
    0 < (read xs).2 := by
  induction xs with
  | nil => decide
  | cons e es ih =>
    exact Nat.mul_pos (ih (fun v hv => h v (.tail _ hv))) (h e (.head _))

theorem read_exact (xs : List Term) (h : ∀ e ∈ xs, 0 < e.den) :
    ((read xs).1 : ℚ) = ((read xs).2 : ℚ)*(xs.map Term.value).sum := by
  induction xs with
  | nil => simp [read]
  | cons e es ih =>
    have hh := ih (fun v hv => h v (.tail _ hv))
    have hd : (e.den : ℚ) ≠ 0 := by exact_mod_cast (h e (.head _)).ne'
    change ((↑((read es).1*(e.den:ℤ) + ((read es).2:ℤ)*e.weight*e.num)):ℚ) =
      ↑((read es).2*e.den)*(e.value+(es.map Term.value).sum)
    push_cast
    rw [hh]
    unfold Term.value
    field_simp
    ring

/-- Each step multiplies four pairs of integers and adds one pair.
The intermediate products are bounded by the same product estimates that
bound the unreduced dot-product numerator. -/
theorem read_size (xs : List Term) (D W : ℕ)
    (h : ∀ e ∈ xs, e.den ≤ D ∧ e.num.natAbs ≤ D ∧ e.weight.natAbs ≤ W) :
    (read xs).2 ≤ D^xs.length ∧
      (read xs).1.natAbs ≤ xs.length*W*D^xs.length := by
  induction xs with
  | nil => simp [read]
  | cons e es ih =>
    obtain ⟨he,hn,hw⟩ := h e (.head _)
    obtain ⟨hd,ha⟩ := ih (fun v hv => h v (.tail _ hv))
    have h₁ := Nat.mul_le_mul ha he
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hd hw) hn
    change (read es).2*e.den ≤ D^(es.length+1) ∧
      ((read es).1*(e.den:ℤ)+ ((read es).2:ℤ)*e.weight*e.num).natAbs ≤
        (es.length+1)*W*D^(es.length+1)
    rw [pow_succ]
    refine ⟨Nat.mul_le_mul hd he, (Int.natAbs_add_le _ _).trans ?_⟩
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

/-- A rational dot product computed without reducing any intermediate
fraction. W is the common denominator of the cached strategy. -/
def dot {n : ℕ} (A : Fin n → ℚ) (w : Fin n → ℤ) (W : ℤ) : ℚ :=
  let xs := List.ofFn (fun i => Term.mk (A i).num (A i).den (w i))
  let r := read xs
  (r.1:ℚ)/((r.2:ℚ)*(W:ℚ))

theorem dot_correct {n : ℕ} (A : Fin n → ℚ) (w : Fin n → ℤ) (W : ℤ) (hW : W ≠ 0) :
    dot A w W = ∑ i, ((w i:ℚ)/W)*A i := by
  let e := fun i => Term.mk (A i).num (A i).den (w i)
  let xs := List.ofFn e
  have hp : ∀ v ∈ xs, 0 < v.den := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact (A i).den_pos
  have hd : ((read xs).2:ℚ) ≠ 0 := by exact_mod_cast (read_den_pos xs hp).ne'
  have hw : (W:ℚ) ≠ 0 := by exact_mod_cast hW
  have hsum : (xs.map Term.value).sum = ∑ i, (w i:ℚ)*A i := by
    dsimp only [xs]
    rw [List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    change (w i:ℚ)*(A i).num/(A i).den = (w i:ℚ)*A i
    rw [mul_div_assoc,Rat.num_div_den]
  change ((read xs).1:ℚ)/((read xs).2*W) = _
  rw [read_exact xs hp,hsum]
  apply (div_eq_iff (mul_ne_zero hd hw)).mpr
  rw [mul_comm _ ((read xs).2*(W:ℚ)),mul_assoc]
  apply congrArg (fun b : ℚ => ((read xs).2:ℚ)*b)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem digit_operands (K D : ℕ) (x : ℚ) (hn : x.num.natAbs ≤ D) (hd : x.den ≤ D) :
    (x.num+(x.den:ℤ)).natAbs ≤ 2*D ∧
    ((K:ℤ)*(x.num+x.den)).natAbs ≤ K*(2*D) ∧ 2*x.den ≤ 2*D := by
  have hadd := (Int.natAbs_add_le x.num (x.den:ℤ)).trans (Nat.add_le_add hn hd)
  rw [← two_mul] at hadd
  exact ⟨hadd,by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
    Nat.mul_le_mul_left K hadd,Nat.mul_le_mul_left 2 hd⟩

/-- Internal multiplications and additions in the actual list traversal.
One call to push performs the four integer multiplications in its pair of
result coordinates, and one integer addition. -/
def readCounted : List Term → (ℤ × ℕ) × ℕ
  | [] => ((0,1),0)
  | e::es =>
    let r := readCounted es
    (push e r.1,r.2+5)

theorem read_count (xs : List Term) : readCounted xs = (read xs,5*xs.length) := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [readCounted,ih,read,Nat.mul_succ]

end Feedback.EncodedReadout

