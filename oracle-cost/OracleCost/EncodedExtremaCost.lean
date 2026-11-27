import Feedback.ApproximatePrimitives

/-! Signed rational comparison and extremum selection for the reported payoffs.
The two products passed to the comparison are the outputs of the multiplication
instructions. The trace retains the chronological order of the tournament. -/

namespace Feedback.EncodedExtremaCost

open ApproximatePrimitives

abbrev Frac := ℤ × ℕ

def value (a : Frac) : ℚ := (a.1 : ℚ) / a.2

def Fits (B : ℕ) (a : Frac) : Prop := a.1.natAbs ≤ 2^B ∧ a.2 ≤ 2^B

inductive Mode where
  | minimum | maximum
  deriving DecidableEq, Repr

def Before : Mode → ℚ → ℚ → Prop
  | .minimum, x, y => x ≤ y
  | .maximum, x, y => y ≤ x

private theorem before_refl (mode : Mode) (x : ℚ) : Before mode x x := by
  cases mode <;> exact le_rfl

private theorem before_trans {mode : Mode} {x y z : ℚ}
    (h : Before mode x y) (h' : Before mode y z) : Before mode x z := by
  cases mode
  · exact le_trans h h'
  · exact le_trans h' h

structure Comparison where
  flag : ℤ
  trace : List Instruction

def compareFrac (a b : Frac) : Comparison :=
  let left : Instruction := ⟨.mul, a.1, b.2⟩
  let right : Instruction := ⟨.mul, b.1, a.2⟩
  let test : Instruction := ⟨.le, left.result, right.result⟩
  ⟨test.result, [left, right, test]⟩

theorem compare_correct (a b : Frac) (ha : 0 < a.2) (hb : 0 < b.2) :
    (compareFrac a b).flag = 1 ↔ value a ≤ value b := by
  have hc : (compareFrac a b).flag = 1 ↔ a.1 * (b.2 : ℤ) ≤ b.1 * (a.2 : ℤ) := by
    change (if a.1 * (b.2 : ℤ) ≤ b.1 * (a.2 : ℤ) then (1 : ℤ) else 0) = 1 ↔ _
    split <;> simp_all
  rw [hc, value, value, div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  constructor <;> intro h <;> exact_mod_cast h

private def preferred (mode : Mode) (a b : Frac) : Comparison :=
  match mode with
  | .minimum => compareFrac a b
  | .maximum => compareFrac b a

private theorem preferred_correct (m : Mode) (a b : Frac) (ha : 0 < a.2) (hb : 0 < b.2) :
    (preferred m a b).flag = 1 ↔ Before m (value a) (value b) := by
  cases m
  · exact compare_correct a b ha hb
  · exact compare_correct b a hb ha

structure Selection where
  winner : Frac
  trace : List Instruction

def pick (m : Mode) (a b : Frac) : Selection :=
  let c := preferred m a b
  ⟨if c.flag = 1 then a else b, c.trace⟩

theorem pick_member (m : Mode) (a b : Frac) : (pick m a b).winner = a ∨
    (pick m a b).winner = b := by
  dsimp [pick]
  split <;> simp_all

theorem pick_sound (m : Mode) (a b : Frac) (ha : 0 < a.2) (hb : 0 < b.2) :
    Before m (value (pick m a b).winner) (value a) ∧
    Before m (value (pick m a b).winner) (value b) := by
  dsimp [pick]
  split
  · rename_i h
    exact ⟨before_refl _ _, (preferred_correct _ _ _ ha hb).mp h⟩
  · rename_i h
    have bad := mt (preferred_correct _ _ _ ha hb).mpr h
    refine ⟨?_, before_refl _ _⟩
    cases m <;> exact le_of_not_ge bad

theorem pick_tie (m : Mode) (a b : Frac) (ha : 0 < a.2) (hb : 0 < b.2)
    (h : value a = value b) : (pick m a b).winner = a := by
  have key : Before m (value a) (value b) := h ▸ before_refl _ _
  simp [pick, (preferred_correct _ _ _ ha hb).mpr key]

def scan (m : Mode) : Frac → List Frac → Selection
  | start, [] => ⟨start, []⟩
  | start, a :: rest =>
    let here := pick m start a
    let tail := scan m here.winner rest
    ⟨tail.winner, here.trace ++ tail.trace⟩

theorem scan_member (m : Mode) (start : Frac) (xs : List Frac) :
    (scan m start xs).winner ∈ start :: xs := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons a xs ih =>
    have hw := ih (pick m start a).winner
    change (scan m (pick m start a).winner xs).winner ∈ _
    rcases List.mem_cons.mp hw with h | h
    · rw [h]
      rcases pick_member m start a with h | h <;> simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem scan_extremal (m : Mode) (start : Frac) (xs : List Frac)
    (hp : ∀ v ∈ start :: xs, 0 < v.2) :
    ∀ v ∈ start :: xs, Before m (value (scan m start xs).winner) (value v) := by
  induction xs generalizing start with
  | nil =>
    intro v hv
    have h : v = start := by simpa using hv
    subst v
    exact before_refl _ _
  | cons a xs ih =>
    let w := (pick m start a).winner
    have pm : w = start ∨ w = a := pick_member _ _ _
    have hsub : ∀ v ∈ w :: xs, 0 < v.2 := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · rcases pm with h | h <;> exact hp w (by simp [h])
      · exact hp _ (by simp [h])
    have hh := ih w hsub
    have pa := pick_sound m start a (hp _ (by simp)) (hp _ (by simp))
    have hw := hh w (by simp)
    intro v hv
    change Before m (value (scan m w xs).winner) (value v)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact before_trans hw pa.1
    rcases List.mem_cons.mp hv with rfl | hv
    · exact before_trans hw pa.2
    · exact hh _ (List.mem_cons_of_mem _ hv)

private theorem pick_length (m : Mode) (a b : Frac) : (pick m a b).trace.length = 3 := by
  cases m <;> rfl

theorem scan_count (m : Mode) (a : Frac) (xs : List Frac) :
    (scan m a xs).trace.length = 3 * xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [scan, pick_length, ih, Nat.mul_succ, Nat.add_comm]

private theorem compare_cost (a b : Frac) (B : ℕ) (ha : Fits B a) (hb : Fits B b) :
    traceCost (compareFrac a b).trace ≤ 3 * (2*B + 2)^2 := by
  have hwide : 2 ^ B ≤ (2:ℕ) ^ (2*B) := Nat.pow_le_pow_right (by decide) (by omega)
  have cross {x : ℤ} {y : ℕ} (hx : x.natAbs ≤ 2^B) (hy : y ≤ 2^B) :
      (x*(y:ℤ)).natAbs ≤ 2^(2*B) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, two_mul, pow_add]
    exact Nat.mul_le_mul hx hy
  have hl := costBound .mul a.1 b.2 (2*B) (ha.1.trans hwide)
    (by simpa only [Int.natAbs_natCast] using hb.2.trans hwide)
  have hr := costBound .mul b.1 a.2 (2*B) (hb.1.trans hwide)
    (by simpa only [Int.natAbs_natCast] using ha.2.trans hwide)
  have ht := costBound .le _ _ (2*B) (cross ha.1 hb.2) (cross hb.1 ha.2)
  change cost .mul a.1 b.2 + (cost .mul b.1 a.2 + (cost .le
    (a.1*(b.2:ℤ)) (b.1*(a.2:ℤ)) + 0)) ≤ _
  omega

private theorem pick_cost (m : Mode) (a b : Frac) (B : ℕ) (ha : Fits B a) (hb : Fits B b) :
    traceCost (pick m a b).trace ≤ 3 * (2*B + 2)^2 := by
  cases m
  · exact compare_cost a b B ha hb
  · exact compare_cost b a B hb ha

theorem scan_cost (m : Mode) (start : Frac) (xs : List Frac) (B : ℕ)
    (hb : ∀ v ∈ start :: xs, Fits B v) :
    traceCost (scan m start xs).trace ≤ 3*xs.length*(2*B+2)^2 := by
  induction xs generalizing start with
  | nil => simp [scan, traceCost]
  | cons a xs ih =>
    let w := (pick m start a).winner
    have hsub : ∀ v ∈ w :: xs, Fits B v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · rcases pick_member m start a with h | h <;> exact hb w (by simp [w, h])
      · exact hb _ (by simp [h])
    have ht := ih w hsub
    have hh := pick_cost m start a B (hb _ (by simp)) (hb _ (by simp))
    change traceCost ((pick m start a).trace ++ (scan m w xs).trace) ≤ _
    rw [traceCost_append]
    exact (Nat.add_le_add hh ht).trans_eq (by simp only [List.length_cons]; ring)

def run {k : ℕ} (mode : Mode) (f : Fin (k+1) → Frac) : Selection :=
  scan mode (f 0) (List.ofFn fun i : Fin k => f i.succ)

theorem run_mem {k : ℕ} (mode : Mode) (f : Fin (k+1) → Frac) :
    ∃ i, (run mode f).winner = f i := by
  have hw := scan_member mode (f 0) (List.ofFn fun i : Fin k => f i.succ)
  rw [← List.ofFn_succ, List.mem_ofFn] at hw
  obtain ⟨i, hi⟩ := hw
  exact ⟨i, hi.symm⟩

theorem run_extremal {k : ℕ} (mode : Mode) (f : Fin (k+1) → Frac)
    (hp : ∀ i, 0 < (f i).2) (i : Fin (k+1)) :
    Before mode (value (run mode f).winner) (value (f i)) := by
  apply scan_extremal
  · rw [← List.ofFn_succ]
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hp j
  · rw [← List.ofFn_succ]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem run_max {k : ℕ} (f : Fin (k+1) → Frac) (hp : ∀ i, 0 < (f i).2) :
    value (run .maximum f).winner =
      Finset.univ.sup' Finset.univ_nonempty (fun i => value (f i)) := by
  obtain ⟨j, hj⟩ := run_mem .maximum f
  exact le_antisymm (hj ▸ Finset.le_sup' (fun i => value (f i)) (Finset.mem_univ j))
    (Finset.sup'_le _ _ (fun i _ => run_extremal .maximum f hp i))

theorem run_min {k : ℕ} (f : Fin (k+1) → Frac) (hp : ∀ i, 0 < (f i).2) :
    value (run .minimum f).winner =
      Finset.univ.inf' Finset.univ_nonempty (fun i => value (f i)) := by
  obtain ⟨j, hj⟩ := run_mem .minimum f
  exact le_antisymm (Finset.le_inf' _ _ (fun i _ => run_extremal .minimum f hp i))
    (hj ▸ Finset.inf'_le (fun i => value (f i)) (Finset.mem_univ j))

theorem run_count {k : ℕ} (mode : Mode) (f : Fin (k+1) → Frac) :
    (run mode f).trace.length = 3*k := by simp [run, scan_count]

theorem run_cost {k : ℕ} (mode : Mode) (f : Fin (k+1) → Frac) (B : ℕ)
    (hb : ∀ i, Fits B (f i)) : traceCost (run mode f).trace ≤ 3*k*(2*B+2)^2 := by
  have h := scan_cost mode (f 0) (List.ofFn fun i : Fin k => f i.succ) B (by
    rw [← List.ofFn_succ]
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hb _)
  simpa only [run, List.length_ofFn] using h

def runPos {n : ℕ} [hn : NeZero n] (mode : Mode) (f : Fin n → Frac) : Selection :=
  match n, hn, f with
  | 0, h, _ => (h.out rfl).elim
  | _+1, _, g => run mode g

theorem runPos_max {n : ℕ} [NeZero n] (f : Fin n → Frac) (hp : ∀ i, 0 < (f i).2) :
    value (runPos .maximum f).winner =
      Finset.univ.sup' Finset.univ_nonempty (fun i => value (f i)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact run_max f hp

theorem runPos_min {n : ℕ} [NeZero n] (f : Fin n → Frac) (hp : ∀ i, 0 < (f i).2) :
    value (runPos .minimum f).winner =
      Finset.univ.inf' Finset.univ_nonempty (fun i => value (f i)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact run_min f hp

theorem runPos_mem {n : ℕ} [NeZero n] (mode : Mode) (f : Fin n → Frac) :
    ∃ i, (runPos mode f).winner = f i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact run_mem mode f

theorem runPos_fits {n : ℕ} [NeZero n] (mode : Mode) (f : Fin n → Frac) (B : ℕ)
    (hb : ∀ i, Fits B (f i)) : Fits B (runPos mode f).winner := by
  obtain ⟨i, hi⟩ := runPos_mem mode f
  rw [hi]
  exact hb i

theorem runPos_count {n : ℕ} [NeZero n] (mode : Mode) (f : Fin n → Frac) :
    (runPos mode f).trace.length = 3*(n-1) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact run_count mode f

theorem runPos_cost {n : ℕ} [NeZero n] (mode : Mode) (f : Fin n → Frac) (B : ℕ)
    (hb : ∀ i, Fits B (f i)) : traceCost (runPos mode f).trace ≤ 3*n*(2*B+2)^2 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact (run_cost mode f B hb).trans (Nat.mul_le_mul_right _ (by omega))

#print axioms runPos_max
#print axioms runPos_min
#print axioms runPos_count
#print axioms runPos_cost

end Feedback.EncodedExtremaCost
