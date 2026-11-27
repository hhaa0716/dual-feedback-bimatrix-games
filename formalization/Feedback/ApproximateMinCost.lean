import Feedback.ApproximatePrimitives

/-! A metered scan for the first index attaining the least cached price.
It compares signed integer prices, consulting the indices only for a tie.
The returned counter charges exactly the comparisons made in that branch. -/

namespace Feedback.ApproximateMinCost
open ApproximatePrimitives
variable {n : ℕ}

private def compareEntry (d : Vector ℤ n) (old next : Fin n) : Fin n × ℕ :=
  let p := d[next]
  let q := d[old]
  let c₁ := cost .lt p q
  if p < q then (next, c₁)
  else
    let c₂ := c₁ + cost .lt q p
    if q < p then (old, c₂)
    else
      let i := (next.val : ℤ)
      let j := (old.val : ℤ)
      (if i < j then next else old, c₂ + cost .lt i j)

private def scan (d : Vector ℤ n) : List (Fin n) → Fin n × ℕ → Fin n × ℕ
  | [], acc => acc
  | next :: rest, acc =>
    let v := compareEntry d acc.1 next
    scan d rest (v.1, acc.2 + v.2)

def run [NeZero n] (d : Vector ℤ n) : Fin n × ℕ :=
  scan d (List.finRange n) (0, 0)

def pick [NeZero n] (d : Vector ℤ n) : Fin n := (run d).1
def ticks [NeZero n] (d : Vector ℤ n) : ℕ := (run d).2

private def before (d : Vector ℤ n) (i j : Fin n) : Prop :=
  d[i] ≤ d[j] ∧ (d[i] = d[j] → i ≤ j)

private theorem before_trans {d : Vector ℤ n} {i j k : Fin n}
    (a : before d i j) (b : before d j k) : before d i k := by
  rcases a with ⟨hij, hi⟩
  rcases b with ⟨hjk, hj⟩
  exact ⟨hij.trans hjk, fun e => (hi (by omega)).trans (hj (by omega))⟩

private theorem compare_spec (d : Vector ℤ n) (old next : Fin n) :
    before d (compareEntry d old next).1 old ∧ before d (compareEntry d old next).1 next := by
  by_cases a : d[next] < d[old]
  · simp only [compareEntry, a, if_true]
    exact ⟨⟨a.le, fun e => (a.ne e).elim⟩, ⟨le_rfl, fun _ => le_rfl⟩⟩
  by_cases b : d[old] < d[next]
  · simp only [compareEntry, a, if_false, b, if_true]
    exact ⟨⟨le_rfl, fun _ => le_rfl⟩, ⟨b.le, fun e => (b.ne e).elim⟩⟩
  have e : d[next] = d[old] := by omega
  by_cases h : (next.val : ℤ) < old.val
  · have hn : next ≤ old := by omega
    simp only [compareEntry, a, b, if_false, h, if_true]
    exact ⟨⟨e.le, fun _ => hn⟩, ⟨le_rfl, fun _ => le_rfl⟩⟩
  · have ho : old ≤ next := by omega
    simp only [compareEntry, a, b, h, if_false]
    exact ⟨⟨le_rfl, fun _ => le_rfl⟩, ⟨e.ge, fun _ => ho⟩⟩

private theorem scan_spec (d : Vector ℤ n) (rest : List (Fin n)) (acc : Fin n × ℕ) :
    before d (scan d rest acc).1 acc.1 ∧ ∀ j ∈ rest, before d (scan d rest acc).1 j := by
  induction rest generalizing acc with
  | nil => simp [scan, before]
  | cons next rest ih =>
    let v := compareEntry d acc.1 next
    let z := (v.1, acc.2 + v.2)
    obtain ⟨hmin, hl⟩ := ih z
    obtain ⟨h₀,h₁⟩ := compare_spec d acc.1 next
    refine ⟨before_trans hmin h₀, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hrest
    · exact before_trans hmin h₁
    · exact hl j hrest

theorem pick_spec [NeZero n] (d : Vector ℤ n) (j : Fin n) :
    d[pick d] ≤ d[j] ∧ (d[pick d] = d[j] → pick d ≤ j) :=
  (scan_spec d (List.finRange n) (0,0)).2 j (List.mem_finRange j)

private def minSet (d : Vector ℤ n) := Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, d[i] ≤ d[j])

private theorem minSet_nonempty [NeZero n] (d : Vector ℤ n) : (minSet d).Nonempty :=
  ⟨pick d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (pick_spec d j).1⟩⟩

/-- The right side is definitionally equal to `ApproximateCache.lowest d`.
The scan itself does not compute the set of all minimizing indices. -/
theorem pick_eq_lowest [NeZero n] (d : Vector ℤ n) :
    pick d = (minSet d).min' (minSet_nonempty d) := by
  let rows := Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, d[i] ≤ d[j])
  let lowest := (minSet d).min' (minSet_nonempty d)
  have hmin : lowest ∈ rows := Finset.min'_mem _ _
  have h₀ := (Finset.mem_filter.mp hmin).2 (pick d)
  obtain ⟨h₁, htie⟩ := pick_spec d lowest
  have hp : pick d ∈ rows := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun j => (pick_spec d j).1⟩
  exact le_antisymm (htie (le_antisymm h₁ h₀)) (Finset.min'_le _ _ hp)

private theorem compare_ticks (d : Vector ℤ n) (B : ℕ)
    (hd : ∀ j : Fin n, (d[j]).natAbs ≤ 2^B) (hn : n ≤ 2^B) (old next : Fin n) :
    (compareEntry d old next).2 ≤ 3*(B+2)^2 := by
  have hi (j : Fin n) : (j.val : ℤ).natAbs ≤ 2^B := j.isLt.le.trans hn
  have a := costBound .lt d[next] d[old] B (hd next) (hd old)
  have b := costBound .lt d[old] d[next] B (hd old) (hd next)
  have c := costBound .lt (next.val : ℤ) (old.val : ℤ) B (hi _) (hi _)
  by_cases h : d[next] < d[old]
  · simp only [compareEntry, h, if_true]
    omega
  by_cases k : d[old] < d[next]
  · simp only [compareEntry, h, if_false, k, if_true]
    omega
  · simp only [compareEntry, h, k, if_false]
    omega

private theorem scan_ticks (d : Vector ℤ n) (B : ℕ)
    (hd : ∀ j : Fin n, (d[j]).natAbs ≤ 2^B) (hn : n ≤ 2^B)
    (rest : List (Fin n)) (acc : Fin n × ℕ) :
    (scan d rest acc).2 ≤ acc.2 + 3*rest.length*(B+2)^2 := by
  induction rest generalizing acc with
  | nil => simp [scan]
  | cons next rest ih =>
    let v := compareEntry d acc.1 next
    calc
      _ ≤ (acc.2 + v.2) + 3*rest.length*(B+2)^2 := ih _
      _ ≤ (acc.2 + 3*(B+2)^2) + 3*rest.length*(B+2)^2 :=
        Nat.add_le_add_right (Nat.add_le_add_left (compare_ticks d B hd hn acc.1 next) _) _
      _ = _ := by simp only [List.length_cons]; ring

theorem ticks_bound [NeZero n] (d : Vector ℤ n) (B : ℕ)
    (hd : ∀ j : Fin n, (d[j]).natAbs ≤ 2^B) (hn : n ≤ 2^B) :
    ticks d ≤ 3*n*(B+2)^2 := by
  simpa only [ticks, run, List.length_finRange, Nat.zero_add] using
    scan_ticks d B hd hn (List.finRange n) (0,0)

#print axioms pick_eq_lowest
#print axioms ticks_bound

end Feedback.ApproximateMinCost
