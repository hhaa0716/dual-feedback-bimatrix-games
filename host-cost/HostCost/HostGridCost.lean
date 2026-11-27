import HostCost.GridPairRank
import HostCost.HostGridRanks
import HostCost.HostGridCells

/-! A charged outer bank update. Each coordinate is mixed and divided once.
The two integer fields needed for rounding are cached; each target compares
its remainder against that immutable row. Rows are materialized before the
following round. Instructions use the signed schoolbook model. -/
namespace Feedback.HostGridCost
open ApproximateMeter ApproximatePrimitives
open scoped BigOperators

def collect {n : ℕ} {α : Type} (f : Fin n → Charged α) : Charged (Vector α n) :=
  let calls := Vector.ofFn f
  ⟨calls.map Charged.value, (calls.map Charged.ticks).toList.sum⟩

@[simp] theorem collect_value {n : ℕ} {α : Type} (f : Fin n → Charged α) (i : Fin n) :
    (collect f).value[i] = (f i).value := by
  change ((Vector.ofFn f).map Charged.value)[i.val] = _
  simp

theorem collect_ticks {n : ℕ} {α : Type} (f : Fin n → Charged α) (b : ℕ)
    (h : ∀ i, (f i).ticks ≤ b) : (collect f).ticks ≤ n*b := by
  simp only [collect,Vector.map_ofFn,Vector.toList_ofFn,List.sum_ofFn,Function.comp_apply]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

def selectCell {m : ℕ} (r : Vector ℕ m) (left : ℤ) (q : ℤ) (i : Fin m) : Charged ℤ :=
  let pos := HostGridRanks.rank r i
  let take := op .lt pos.value left
  let z := op .add q take.value
  ⟨z.value,pos.ticks+take.ticks+z.ticks⟩

private theorem rank_nat {m : ℕ} (r : Vector ℕ m) (i : Fin m) :
    (HostGridRanks.rank r i).value = (GridPairRank.pos (fun j : Fin m => r[j]) i : ℤ) := by
  rw [HostGridRanks.rank_value, GridPairRank.pos_eq_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if r[i] < r[j] ∨ r[i] = r[j] ∧ j.val < i.val then (1:ℤ) else 0) =
    ((if r[i] < r[j] ∨ r[i] = r[j] ∧ j.val < i.val then 1 else 0 : ℕ):ℤ)
  split_ifs <;> rfl

def branch {m : ℕ} (D Q P w : ℕ) (u v : Vector ℕ m) : Charged (Vector ℤ m) :=
  let cells := collect (fun j : Fin m => HostGridCells.cell D Q P w u[j] v[j])
  let floors := cells.value.map (fun e => (e.2.1:ℤ))
  let rems := cells.value.map (fun e => e.2.2)
  let total := sum floors
  let left := op .sub D total.value
  let counts := vector (fun i : Fin m => selectCell rems left.value floors[i] i)
  ⟨counts.value,cells.ticks+total.ticks+left.ticks+counts.ticks⟩

theorem branch_value {m : ℕ} (D Q P w : ℕ) (u v : Vector ℕ m) (i : Fin m) :
    (branch D Q P w u v).value[i] =
      (GridTransitionEncoding.integerStep D Q P w (fun j => u[j]) (fun j => v[j]) i : ℤ) := by
  let N := fun j : Fin m => GridTransitionEncoding.stepNumer D Q P w u[j] v[j]
  let cells := collect (fun j : Fin m => HostGridCells.cell D Q P w u[j] v[j])
  let floors := cells.value.map (fun e => (e.2.1:ℤ))
  let rems := cells.value.map (fun e => e.2.2)
  let L := P*Q
  have hf (j : Fin m) : floors[j] = (N j / L : ℕ) := by
    simp only [floors,Fin.getElem_fin,Vector.getElem_map]
    rw [show cells.value[j.val] = _ from collect_value _ j, HostGridCells.cell_value]
  have hr (j : Fin m) : rems[j] = N j % L := by
    simp only [rems,Fin.getElem_fin,Vector.getElem_map]
    rw [show cells.value[j.val] = _ from collect_value _ j, HostGridCells.cell_value]
  have he : (fun j : Fin m => rems[j]) = (fun j => N j % L) := funext hr
  have ht : (sum floors).value = ((∑ j, N j/L : ℕ) : ℤ) := by
    rw [sum_value,Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => hf j
  let s := (∑ j, N j/L : ℕ)
  let pos := GridPairRank.pos (fun j => N j % L) i
  have hc : ((pos:ℤ) < (D:ℤ)-s) ↔ i ∈ GridIntegerSorting.selected D L N := by
    rw [GridPairRank.mem_selected_iff]
    change ((pos:ℤ) < (D:ℤ)-s) ↔ pos < D-s
    omega
  change (vector (fun j : Fin m => selectCell rems (op .sub D (sum floors).value).value floors[j] j)).value[i] =
    (GridIntegerSorting.count D L N i : ℤ)
  rw [vector_value, selectCell]
  simp only [op_value,eval,rank_nat,he,ht,hf,GridIntegerSorting.count,Nat.cast_add]
  change (N i/L:ℕ) + (if (pos:ℤ) < (D:ℤ)-s then (1:ℤ) else 0) =
    ((N i/L:ℕ):ℤ) + ((if i ∈ GridIntegerSorting.selected D L N then 1 else 0 : ℕ):ℤ)
  rw [if_congr hc rfl rfl]
  split_ifs <;> rfl

theorem branch_ticks {m : ℕ} (D Q P w : ℕ) (u v : Vector ℕ m) (B : ℕ)
    (hD : 0 < D) (hQ : 0 < Q) (hP : 0 < P) (hw : w ≤ P)
    (hu : ∀ i : Fin m, u[i] ≤ D) (hv : ∀ i : Fin m, v[i] ≤ Q)
    (hcap : P*D*Q ≤ 2^B) (hmD : m*D ≤ 2^B) :
    (branch D Q P w u v).ticks ≤ (6*m*m+13*m+1)*(B+2)^2 := by
  let cap := 2^B
  let unit := (B+2)^2
  let cells := collect (fun j : Fin m => HostGridCells.cell D Q P w u[j] v[j])
  let floors := cells.value.map (fun e => (e.2.1:ℤ))
  let rems := cells.value.map (fun e => e.2.2)
  let N := fun j : Fin m => GridTransitionEncoding.stepNumer D Q P w u[j] v[j]
  have hm := (Nat.le_mul_of_pos_right m hD).trans hmD
  have hPQ : P*Q ≤ P*D*Q := Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right P hD)
  have hd : D ≤ 2^B := ((Nat.le_mul_of_pos_left D hP).trans
    (Nat.le_mul_of_pos_right (P*D) hQ)).trans hcap
  have hN (i : Fin m) : N i ≤ P*D*Q := GridTransitionEncoding.stepNumer_le hw (hu i) (hv i)
  have hf (i : Fin m) : floors[i] = ((N i / (P*Q):ℕ):ℤ) := by
    simp only [floors,Fin.getElem_fin,Vector.getElem_map]
    rw [show cells.value[i.val] = _ from collect_value _ i, HostGridCells.cell_value]
  have hfl (i : Fin m) : N i/(P*Q) ≤ D :=
    calc
      _ ≤ (D*(P*Q))/(P*Q) := Nat.div_le_div_right (by
        simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hN i)
      _ = _ := Nat.mul_div_cancel _ (Nat.mul_pos hP hQ)
  have hr (i : Fin m) : rems[i] ≤ 2^B := by
    simp only [rems,Fin.getElem_fin,Vector.getElem_map]
    rw [show cells.value[i.val] = _ from collect_value _ i, HostGridCells.cell_value]
    exact ((Nat.mod_lt _ (Nat.mul_pos hP hQ)).le.trans hPQ).trans hcap
  have hfn (i : Fin m) : 0 ≤ floors[i] := by rw [hf]; positivity
  have hfu (i : Fin m) : floors[i] ≤ D := by rw [hf]; exact_mod_cast hfl i
  have hs : (∑ i : Fin m, floors[i]) ≤ (2:ℤ)^B := by
    calc
      _ ≤ ∑ _i : Fin m, (D:ℤ) := Finset.sum_le_sum fun i _ => hfu i
      _ = (m:ℤ)*D := by simp
      _ ≤ _ := by exact_mod_cast hmD
  have ht := sum_ticks floors B hfn hs
  have hdZ : (D:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hd
  let left := op .sub D (sum floors).value
  have hL : |left.value| ≤ (2:ℤ)^B := by
    change |(D:ℤ)-(sum floors).value| ≤ _
    rw [sum_value]
    exact abs_le.mpr ⟨by linarith [show (0:ℤ) ≤ D by positivity],
      by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hfn i)]⟩
  have hlt : left.ticks ≤ unit := by
    change cost .sub (D:ℤ) (sum floors).value ≤ (B+2)^2
    apply costBound_of_abs .sub _ _ B
    · simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using hdZ
    · rwa [sum_value,abs_of_nonneg (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hfn i))]
  have hcell : cells.ticks ≤ m*(10*unit) := collect_ticks _ _ (fun i =>
    HostGridCells.cell_ticks D Q P w u[i] v[i] B hD hQ hP hw (hu i) (hv i) hcap)
  have hsel (i : Fin m) : (selectCell rems left.value floors[i] i).ticks ≤ (6*m+2)*unit := by
    have hpos := HostGridRanks.rank_bounds rems i
    have hmZ : (m:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hm
    have hc := costBound_of_abs .lt (HostGridRanks.rank rems i).value left.value B
      (by rw [abs_of_nonneg hpos.1]; exact hpos.2.trans hmZ) hL
    have ha := costBound_of_abs .add floors[i] (eval .lt (HostGridRanks.rank rems i).value left.value) B
      (by rw [abs_of_nonneg (hfn i)]; exact (hfu i).trans hdZ) (by
        simp only [eval]; split_ifs <;> simp [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)])
    have hposT := HostGridRanks.rank_ticks rems i B hm hr
    simp only [selectCell, op_ticks, op_value]
    dsimp only [unit]
    calc _ ≤ 6*m*(B+2)^2+(B+2)^2+(B+2)^2 := Nat.add_le_add (Nat.add_le_add hposT hc) ha
         _ = _ := by ring
  have hvec := vector_ticks_le (fun i : Fin m => selectCell rems left.value floors[i] i) _ hsel
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcell ht) hlt) hvec).trans_eq (by ring)

def round {K m : ℕ} (D Q P : ℕ) (w : Vector ℕ K) (u : Vector (Vector ℕ m) K)
    (v : Vector ℕ m) : Charged (Vector (Vector ℤ m) K) :=
  collect (fun k : Fin K => branch D Q P w[k] u[k] v)

theorem round_value {K m : ℕ} (D Q P : ℕ) (w : Vector ℕ K) (u : Vector (Vector ℕ m) K)
    (v : Vector ℕ m) (k : Fin K) (i : Fin m) :
    (round D Q P w u v).value[k][i] =
    (GridTransitionEncoding.integerStep D Q P w[k] (fun j => u[k][j]) (fun j => v[j]) i : ℤ) := by
  unfold round
  rw [collect_value, branch_value]

theorem round_ticks {K m : ℕ} (D Q P : ℕ) (w : Vector ℕ K) (u : Vector (Vector ℕ m) K)
    (v : Vector ℕ m) (B : ℕ) (hD : 0 < D) (hQ : 0 < Q) (hP : 0 < P)
    (hw : ∀ k : Fin K, w[k] ≤ P) (hu : ∀ (k : Fin K) (i : Fin m), u[k][i] ≤ D)
    (hv : ∀ i : Fin m, v[i] ≤ Q) (hcap : P*D*Q ≤ 2^B) (hmD : m*D ≤ 2^B) :
    (round D Q P w u v).ticks ≤ K*((6*m*m+13*m+1)*(B+2)^2) :=
  collect_ticks _ _ (fun k => branch_ticks D Q P w[k] u[k] v B hD hQ hP (hw k)
    (hu k) hv hcap hmD)

end Feedback.HostGridCost
