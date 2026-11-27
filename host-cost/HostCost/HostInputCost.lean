import Feedback.ApproximateMeterBasic
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Equiv.Fin.Basic

/-! Clear all input denominators once. The encoded integer table has one
positive common denominator, including across both original payoff tables. -/
namespace Feedback.HostInputCost
open ApproximatePrimitives ApproximateMeter

def product : List ℕ → Charged ℕ
  | [] => ⟨1,0⟩
  | d::ds =>
    let r := product ds
    ⟨d*r.value,r.ticks + cost .mul (↑d) (↑r.value)⟩

@[simp] theorem product_value (ds : List ℕ) : (product ds).value = ds.prod := by
  induction ds with
  | nil => rfl
  | cons x xs ih => change x*(product xs).value = x*xs.prod; rw [ih]

theorem prod_pos (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) : 0 < ds.prod := by
  induction ds with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (h x (.head _)) (ih (fun d hd => h d (.tail _ hd)))

theorem member_dvd {d : ℕ} (ds : List ℕ) (h : d ∈ ds) : d ∣ ds.prod := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|hr
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hr) _

theorem product_bound (ds : List ℕ) (b : ℕ) (h : ∀ d ∈ ds, d ≤ 2^b) :
    ds.prod ≤ 2^(b*ds.length) := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun d hd => h d (.tail _ hd))
    simpa only [List.prod_cons,List.length_cons,Nat.mul_succ,pow_add,mul_comm xs.prod,
      mul_comm (_^(_*xs.length))] using Nat.mul_le_mul (h x (.head _)) ht

theorem product_cost (ds : List ℕ) (b N : ℕ) (hN : ds.length ≤ N)
    (h : ∀ d ∈ ds, d ≤ 2^b) :
    (product ds).ticks ≤ ds.length*(b*(N+1)+2)^2 := by
  induction ds with
  | nil => simp [product]
  | cons x xs ih =>
    have hx := h x (.head _)
    have ht := fun d hd => h d (.tail _ hd)
    have hn : xs.length ≤ N := by simpa using (Nat.le_of_succ_le hN)
    have hu : xs.prod ≤ 2^(b*(N+1)) := (product_bound xs b ht).trans (by gcongr <;> omega)
    have hv : x ≤ 2^(b*(N+1)) := hx.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right b (Nat.succ_pos N)))
    have hp := costBound .mul (x:ℤ) (xs.prod:ℤ) (b*(N+1)) hv hu
    change (product xs).ticks+cost .mul ↑x ↑(product xs).value ≤ _
    rw [product_value]
    exact (Nat.add_le_add (ih hn ht) hp).trans_eq (by simp [Nat.succ_mul])

def coordinate (D : ℕ) (x : ℚ) : Charged ℤ :=
  let q := D/x.den
  ⟨x.num*(q:ℤ),cost .floorDiv (D:ℤ) (x.den:ℤ) + cost .mul x.num (q:ℤ)⟩

def encode {n : ℕ} (X : Fin n → ℚ) : Charged (ℕ × Vector ℤ n) :=
  let p := product (List.ofFn (fun i => (X i).den))
  let v := vector (fun i => coordinate p.value (X i))
  ⟨(p.value,v.value),p.ticks+v.ticks⟩

private theorem den_mem {n : ℕ} (X : Fin n → ℚ) (i : Fin n) :
    (X i).den ∈ List.ofFn (fun j => (X j).den) := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem denominator_positive {n : ℕ} (X : Fin n → ℚ) : 0 < (encode X).value.1 := by
  change 0 < (product _).value
  rw [product_value]
  apply prod_pos
  intro d hd
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  exact (X j).den_pos

theorem coordinate_exact {n : ℕ} (X : Fin n → ℚ) (i : Fin n) :
    (((encode X).value.2[i] : ℤ) : ℚ)/(encode X).value.1 = X i := by
  let ds := List.ofFn (fun j => (X j).den)
  let D := ds.prod
  have hd : 0 < D := by simpa only [encode,product_value,ds,D] using denominator_positive X
  have hx := member_dvd ds (den_mem X i)
  have eqn : D/(X i).den*(X i).den = D := Nat.div_mul_cancel hx
  have den : ((X i).den : ℚ) ≠ 0 := by exact_mod_cast (X i).den_nz
  have denD : (D:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (↑(D/(X i).den):ℚ)*(X i).den = D := by exact_mod_cast eqn
  change (((vector fun j => coordinate (product ds).value (X j)).value[i] : ℤ) : ℚ) /
    ((product ds).value : ℚ) = X i
  simp only [vector_value,product_value]
  change (↑((X i).num * (↑(D/(X i).den):ℤ)):ℚ)/D = X i
  simp only [Int.cast_mul,Int.cast_natCast]
  conv_rhs => rw [← (X i).num_div_den]
  apply (div_eq_div_iff denD den).mpr
  linear_combination ((X i).num:ℚ)*he

theorem encode_budget {n : ℕ} (X : Fin n → ℚ) (b : ℕ)
    (hb : ∀ i, (X i).num.natAbs ≤ 2^b ∧ (X i).den ≤ 2^b) :
    (encode X).ticks ≤ 3*n*(b*(n+1)+2)^2 ∧
      (encode X).value.1 ≤ 2^(b*n) ∧
      ∀ i : Fin n, ((encode X).value.2[i]).natAbs ≤ 2^(b*(n+1)) := by
  let ds := List.ofFn (fun i => (X i).den)
  let D := ds.prod
  let B := b*(n+1)
  have hn : ds.length = n := List.length_ofFn
  have hlist (d : ℕ) (hd : d ∈ ds) : d ≤ 2^b := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact (hb i).2
  have hp : D ≤ 2^(b*n) := hn ▸ product_bound ds b hlist
  have hcost := product_cost ds b n hn.le hlist
  have hB : b ≤ B := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlu (i : Fin n) : D/(X i).den ≤ D := Nat.div_le_self _ _
  have hD : D ≤ 2^B := hp.trans (by unfold B; gcongr <;> omega)
  have hcost2 (i : Fin n) : (coordinate D (X i)).ticks ≤ 2*(B+2)^2 := by
    have hd := (hb i).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hB)
    have hh := (hb i).1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hB)
    have x := costBound .floorDiv (D:ℤ) ((X i).den:ℤ) B hD hd
    have y := costBound .mul (X i).num (↑(D/(X i).den)) B hh ((hlu i).trans hD)
    exact (Nat.add_le_add x y).trans_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · change (product ds).ticks+(vector fun i => coordinate (product ds).value (X i)).ticks ≤ _
    rw [product_value,hn] at *
    exact (Nat.add_le_add hcost (vector_ticks_le _ _ hcost2)).trans_eq (by dsimp [B]; ring)
  · exact (product_value ds).le.trans hp
  · intro i
    change ((vector fun j => coordinate (product ds).value (X j)).value[i]).natAbs ≤ _
    rw [vector_value,product_value]
    change ((X i).num*(↑(D/(X i).den):ℤ)).natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul (hb i).1 ((hlu i).trans hp)).trans_eq (by rw [Nat.mul_succ,pow_add]; ring)

end Feedback.HostInputCost

