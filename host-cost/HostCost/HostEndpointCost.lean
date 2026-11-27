import Feedback.ApproximateGateData
import Feedback.ApproximateMeter
import Feedback.EndpointEncoding

/-! Integer arithmetic outside the endpoint oracle. Both payoff tables share
a positive denominator; each mixed strategy has its own positive common
denominator. All returned integer numerators can be consumed without gcd
reduction. Ticks follow the schoolbook operand model of ApproximatePrimitives. -/
namespace Feedback.HostEndpointCost
open ApproximatePrimitives ApproximateMeter
open scoped BigOperators

def rat (u d : ℤ) : ℚ := (u:ℚ)/d

def linear (a x b y : ℤ) : Charged ℤ :=
  let p := op .mul a x
  let q := op .mul b y
  let s := op .add p.value q.value
  ⟨s.value,p.ticks+q.ticks+s.ticks⟩

theorem linear_value (a x b y : ℤ) : (linear a x b y).value = a*x+b*y := rfl

private theorem pow_widen {a b : ℕ} (h : a ≤ b) : (2:ℤ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem linear_ticks {a x b y : ℤ} {P X : ℕ}
    (ha : |a| ≤ (2:ℤ)^P) (hb : |b| ≤ (2:ℤ)^P)
    (hx : |x| ≤ (2:ℤ)^X) (hy : |y| ≤ (2:ℤ)^X) :
    (linear a x b y).ticks ≤ 3*(P+X+2)^2 := by
  have p : (2:ℤ)^P ≤ 2^(P+X) := pow_widen (by omega)
  have q : (2:ℤ)^X ≤ 2^(P+X) := pow_widen (by omega)
  have prod {u v : ℤ} (hu : |u| ≤ (2:ℤ)^P) (hv : |v| ≤ (2:ℤ)^X) :
      |u*v| ≤ (2:ℤ)^(P+X) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul hu hv (abs_nonneg _) (by positivity)
  have h1 := costBound_of_abs .mul a x (P+X) (ha.trans p) (hx.trans q)
  have h2 := costBound_of_abs .mul b y (P+X) (hb.trans p) (hy.trans q)
  have h3 := costBound_of_abs .add (a*x) (b*y) (P+X) (prod ha hx) (prod hb hy)
  change cost .mul a x + cost .mul b y + cost .add (a*x) (b*y) ≤ _
  omega

structure Strategy (m : ℕ) where
  nums : Vector ℤ m
  den : ℤ

/-- One subtraction for the complementary weight, three operations per row
for the linear mixture, then one pass summing the stored numerators. -/
def feedback {m : ℕ} (p d : ℤ) (lo hi : Vector ℤ m) : Charged (Strategy m) :=
  let c := op .sub d p
  let v := vector (fun i : Fin m => linear c.value lo[i] p hi[i])
  let w := sum v.value
  ⟨⟨v.value,w.value⟩,c.ticks+v.ticks+w.ticks⟩

theorem feedback_num {m : ℕ} (p d : ℤ) (lo hi : Vector ℤ m) (i : Fin m) :
    (feedback p d lo hi).value.nums[i] = (d-p)*lo[i]+p*hi[i] := by
  simp only [feedback, vector_value, op_value, eval, linear_value]

theorem feedback_den {m : ℕ} (p d : ℤ) (lo hi : Vector ℤ m) :
    (feedback p d lo hi).value.den = ∑ i : Fin m, ((d-p)*lo[i]+p*hi[i]) := by
  simp only [feedback, sum_value, vector_value, op_value, eval, linear_value]

theorem feedback_correct {m n : ℕ} {w ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : ApproximateLP.Certificate (RationalStage.endpoint w R base gap) ε)
    (p d D : ℤ) (lo hi : Vector ℤ m) (hd : d ≠ 0) (hD : D ≠ 0)
    (hw : w = rat p d) (hl : ∀ i : Fin m, z.x (.inl i) = rat lo[i] D)
    (hh : ∀ i : Fin m, z.x (.inr i) = rat hi[i] D) (i : Fin m) :
    rat (feedback p d lo hi).value.nums[i] (feedback p d lo hi).value.den =
      ApproximateEndpoint.feedbackQ z i := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hD' : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have hnum (k : Fin m) : (1-w)*z.x (.inl k)+w*z.x (.inr k) =
      (((d-p)*lo[k]+p*hi[k]:ℤ):ℚ)/((d:ℚ)*D) := by
    rw [hl, hh, hw]
    simp only [rat,Int.cast_add,Int.cast_mul,Int.cast_sub]
    field_simp
  have mass : (∑ k : Fin m, (z.x (.inl k)+z.x (.inr k))) = 1 := by
    simpa only [Finset.sum_add_distrib, Fintype.sum_sum_type] using z.x_sum
  have hden : 1-(∑ k, (w*z.x (.inl k)+(1-w)*z.x (.inr k))) =
      ∑ k : Fin m, ((1-w)*z.x (.inl k)+w*z.x (.inr k)) := by
    apply sub_eq_of_eq_add
    rw [← Finset.sum_add_distrib]
    apply mass.symm.trans
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [ApproximateEndpoint.feedbackQ, hden]
  simp_rw [hnum]
  rw [← Finset.sum_div, feedback_num,feedback_den,rat,Int.cast_sum,div_div_div_cancel_right₀]
  exact mul_ne_zero hd' hD'

theorem feedback_resources {m P X : ℕ} (p d D : ℤ) (lo hi : Vector ℤ m)
    (hp : 0 ≤ p) (hpd : p ≤ d) (hd : d ≤ (2:ℤ)^P) (hD : D ≤ (2:ℤ)^X)
    (hl : ∀ i : Fin m, 0 ≤ lo[i]) (hh : ∀ i : Fin m, 0 ≤ hi[i])
    (hm : (∑ i : Fin m, (lo[i]+hi[i])) = D) :
    (feedback p d lo hi).ticks ≤ (4*m+1)*(P+X+2)^2 ∧
      (feedback p d lo hi).value.den ≤ (2:ℤ)^(P+X) ∧
      ∀ i : Fin m, (feedback p d lo hi).value.nums[i] ∈ Set.Icc 0 ((2:ℤ)^(P+X)) := by
  let v := vector (fun i : Fin m => linear (d-p) lo[i] p hi[i])
  have c := sub_nonneg.mpr hpd
  have h0 := hp.trans hpd
  have hpW : |p| ≤ (2:ℤ)^P := by rw [abs_of_nonneg hp]; exact hpd.trans hd
  have hcW : |d-p| ≤ (2:ℤ)^P := by rw [abs_of_nonneg c]; linarith
  have hparts (i : Fin m) : lo[i]+hi[i] ≤ D := by
    rw [← hm]
    exact Finset.single_le_sum (f := fun i : Fin m => lo[i]+hi[i])
      (fun j _ => add_nonneg (hl j) (hh j)) (Finset.mem_univ i)
  have hnn (i : Fin m) : 0 ≤ v.value[i] := by
    simp only [v, vector_value, linear_value]
    exact add_nonneg (mul_nonneg c (hl i)) (mul_nonneg hp (hh i))
  have hs : (∑ i : Fin m, v.value[i]) ≤ (2:ℤ)^(P+X) := by
    calc
      _ ≤ ∑ i : Fin m, d*(lo[i]+hi[i]) := Finset.sum_le_sum (fun i _ => by
        simp only [v, vector_value,linear_value,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by omega) (hl i))
          (mul_le_mul_of_nonneg_right hpd (hh i)))
      _ = d*D := by rw [← Finset.mul_sum, hm]
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul hd hD (hm ▸ Finset.sum_nonneg (fun i _ => add_nonneg (hl i) (hh i)))
          (by positivity)
  have hbt := vector_ticks_le (fun i : Fin m => linear (d-p) lo[i] p hi[i]) (3*(P+X+2)^2)
    (fun i => linear_ticks hcW hpW (by rw [abs_of_nonneg (hl i)]; linarith [hparts i,hh i])
      (by rw [abs_of_nonneg (hh i)]; linarith [hparts i,hl i]))
  have hcost := costBound_of_abs .sub d p (P+X)
    ((abs_of_nonneg h0).symm ▸ hd.trans (pow_widen (by omega)))
    (hpW.trans (pow_widen (by omega)))
  have hst := sum_ticks v.value (P+X) hnn hs
  refine ⟨?_, ?_, ?_⟩
  · change cost .sub d p + v.ticks + (sum v.value).ticks ≤ _
    exact (Nat.add_le_add (Nat.add_le_add hcost hbt) hst).trans_eq (by ring)
  · change (sum v.value).value ≤ _
    rwa [sum_value]
  · intro i
    exact ⟨hnn i, (Finset.single_le_sum (f := fun j : Fin m => v.value[j])
      (fun j _ => hnn j) (Finset.mem_univ i)).trans hs⟩

theorem feedback_grid {m : ℕ} (p d D : ℤ) (lo hi : Vector ℤ m)
    (hp : 0 < p) (hc : p < d) (hD : 0 < D)
    (hl : ∀ i : Fin m, 0 ≤ lo[i]) (hh : ∀ i : Fin m, 0 ≤ hi[i])
    (hm : (∑ i : Fin m, (lo[i]+hi[i])) = D) :
    let q := (feedback p d lo hi).value
    0 < q.den.toNat ∧ (∀ i : Fin m, q.nums[i].toNat ≤ q.den.toNat) ∧
      ∀ i : Fin m, ((q.nums[i].toNat:ℚ)/q.den.toNat) = rat q.nums[i] q.den := by
  let v := (feedback p d lo hi).value
  have hn (i : Fin m) : 0 ≤ v.nums[i] := by
    rw [show v.nums[i] = _ from feedback_num p d lo hi i]
    exact add_nonneg (mul_nonneg (by omega) (hl i)) (mul_nonneg hp.le (hh i))
  have sumq : (∑ i : Fin m, v.nums[i]) = v.den := by
    simp only [v,feedback_num,feedback_den]
  have hpos : 0 < v.den := by
    apply hD.trans_le
    rw [← hm,← sumq]
    apply Finset.sum_le_sum
    intro i _
    rw [show v.nums[i] = _ from feedback_num p d lo hi i]
    exact add_le_add (le_mul_of_one_le_left (hl i) (by omega))
      (le_mul_of_one_le_left (hh i) (by omega))
  refine ⟨(show 0 < v.den.toNat by omega),fun i => Int.toNat_le_toNat ?_,fun i => ?_⟩
  · rw [← sumq]
    exact Finset.single_le_sum (f := fun j : Fin m => v.nums[j]) (fun j _ => hn j)
      (Finset.mem_univ i)
  · change ((v.nums[i].toNat:ℚ)/v.den.toNat) = rat v.nums[i] v.den
    simp only [rat, ← Int.cast_natCast (R:=ℚ), Int.toNat_of_nonneg (hn i),
      Int.toNat_of_nonneg hpos.le]

/-- Integer maximum of the cached nonnegative column base numerators. -/
def maxList : List ℤ → Charged ℤ
  | [] => ⟨0,0⟩
  | a::rest =>
    let old := maxList rest
    let z := op .maximum a old.value
    ⟨z.value,old.ticks+z.ticks⟩

theorem maxList_le (xs : List ℤ) (t : ℤ) :
    (maxList xs).value ≤ t ↔ 0 ≤ t ∧ ∀ a ∈ xs, a ≤ t := by
  induction xs with
  | nil => simp [maxList]
  | cons a xs ih =>
    simp only [maxList,op_value,eval,max_le_iff,ih,List.mem_cons,forall_eq_or_imp]
    tauto

theorem maxList_ticks (xs : List ℤ) (B : ℕ) (hb : ∀ a ∈ xs, |a| ≤ (2:ℤ)^B) :
    (maxList xs).ticks ≤ xs.length*(B+2)^2 := by
  induction xs with
  | nil => simp [maxList]
  | cons x xs ih =>
    have rest (a : ℤ) (h : a ∈ xs) := hb a (List.mem_cons_of_mem _ h)
    have hr := (maxList_le xs (maxList xs).value).mp le_rfl
    have hu := (maxList_le xs (2^B)).mpr ⟨by positivity, fun a ha => (le_abs_self a).trans (rest a ha)⟩
    have hc := costBound_of_abs .maximum x (maxList xs).value B (hb _ (by simp))
      ((abs_of_nonneg hr.1).symm ▸ hu)
    exact (Nat.add_le_add (ih rest) hc).trans_eq (by simp [Nat.add_mul])

structure Table (m n : ℕ) where
  low : Vector (Vector ℤ n) m
  high : Vector (Vector ℤ n) m
  den : ℤ

def tableAt {m n : ℕ} (v : Table m n) (k : Fin m ⊕ Fin m) (j : Fin n) : ℚ :=
  match k with
  | .inl i => rat v.low[i][j] v.den
  | .inr i => rat v.high[i][j] v.den

def matrix {m n : ℕ} (f : Fin m → Fin n → Charged ℤ) : Charged (Vector (Vector ℤ n) m) :=
  let rows := Vector.ofFn (fun i => vector (f i))
  ⟨rows.map Charged.value,(rows.map Charged.ticks).toList.sum⟩

theorem matrix_value {m n : ℕ} (f : Fin m → Fin n → Charged ℤ) (i : Fin m) (j : Fin n) :
    (matrix f).value[i][j] = (f i j).value := by
  simpa [matrix] using vector_value (f i) j

theorem matrix_ticks_le {m n : ℕ} (f : Fin m → Fin n → Charged ℤ) (c : ℕ)
    (h : ∀ i j, (f i j).ticks ≤ c) : (matrix f).ticks ≤ m*n*c := by
  simp only [matrix,Vector.map_ofFn,Vector.toList_ofFn,List.sum_ofFn,Function.comp_apply]
  calc
    _ ≤ ∑ _i : Fin m, n*c := Finset.sum_le_sum (fun i _ => vector_ticks_le _ c (h i))
    _ = _ := by simp; ring

/-- Each base column and each deviation is stored once. The two endpoint
blocks share the gap, row difference, complementary weight and denominator. -/
def endpointTable {m n : ℕ} (R C : Fin m → Fin n → ℤ) (H : ℤ)
    (x : Strategy m) (p d : ℤ) : Charged (Table m n) :=
  let br := dots R x.nums
  let bc := dots C x.nums
  let top := maxList bc.value.toList
  let gap := vector (fun j : Fin n => op .sub top.value bc.value[j])
  let diff := matrix (fun i j =>
    let u := op .mul (R i j) x.den
    let v := op .sub u.value br.value[j]
    ⟨v.value,u.ticks+v.ticks⟩)
  let cp := op .sub d p
  let lo := matrix (fun i j => linear cp.value diff.value[i][j] p gap.value[j])
  let hi := matrix (fun i j => linear p diff.value[i][j] cp.value gap.value[j])
  let cd := op .mul x.den H
  let den := op .mul cd.value d
  ⟨⟨lo.value,hi.value,den.value⟩,br.ticks+bc.ticks+top.ticks+gap.ticks+diff.ticks+
    cp.ticks+lo.ticks+hi.ticks+cd.ticks+den.ticks⟩

private theorem vector_mem {n : ℕ} (v : Vector ℤ n) (z : ℤ) :
    z ∈ v.toList ↔ ∃ j : Fin n, v[j]=z := by
  have h : v = Vector.ofFn (fun i : Fin n => v[i]) := by ext i hi; simp
  conv_lhs => rw [h,Vector.toList_ofFn,List.mem_ofFn]

private theorem base_rat {m n : ℕ} (M : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m)
    (j : Fin n) : ApproximateGateData.baseQ (fun i j => rat (M i j) H)
      (fun i : Fin m => rat x.nums[i] x.den) j = rat (dots M x.nums).value[j] (x.den*H) := by
  rw [dots_value]
  simp only [rat,Int.cast_sum,Int.cast_mul,ApproximateGateData.baseQ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every entry passed to the endpoint stage is the one defined using the
space of original rational payoffs and its exact best-column gap. -/
theorem endpoint_correct {m n : ℕ} [NeZero n] (R C : Fin m → Fin n → ℤ) (H : ℤ)
    (x : Strategy m) (p d : ℤ) (hH : 0 < H) (hD : 0 < x.den) (hd : d ≠ 0)
    (hx : ∀ i : Fin m, 0 ≤ x.nums[i]) (hC : ∀ i j, 0 ≤ C i j)
    (k : Fin m ⊕ Fin m) (j : Fin n) :
    tableAt (endpointTable R C H x p d).value k j =
      RationalStage.endpoint (rat p d) (fun i j => rat (R i j) H)
        (ApproximateGateData.baseQ (fun i j => rat (R i j) H) (fun i : Fin m => rat x.nums[i] x.den))
        (ApproximateGateData.gapQ (fun i j => rat (C i j) H) (fun i : Fin m => rat x.nums[i] x.den)) k j := by
  let v := (dots C x.nums).value
  let top := (maxList v.toList).value
  have hnn (i : Fin n) : 0 ≤ v[i] := by
    change 0 ≤ (dots C x.nums).value[i]
    rw [dots_value]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hx r) (hC r i)
  obtain ⟨best,_,hbest⟩ := Finset.univ.exists_max_image (fun i : Fin n => v[i]) Finset.univ_nonempty
  have hmax : top = v[best] := le_antisymm ((maxList_le _ _).mpr ⟨hnn _,fun z hz => by
    obtain ⟨i,rfl⟩ := (vector_mem v z).mp hz
    exact hbest i (Finset.mem_univ _)⟩) (((maxList_le _ top).mp le_rfl).2 _ ((vector_mem _ _).mpr ⟨best,rfl⟩))
  have hden : (0:ℚ) < (x.den*H:ℤ) := by exact_mod_cast mul_pos hD hH
  have hgap : ApproximateGateData.gapQ (fun i j => rat (C i j) H)
      (fun i : Fin m => rat x.nums[i] x.den) j = rat (top-v[j]) (x.den*H) := by
    unfold ApproximateGateData.gapQ
    simp_rw [base_rat]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => rat v[i] (x.den*H)) =
        rat top (x.den*H) := by
      rw [hmax]
      exact le_antisymm (Finset.sup'_le _ _ (fun i _ =>
        div_le_div_of_nonneg_right (by exact_mod_cast hbest i (Finset.mem_univ i)) hden.le))
        (Finset.le_sup' (fun i : Fin n => rat v[i] (x.den*H)) (Finset.mem_univ best))
    change Finset.univ.sup' _ (fun i : Fin n => rat v[i] (x.den*H)) - rat v[j] _ = _
    rw [hsup]
    simp [rat,sub_div]
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hh : (H:ℚ) ≠ 0 := by exact_mod_cast hH.ne'
  have hx' : (x.den:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  cases k with
  | inl i =>
    simp only [tableAt,endpointTable,matrix_value,vector_value,linear_value,op_value,eval,
      RationalStage.endpoint,base_rat,hgap]
    change rat ((d-p)*(R i j*x.den-(dots R x.nums).value[j])+p*(top-v[j])) (x.den*H*d) = _
    simp only [rat,Int.cast_sub,Int.cast_add,Int.cast_mul]
    field_simp
  | inr i =>
    simp only [tableAt,endpointTable,matrix_value,vector_value,linear_value,op_value,eval,
      RationalStage.endpoint,base_rat,hgap]
    change rat (p*(R i j*x.den-(dots R x.nums).value[j])+(d-p)*(top-v[j])) (x.den*H*d) = _
    simp only [rat,Int.cast_sub,Int.cast_add,Int.cast_mul]
    field_simp

theorem endpoint_resources {m n B : ℕ} (R C : Fin m → Fin n → ℤ) (H : ℤ)
    (x : Strategy m) (p d : ℤ) (hH : 0 ≤ H) (h1 : H ≤ (2:ℤ)^B)
    (hR : ∀ i j, R i j ∈ Set.Icc 0 H) (hC : ∀ i j, C i j ∈ Set.Icc 0 H)
    (hx : ∀ i : Fin m, 0 ≤ x.nums[i]) (hsum : (∑ i : Fin m, x.nums[i]) = x.den)
    (hX : x.den ≤ (2:ℤ)^B) (hp : 0 ≤ p) (hpd : p ≤ d) (hD : d ≤ (2:ℤ)^B) :
    (endpointTable R C H x p d).ticks ≤ (12*m*n+2*n+3)*(3*B+2)^2 ∧
      |(endpointTable R C H x p d).value.den| ≤ (2:ℤ)^(3*B) ∧
      ∀ i : Fin m, ∀ j : Fin n,
        |(endpointTable R C H x p d).value.low[i][j]| ≤ (2:ℤ)^(3*B+1) ∧
        |(endpointTable R C H x p d).value.high[i][j]| ≤ (2:ℤ)^(3*B+1) := by
  let U := (3*B+2)^2
  let br := (dots R x.nums).value
  let bc := (dots C x.nums).value
  let top := (maxList bc.toList).value
  let gap := vector (fun j : Fin n => op .sub top bc[j])
  let diff := matrix (fun i j =>
    let a := op .mul (R i j) x.den
    let v := op .sub a.value br[j]
    ⟨v.value,a.ticks+v.ticks⟩)
  have hX0 : 0 ≤ x.den := hsum ▸ Finset.sum_nonneg fun i _ => hx i
  have hxi (i : Fin m) : x.nums[i] ≤ (2:ℤ)^B := by
    apply le_trans _ hX
    rw [← hsum]
    exact Finset.single_le_sum (f:= fun j : Fin m => x.nums[j]) (fun j _ => hx j) (Finset.mem_univ _)
  have hp0 := hp.trans hpd
  have hpB : |p| ≤ (2:ℤ)^B := by rw [abs_of_nonneg hp]; exact hpd.trans hD
  have hcB : |d-p| ≤ (2:ℤ)^B := by rw [abs_of_nonneg (sub_nonneg.mpr hpd)]; linarith
  have pow₂ : (2:ℤ)^B * 2^B = 2^(2*B) := by rw [← pow_add]; congr 1; omega
  have hcap : x.den*H ≤ (2:ℤ)^(2*B) := (mul_le_mul hX h1 hH (by positivity)).trans_eq pow₂
  have hcapR (i : Fin m) (j : Fin n) : R i j*x.den ∈ Set.Icc 0 ((2:ℤ)^(2*B)) :=
    ⟨mul_nonneg (hR i j).1 hX0, (mul_le_mul (hR i j).2 hX hX0 hH).trans
      ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq pow₂)⟩
  have hcols (M : Fin m → Fin n → ℤ) (hM : ∀ i j, M i j ∈ Set.Icc 0 H) (j : Fin n) :
      (∑ i : Fin m, x.nums[i]*M i j) ∈ Set.Icc 0 ((2:ℤ)^(2*B)) := by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hM i j).1), ?_⟩
    calc _ ≤ ∑ i : Fin m, x.nums[i]*H := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hM i j).2 (hx i)
         _ = x.den*H := by rw [← Finset.sum_mul, hsum]
         _ ≤ _ := hcap
  have dt (M : Fin m → Fin n → ℤ) (hM : ∀ i j, M i j ∈ Set.Icc 0 H) :
      (dots M x.nums).ticks ≤ 2*m*n*U := by
    apply (dots_ticks M x.nums (3*B) (fun i j => (hM i j).1) hx ?_ ?_ ?_)
    · intro i j
      rw [abs_of_nonneg (hM i j).1]
      exact ((hM i j).2.trans h1).trans (pow_widen (by omega))
    · intro i
      rw [abs_of_nonneg (hx i)]
      exact (hxi i).trans (pow_widen (by omega))
    · exact fun j => (hcols M hM j).2.trans (pow_widen (by omega))
  have hbr (j : Fin n) : br[j] ∈ Set.Icc 0 ((2:ℤ)^(2*B)) := by
    change (dots R x.nums).value[j] ∈ _
    rw [dots_value]
    exact hcols R hR j
  have hbc (j : Fin n) : bc[j] ∈ Set.Icc 0 ((2:ℤ)^(2*B)) := by
    change (dots C x.nums).value[j] ∈ _
    rw [dots_value]
    exact hcols C hC j
  have hbcList (a : ℤ) (ha : a ∈ bc.toList) : a ∈ Set.Icc 0 ((2:ℤ)^(2*B)) := by
    obtain ⟨j,rfl⟩ := (vector_mem bc a).mp ha
    exact hbc j
  have ht : top ∈ Set.Icc 0 ((2:ℤ)^(2*B)) :=
    ⟨((maxList_le _ top).mp le_rfl).1, (maxList_le _ _).mpr ⟨by positivity,fun a ha => (hbcList a ha).2⟩⟩
  have htop := maxList_ticks bc.toList (3*B) (fun a ha => by
    rw [abs_of_nonneg (hbcList a ha).1]
    exact (hbcList a ha).2.trans (pow_widen (by omega)))
  rw [Vector.length_toList] at htop
  have charge {a b : ℤ} (o : Op) (ha : |a| ≤ (2:ℤ)^(2*B)) (hb : |b| ≤ (2:ℤ)^(2*B)) :
      cost o a b ≤ U := costBound_of_abs o a b (3*B)
        (ha.trans (pow_widen (by omega))) (hb.trans (pow_widen (by omega)))
  have abs₂ {a : ℤ} (h : a ∈ Set.Icc 0 ((2:ℤ)^(2*B))) : |a| ≤ (2:ℤ)^(2*B) :=
    (abs_of_nonneg h.1).symm ▸ h.2
  have abs₁ {a : ℤ} (h : a ∈ Set.Icc 0 ((2:ℤ)^B)) : |a| ≤ (2:ℤ)^(2*B) :=
    (abs_of_nonneg h.1).symm ▸ h.2.trans (pow_widen (by omega))
  have hsub {a b : ℤ} (ha : a ∈ Set.Icc 0 ((2:ℤ)^(2*B))) (hb : b ∈ Set.Icc 0 ((2:ℤ)^(2*B))) :
      |a-b| ≤ (2:ℤ)^(2*B) := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hgt : gap.ticks ≤ n*U := vector_ticks_le _ _ (fun j =>
    charge .sub (abs₂ ht) (abs₂ (hbc j)))
  have hgap (j : Fin n) : |gap.value[j]| ≤ (2:ℤ)^(2*B) := by
    simp only [gap,vector_value,op_value,eval]
    exact hsub ht (hbc j)
  have hdt : diff.ticks ≤ m*n*(2*U) := matrix_ticks_le _ _ (fun i j => by
    have a := charge .mul (abs₁ ⟨(hR i j).1, (hR i j).2.trans h1⟩) (abs₁ ⟨hX0,hX⟩)
    have b := charge .sub (abs₂ (hcapR i j)) (abs₂ (hbr j))
    exact (Nat.add_le_add a b).trans_eq (by ring))
  have hdiff (i : Fin m) (j : Fin n) : |diff.value[i][j]| ≤ (2:ℤ)^(2*B) := by
    simp only [diff,matrix_value,op_value,eval]
    exact hsub (hcapR i j) (hbr j)
  have three : B+2*B = 3*B := by omega
  have block (u v : ℤ) (hu : |u| ≤ (2:ℤ)^B) (hv : |v| ≤ (2:ℤ)^B) :
      (matrix (fun i j => linear u diff.value[i][j] v gap.value[j])).ticks ≤ m*n*(3*U) := by
    exact matrix_ticks_le _ _ fun i j => by simpa only [three,U] using linear_ticks hu hv (hdiff i j) (hgap j)
  have cp := charge .sub (abs₁ ⟨hp0,hD⟩) (hpB.trans (pow_widen (by omega)))
  have cd := charge .mul (abs₁ ⟨hX0,hX⟩) (abs₁ ⟨hH,h1⟩)
  have den := charge .mul (abs₂ ⟨mul_nonneg hX0 hH,hcap⟩) (abs₁ ⟨hp0,hD⟩)
  refine ⟨?_, ?_, ?_⟩
  · change (dots R x.nums).ticks+(dots C x.nums).ticks+(maxList bc.toList).ticks+gap.ticks+diff.ticks+
        cost .sub d p+(matrix (fun i j => linear (d-p) diff.value[i][j] p gap.value[j])).ticks+
        (matrix (fun i j => linear p diff.value[i][j] (d-p) gap.value[j])).ticks+
        cost .mul x.den H + cost .mul (x.den*H) d ≤ _
    grw [dt R hR, dt C hC, htop,hgt,hdt,cp,block _ _ hcB hpB,block _ _ hpB hcB,cd,den]
    dsimp [U]
    ring_nf
    omega
  · change |x.den*H*d| ≤ _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hX0 hH) hp0),show 3*B=2*B+B by omega, pow_add]
    exact mul_le_mul hcap hD hp0 (by positivity)
  · intro i j
    have term {a b : ℤ} (ha : |a| ≤ (2:ℤ)^B) (hb : |b| ≤ (2:ℤ)^(2*B)) :
        |a*b| ≤ (2:ℤ)^(3*B) := by
      rw [abs_mul,← three,pow_add]
      exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
    have pair {a b u v : ℤ} (ha : |a| ≤ (2:ℤ)^B) (hb : |b| ≤ (2:ℤ)^B)
        (hu : |u| ≤ (2:ℤ)^(2*B)) (hv : |v| ≤ (2:ℤ)^(2*B)) :
        |a*u+b*v| ≤ (2:ℤ)^(3*B+1) := by
      apply (abs_add_le _ _).trans
      rw [pow_succ]
      linarith [term ha hu,term hb hv]
    change |(matrix (fun i j => linear (d-p) diff.value[i][j] p gap.value[j])).value[i][j]| ≤ _ ∧
      |(matrix (fun i j => linear p diff.value[i][j] (d-p) gap.value[j])).value[i][j]| ≤ _
    simp only [matrix_value,linear_value]
    exact ⟨pair hcB hpB (hdiff i j) (hgap j), pair hpB hcB (hdiff i j) (hgap j)⟩

end Feedback.HostEndpointCost
