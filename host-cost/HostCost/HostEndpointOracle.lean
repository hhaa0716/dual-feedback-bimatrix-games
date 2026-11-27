import HostCost.HostEndpointCost
import HostCost.HostNormalize
import HostCost.HostComparison
import HostCost.HostGridCost
import OracleCost.ApproximateEncodedCorrect
import OracleCost.ApproximateEncodedCost
import OracleCost.ApproximateEncodedWidth

/-! Normalize each materialized endpoint entry once, run the charged oracle
on the indexed two-block table, and read the original upper endpoint and
the feedback mixture directly from its unreduced integers. -/
namespace Feedback.HostEndpointOracle
open HostEndpointCost ApproximateMeter ApproximatePrimitives
open scoped BigOperators
variable {m n : ℕ}

def numerator (v : Table m n) (s : Fin m ⊕ Fin m) (j : Fin n) : ℤ :=
  match s with
  | .inl i => v.low[i][j]
  | .inr i => v.high[i][j]

def flat (v : Table m n) (i : Fin (m+m)) (j : Fin n) : ℚ :=
  tableAt v (finSumFinEquiv.symm i) j

private theorem flat_num (v : Table m n) (s : Fin m ⊕ Fin m) (j : Fin n) :
    rat (numerator v s j) v.den = tableAt v s j := by cases s <;> rfl

def canonical (v : Table m n) : Charged (Vector (Vector ℚ n) (m+m)) :=
  let q := if h : 0 < v.den then
      HostGridCost.collect fun i : Fin (m+m) => HostGridCost.collect fun j : Fin n =>
        HostNormalize.rat (numerator v (finSumFinEquiv.symm i) j) v.den.toNat (by omega)
    else ⟨Vector.replicate (m+m) (Vector.replicate n 0),0⟩
  ⟨q.value,cost .lt 0 v.den+q.ticks⟩

theorem canonical_value (v : Table m n) (hv : 0 < v.den) (i : Fin (m+m)) (j : Fin n) :
    (canonical v).value[i][j] = flat v i j := by
  simp only [canonical,dif_pos hv,HostGridCost.collect_value,HostNormalize.rat_value]
  rw [←Int.cast_natCast (R:=ℚ),Int.toNat_of_nonneg hv.le]
  exact flat_num _ _ _

structure RawWidth (v : Table m n) (D : ℕ) : Prop where
  den_pos : 0 < v.den
  denominator : |v.den| ≤ (2:ℤ)^D
  numerator_bound : ∀ s j, |numerator v s j| ≤ (2:ℤ)^D

private theorem absNat {u : ℤ} {b : ℕ} (h : |u| ≤ (2:ℤ)^b) : u.natAbs ≤ 2^b := by
  rw [←Int.natCast_natAbs] at h
  exact_mod_cast h

theorem canonical_ticks (v : Table m n) (D : ℕ) (h : RawWidth v D) :
    (canonical v).ticks ≤ (D+2)^2+(m+m)*n*((8*D+13)*(D+2)^2) := by
  have hd : v.den.toNat ≤ 2^D := by
    exact_mod_cast (show (v.den.toNat:ℤ) ≤ (2:ℤ)^D by
      rw [Int.toNat_of_nonneg h.den_pos.le]
      exact (le_abs_self _).trans h.denominator)
  have hlt := costBound_of_abs .lt 0 v.den D (by simp) h.denominator
  simp only [canonical,dif_pos h.den_pos]
  apply Nat.add_le_add hlt
  rw [Nat.mul_assoc]
  apply HostGridCost.collect_ticks
  intro i
  apply HostGridCost.collect_ticks
  intro j
  exact HostNormalize.rat_budget _ _ _ _ (absNat (h.numerator_bound _ _)) hd

theorem canonical_width (v : Table m n) (D : ℕ) (h : RawWidth v D) (i : Fin (m+m)) (j : Fin n) :
    |(flat v i j).num| ≤ (2:ℤ)^D ∧ (flat v i j).den ≤ 2^D := by
  apply EndpointEncoding.Bits.canonical
  exact ⟨_,v.den,h.den_pos.ne',h.numerator_bound _ _,h.denominator,(flat_num _ _ _).symm⟩

local instance [NeZero m] : NeZero (m+m) := ⟨by have := NeZero.pos m; omega⟩

def run [NeZero m] [NeZero n] (v : Table m n) (N : ℕ) :
    Charged (ApproximateEncodedOracle.Output (m+m) n) :=
  let a := canonical v
  let z := ApproximateEncodedOracle.solve (fun i j => a.value[i][j]) N
  ⟨z.value,a.ticks+z.ticks⟩

theorem run_value [NeZero m] [NeZero n] (v : Table m n) (N : ℕ) (hv : 0 < v.den) :
    (run v N).value = (ApproximateEncodedOracle.solve (flat v) N).value := by
  change (ApproximateEncodedOracle.solve _ _).value = _
  rw [show (fun i j => (canonical v).value[i][j]) = flat v from funext fun i => funext (canonical_value v hv i)]

theorem run_ticks [NeZero m] [NeZero n] (v : Table m n) (N L D k : ℕ)
    (h : RawWidth v D) (ha : ∀ i j, -1 ≤ flat v i j ∧ flat v i j ≤ 1)
    (hk : 6*N ≤ 2^k) (hm : m+m ≤ L) (hn : n ≤ L) :
    (run v N).ticks ≤ (D+2)^2+(m+m)*n*((8*D+13)*(D+2)^2) +
      ApproximateEncodedOracle.oraclePolynomial L D k (6*N) := by
  change (canonical v).ticks+(ApproximateEncodedOracle.solve _ _).ticks ≤ _
  rw [show (fun i j => (canonical v).value[i][j]) = flat v from
    funext fun i => funext (canonical_value v h.den_pos i)]
  exact Nat.add_le_add (canonical_ticks v D h)
    (ApproximateEncodedOracle.solve_ticks _ _ _ _ _ ha (canonical_width v D h) hk hm hn)

abbrev Reply (m n : ℕ) := ApproximateEncodedOracle.Output (m+m) n

def lo (a : Reply m n) : Vector ℤ m :=
  Vector.ofFn fun i : Fin m => a.rowNumerators[finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin m)]

def hi (a : Reply m n) : Vector ℤ m :=
  Vector.ofFn fun i : Fin m => a.rowNumerators[finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin m)]

def mix (a : Reply m n) (p d : ℤ) : Charged (Strategy m) :=
  feedback p d (lo a) (hi a)

def column (a : Reply m n) : Strategy n := ⟨a.colNumerators,a.colDen⟩

def gate (a : Reply m n) (t : ℚ) : Charged Bool :=
  HostComparison.le a.upper (HostComparison.fixed t)

/-- All public certificate observations, in the labeled endpoint row type. -/
structure Represents {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    (a : Reply m n) (z : ApproximateLP.Certificate U ε) : Prop where
  rowDen_pos : 0 < a.rowDen
  colDen_pos : 0 < a.colDen
  upperDen_pos : 0 < a.upper.2
  lowerDen_pos : 0 < a.lower.2
  lowRow : ∀ i : Fin m, rat (lo a)[i] a.rowDen = z.x (.inl i)
  highRow : ∀ i : Fin m, rat (hi a)[i] a.rowDen = z.x (.inr i)
  col : ∀ j : Fin n, rat (column a).nums[j] (column a).den = z.y j
  upper : ApproximateEncodedOracle.rat a.upper = z.upper
  lower : ApproximateEncodedOracle.rat a.lower = z.lower

theorem run_restore [NeZero m] [NeZero n] (v : Table m n) (hv : 0 < v.den)
    (U : (Fin m ⊕ Fin m) → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ U (finSumFinEquiv.symm i) j ∧ U (finSumFinEquiv.symm i) j ≤ 1)
    (he : ∀ s j, tableAt v s j = U s j) :
    Represents (run v N).value (ApproximateEndpoint.restore U finSumFinEquiv
      (ApproximateLP.solve (fun i j => U (finSumFinEquiv.symm i) j) N hN ha)) := by
  rw [run_value _ _ hv, show flat v = fun i j => U (finSumFinEquiv.symm i) j from
    funext fun i => funext (he _)]
  have hz := ApproximateEncodedOracle.solve_correct _ N hN ha
  rw [ApproximateCache.solveCached_eq_solve] at hz
  refine ⟨hz.rowDen_pos,hz.colDen_pos,hz.upperDen_pos,hz.lowerDen_pos,?_,?_,hz.col,hz.upper,hz.lower⟩
  · intro i
    simpa only [lo,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,ApproximateEndpoint.restore,
      ApproximateEncodedOracle.rat,HostEndpointCost.rat] using
      hz.row (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin m))
  · intro i
    simpa only [hi,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,ApproximateEndpoint.restore,
      ApproximateEncodedOracle.rat,HostEndpointCost.rat] using
      hz.row (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin m))

theorem run_correct [NeZero m] [NeZero n] (v : Table m n) (hv : 0 < v.den)
    (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hx : AlgorithmExit.mixed x) (hw : 0 ≤ w ∧ w ≤ 1)
    (h : ∀ s j, tableAt v s j = RationalStage.endpoint w R (ApproximateGateData.baseQ R x)
      (ApproximateGateData.gapQ C x) s j) :
    Represents (run v (2^49)).value (ApproximateGateData.solveAt w R C x hR hC hx hw) := by
  rw [ApproximateGateData.solveAt_eq_raw]
  exact run_restore v hv _ _ _ _ h

theorem Represents.gate_eq {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    {a : Reply m n} {z : ApproximateLP.Certificate U ε} (h : Represents a z) (t : ℚ) :
    (gate a t).value = decide (z.upper ≤ t) := by
  rw [gate,HostComparison.le_value _ _ h.upperDen_pos (by
    change (0:ℤ) < (t.den:ℤ)
    exact_mod_cast t.den_pos),
    HostComparison.fixed_value,←h.upper]
  rfl

theorem Represents.mix_eq {w ε : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    {a : Reply m n} {z : ApproximateLP.Certificate (RationalStage.endpoint w R base gap) ε}
    (h : Represents a z) (p d : ℤ) (hd : d ≠ 0) (hw : w = rat p d) (i : Fin m) :
    rat (mix a p d).value.nums[i] (mix a p d).value.den = ApproximateEndpoint.feedbackQ z i :=
  feedback_correct _ p d _ _ _ hd h.rowDen_pos.ne' hw (fun j => (h.lowRow j).symm)
    (fun j => (h.highRow j).symm) i

theorem gate_ticks (a : Reply m n) (t : ℚ) (u b : ℕ) (hu : HostComparison.Bound a.upper u)
    (ht : HostComparison.Bound (HostComparison.fixed t) b) :
    (gate a t).ticks ≤ 3*(u+b+2)^2 := HostComparison.le_ticks _ _ _ _ hu ht

private theorem split_nneg {a d : ℤ} (hd : 0 < d) (h : 0 ≤ rat a d) : 0 ≤ a := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have h' := (le_div_iff₀ hd').mp h
  rw [zero_mul] at h'
  exact_mod_cast h'

private theorem split_mass {ι : Type} [Fintype ι] (a : ι → ℤ) (d : ℤ) (hd : 0 < d)
    (h : (∑ i, rat (a i) d) = 1) : (∑ i, a i) = d := by
  simp only [rat,←Finset.sum_div,←Int.cast_sum] at h
  have h' := (div_eq_iff (show (d:ℚ) ≠ 0 by exact_mod_cast hd.ne')).mp h
  simpa only [one_mul,Int.cast_inj] using h'

theorem Represents.row_counts {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    {a : Reply m n} {z : ApproximateLP.Certificate U ε} (h : Represents a z) :
    (∀ i : Fin m, 0 ≤ (lo a)[i]) ∧ (∀ i : Fin m, 0 ≤ (hi a)[i]) ∧
      (∑ i : Fin m, ((lo a)[i]+(hi a)[i])) = a.rowDen := by
  refine ⟨fun i => split_nneg h.rowDen_pos ((h.lowRow i).symm ▸ z.x_nonneg _),
    fun i => split_nneg h.rowDen_pos ((h.highRow i).symm ▸ z.x_nonneg _),?_⟩
  apply split_mass _ _ h.rowDen_pos
  have hs := z.x_sum
  rw [Fintype.sum_sum_type] at hs
  simp only [←h.lowRow,←h.highRow] at hs
  simpa only [rat,Int.cast_add,add_div,Finset.sum_add_distrib] using hs

theorem Represents.column_counts {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    {a : Reply m n} {z : ApproximateLP.Certificate U ε} (h : Represents a z) :
    (0 < (column a).den) ∧ (∀ i : Fin n, 0 ≤ (column a).nums[i]) ∧
      (∑ i : Fin n, (column a).nums[i]) = (column a).den := by
  refine ⟨h.colDen_pos,fun i => split_nneg h.colDen_pos ((h.col i).symm ▸ z.y_nonneg _),?_⟩
  apply split_mass _ _ h.colDen_pos
  change (∑ i : Fin n, rat (column a).nums[i] (column a).den) = 1
  simpa only [h.col] using z.y_sum

/-- Well-formed integer counts hold for every admissible raw table,
including tables supplied independently of a game/center witness. -/
theorem run_counts [NeZero m] [NeZero n] (v : Table m n) (N : ℕ) (hN : 0 < N)
    (hv : 0 < v.den) (ha : ∀ i j, -1 ≤ flat v i j ∧ flat v i j ≤ 1) :
    let a := (run v N).value
    (0 < a.rowDen ∧ 0 < a.colDen ∧ 0 < a.upper.2) ∧
    ((∀ i : Fin m, 0 ≤ (lo a)[i]) ∧ (∀ i : Fin m, 0 ≤ (hi a)[i]) ∧
      (∑ i : Fin m, ((lo a)[i]+(hi a)[i])) = a.rowDen) ∧
    ((∀ j : Fin n, 0 ≤ (column a).nums[j]) ∧ (∑ j : Fin n, (column a).nums[j]) = (column a).den) := by
  have h := run_restore v hv (tableAt v) N hN ha (fun _ _ => rfl)
  exact ⟨⟨h.rowDen_pos,h.colDen_pos,h.upperDen_pos⟩,h.row_counts,h.column_counts.2⟩

theorem Represents.mix_resources {U : (Fin m ⊕ Fin m) → Fin n → ℚ} {ε : ℚ}
    {a : Reply m n} {z : ApproximateLP.Certificate U ε} (h : Represents a z) (p d : ℤ)
    (P X : ℕ) (hp : 0 < p) (hpd : p < d) (hd : d ≤ (2:ℤ)^P) (hX : a.rowDen ≤ (2:ℤ)^X) :
    let q := (mix a p d).value
    (mix a p d).ticks ≤ (4*m+1)*(P+X+2)^2 ∧ 0 < q.den ∧ q.den ≤ (2:ℤ)^(P+X) ∧
      (∀ i : Fin m, 0 ≤ q.nums[i]) ∧ (∑ i : Fin m, q.nums[i]) = q.den := by
  obtain ⟨hl,hh,hm⟩ := h.row_counts
  have hr := feedback_resources p d a.rowDen (lo a) (hi a) hp.le hpd.le hd hX hl hh hm
  have hg := feedback_grid p d a.rowDen (lo a) (hi a) hp hpd h.rowDen_pos hl hh hm
  have positive := hg.1
  exact ⟨hr.1,by change 0 < (feedback p d (lo a) (hi a)).value.den; omega,hr.2.1,
    fun i => (hr.2.2 i).1,by
    simp only [mix,feedback_num,feedback_den]⟩

theorem run_resources [NeZero m] [NeZero n] (v : Table m n) (N L D k : ℕ) (hN : 0 < N)
    (h : RawWidth v D) (ha : ∀ i j, -1 ≤ flat v i j ∧ flat v i j ≤ 1)
    (hk : 6*N ≤ 2^k) (hm : m+m ≤ L) (hn : n ≤ L) :
    let K := 6*N
    let U := L*K^2
    let B := ApproximateRoundMeter.polyWidth L L U K
    let W := EncodedReadout.width L D B
    let a := (run v N).value
    (run v N).ticks ≤ (D+2)^2+(m+m)*n*((8*D+13)*(D+2)^2)+
      ApproximateEncodedOracle.oraclePolynomial L D k K ∧
    ApproximateEncodedOracle.StrategyWidth a B (B+U) ∧ HostComparison.Bound a.upper (W+U) := by
  refine ⟨run_ticks _ _ _ _ _ h ha hk hm hn,?_,?_⟩
  · rw [run_value _ _ h.den_pos]
    exact ApproximateEncodedOracle.strategy_width_polynomial _ _ _ hN ha hm hn
  · rw [run_value _ _ h.den_pos]
    have w := ApproximateEncodedOracle.payoff_width_polynomial _ N L D hN ha (canonical_width v D h) hm hn
    dsimp only at w ⊢
    set W := EncodedReadout.width L D _
    set U := L*(6*N)^2
    have liftW : (2:ℕ)^W ≤ 2^(W+U) := Nat.pow_le_pow_right (by decide) (by omega)
    have cast_abs {y : ℤ} {b : ℕ} (hy : y.natAbs ≤ 2^b) : |y| ≤ (2:ℤ)^b := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast hy
    exact ⟨cast_abs (w.2.1.trans liftW),cast_abs w.2.2.2⟩

theorem table_width {B : ℕ} (R C : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m) (p d : ℤ)
    (hH : 0 < H) (h1 : H ≤ (2:ℤ)^B)
    (hR : ∀ i j, R i j ∈ Set.Icc 0 H) (hC : ∀ i j, C i j ∈ Set.Icc 0 H)
    (hx : ∀ i : Fin m, 0 ≤ x.nums[i]) (hsum : (∑ i : Fin m, x.nums[i]) = x.den)
    (hX0 : 0 < x.den) (hX : x.den ≤ (2:ℤ)^B) (hp : 0 ≤ p) (hpd : p ≤ d)
    (hd : 0 < d) (hD : d ≤ (2:ℤ)^B) : RawWidth (endpointTable R C H x p d).value (3*B+1) := by
  obtain ⟨_,hden,hnum⟩ := endpoint_resources R C H x p d hH.le h1 hR hC hx hsum hX hp hpd hD
  refine ⟨mul_pos (mul_pos hX0 hH) hd,hden.trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_⟩
  rintro (i|i) j
  · exact (hnum i j).1
  · exact (hnum i j).2

theorem flat_unit [NeZero n] (v : Table m n) (w : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hx : AlgorithmExit.mixed x) (hw : 0 ≤ w ∧ w ≤ 1)
    (h : ∀ s j, tableAt v s j = RationalStage.endpoint w R (ApproximateGateData.baseQ R x)
      (ApproximateGateData.gapQ C x) s j) :
    ∀ i j, -1 ≤ flat v i j ∧ flat v i j ≤ 1 := by
  have hb (M : Fin m → Fin n → ℚ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (j : Fin n) :
      0 ≤ ApproximateGateData.baseQ M x j ∧ ApproximateGateData.baseQ M x j ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (hM i j).1),?_⟩
    calc _ ≤ ∑ i, x i * 1 := Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hM i j).2 (hx.1 i))
         _ = 1 := by simpa using hx.2
  have hg (j : Fin n) : 0 ≤ ApproximateGateData.gapQ C x j ∧ ApproximateGateData.gapQ C x j ≤ 1 :=
    ⟨sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ _)),
      (sub_le_self _ (hb C hC j).1).trans (Finset.sup'_le _ _ (fun i _ => (hb C hC i).2))⟩
  intro i j
  rw [flat,h]
  exact ApproximateEndpoint.endpoint_bounds _ _ _ _ hw hR (hb R hR) hg _ _

#print axioms run_correct
#print axioms run_resources
#print axioms Represents.mix_resources

end Feedback.HostEndpointOracle
