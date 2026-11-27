import Feedback.ApproximateGates
import Feedback.ApproximateCachedEndpoint
import Feedback.ApproximateGrid
import Feedback.PhysicalShared
import Feedback.AlgorithmRun
import Feedback.RationalGateOutput
import Feedback.SlackParameters

/-! A rational algorithm using only the additive finite matrix-game oracle.
The execution does not use an exact saddle or a noncomputable selector.
An exact second saddle is chosen only inside the proof that a wholly
unsuccessful execution would give a forbidden physical trajectory. -/
namespace Feedback.ApproximateRun
open AlgorithmExit RationalGateOutput WeightedTest ApproximateGrid
open scoped BigOperators

-- The huge long-clock fuel is needed only after an initialization gate fails.
-- Do not move a closed application into the module's eager initializer.
set_option compiler.extract_closed false

variable {m n : ℕ}

structure Game (m n : ℕ) where
  R : Fin m → Fin n → ℚ
  C : Fin m → Fin n → ℚ
  hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1
  hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1

def Game.flip (g : Game m n) : Game n m :=
  ⟨swap g.C, swap g.R, fun i j => g.hC j i, fun i j => g.hR j i⟩

abbrev storeMatrix (M : Fin m → Fin n → ℚ) := ApproximateEndpoint.payoffTable M

theorem storeMatrix_eq (M : Fin m → Fin n → ℚ) : storeMatrix M = M :=
  ApproximateEndpoint.payoffTable_eq M

def Game.store (g : Game m n) : Game m n :=
  ⟨storeMatrix g.R, storeMatrix g.C, by simpa only [storeMatrix_eq] using g.hR,
    by simpa only [storeMatrix_eq] using g.hC⟩

theorem Game.store_eq (g : Game m n) : g.store = g := by
  cases g
  simp [Game.store,storeMatrix_eq]

abbrev Row (d : ℕ) := {x : Fin d → ℚ // mixed x}
abbrev Bank (d : ℕ) := ℕ → Row d
abbrev Pair (m n : ℕ) := (Fin m → ℚ) × (Fin n → ℚ)

/-- Evaluate each coordinate once before using the row many times. -/
def storedRow (x : Row m) : Row m :=
  let v := Vector.ofFn x.1
  ⟨fun i => v[i], by
    simpa only [v, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] using x.2⟩

theorem storedRow_eq (x : Row m) : storedRow x = x := by
  apply Subtype.ext
  funext i
  simp [storedRow]

variable [NeZero m] [NeZero n]

def initialBank : Bank m := fun _ => ⟨pureAt 0, pure_mixed 0⟩

def center (c : Clock) (a : Row m) (b : Bank m) : Row m :=
  storedRow ⟨qcenter c a.1 (fun k => (b k).1),
    qcenter_mixed c a.1 (fun k => (b k).1) a.2 (fun k => (b k).2)⟩

def stage (g : Game m n) (x : Row m) :=
  ApproximateGates.step g.R g.C g.hR g.hC x.1 x.2

def feedback (g : Game m n) (x : Row m) : Row m :=
  ⟨(stage g x).q, ApproximateGates.step_q_mixed g.R g.C g.hR g.hC x.1 x.2⟩

def update (c : Clock) (b : Bank m) (q : Row m) : Bank m :=
  let v := storedRow q
  let f (k : ℕ) : Row m := ⟨qstep c k (b k).1 v.1,
    qstep_mixed c k (b k).1 v.1 (b k).2 v.2⟩
  let rows := Vector.ofFn (fun k : Fin c.K => storedRow (f k.val))
  fun k => if hk : k < c.K then rows[k] else ⟨pureAt 0,pure_mixed 0⟩

theorem update_val (c : Clock) (b : Bank m) (q : Row m) (k : ℕ) (hk : k < c.K) :
    (update c b q k).1 = qstep c k (b k).1 q.1 := by
  simp [update, hk, storedRow_eq]

/-- The continuation is evaluated only after the three passing tests fail. -/
def loop (g : Game m n) (c : Clock) (a : Row m) : ℕ → Bank m → Option (Pair m n)
  | 0, _ => none
  | left+1, b =>
    let x := center c a b
    let z := stage g x
    match z.output with
    | some pair => some pair
    | none => loop g c a left (update c b ⟨z.q,
        ApproximateGates.step_q_mixed g.R g.C g.hR g.hC x.1 x.2⟩)

def filter (g : Game m n) (c : Clock) (a : Row m) : Option (Pair m n) :=
  loop g c a (qT c) initialBank

/-- A counterfactual continuation is used for identifying each failed
prefix. The finite executable loop above also stops on an earlier success. -/
def bank (g : Game m n) (c : Clock) (a : Row m) : ℕ → Bank m
  | 0 => initialBank
  | t+1 =>
    let b := bank g c a t
    update c b (feedback g (center c a b))

def query (g : Game m n) (c : Clock) (a : Row m) (t : ℕ) : Row m :=
  center c a (bank g c a t)

theorem loop_sound (g : Game m n) (c : Clock) (a : Row m) (fuel : ℕ)
    (b : Bank m) {pair : Pair m n} (h : loop g c a fuel b = some pair) :
    eqm ApproximateGates.s g.R g.C pair.1 pair.2 := by
  induction fuel generalizing b with
  | zero => simp [loop] at h
  | succ fuel ih =>
    let x := center c a b
    cases hz : (stage g x).output with
    | none =>
      simp only [loop, show (stage g (center c a b)).output = none from hz] at h
      exact ih _ h
    | some y =>
      have hh : some y = some pair := by
        simpa only [loop, show (stage g (center c a b)).output = some y from hz] using h
      obtain rfl := Option.some.inj hh
      exact (ApproximateGates.step_sound g.R g.C g.hR g.hC x.1 x.2 hz).1

theorem loop_none (g : Game m n) (c : Clock) (a : Row m) (fuel t : ℕ)
    (h : loop g c a fuel (bank g c a t) = none) :
    ∀ k < fuel, (stage g (query g c a (t+k))).output = none := by
  induction fuel generalizing t with
  | zero => simp
  | succ fuel ih =>
    let x := query g c a t
    have hz : (stage g x).output = none := by
      cases he : (stage g x).output with
      | none => rfl
      | some pair =>
        have : some pair = none := by
          simpa only [loop, show (stage g (center c a (bank g c a t))).output = some pair
            from he] using h
        contradiction
    have hnext : loop g c a fuel (bank g c a (t+1)) = none := by
      simp only [loop, show (stage g (center c a (bank g c a t))).output = none from hz] at h
      exact h
    intro k hk
    cases k with
    | zero => simpa only [Nat.add_zero] using hz
    | succ k =>
      simpa only [Nat.add_succ, Nat.succ_add] using ih (t+1) hnext k (by omega)

omit [NeZero m] [NeZero n] in
private theorem unit_cast (M : Fin m → Fin n → ℚ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    ∀ i j, 0 ≤ table M i j ∧ table M i j ≤ 1 := by
  intro i j
  change 0 ≤ (M i j : ℝ) ∧ (M i j : ℝ) ≤ 1
  exact ⟨by exact_mod_cast (hM i j).1, by exact_mod_cast (hM i j).2⟩

private theorem center_eq (g : Game m n) (c : Clock) (a : Row m) (t : ℕ) :
    lit (query g c a t).1 =
      bankCenter c.K (lit a.1) (fun k u => lit (bank g c a u k).1) t := by
  simp only [query,center,storedRow_eq]
  exact qcenter_cast c _ _

abbrev Inner : ℝ := (ApproximateGates.p : ℝ)

theorem inner_eq_slack : Inner = SlackParameters.inner := by
  norm_num [Inner, ApproximateGates.p, ApproximateGates.s, SlackParameters.inner,
    SlackParameters.target]

/-- The same primal-dual calls that drove the rational bank certify strict
separation on every column. Proof-only best column indices may be chosen
arbitrarily within the set of maxima. -/
noncomputable def physical (g : Game m n) (c : Clock) (a : Row m) (value : ℝ)
    (safe : ∀ j, value ≤ base (table g.R) (lit a.1) j)
    (failed : ∀ t < c.T, (stage g (query g c a t)).output = none) :
    MatrixRun m n c.K c.T (c.D m) c.h Inner value := by
  let x := query g c a
  let π (t : ℕ) := ApproximateGates.firstDual g.R g.C g.hR g.hC (x t).1 (x t).2
  let best (t : ℕ) := FilterAlgorithm.best (table g.C) (lit (x t).1)
  refine {
    R := table g.R, C := table g.C, anchor := lit a.1
    branch := fun k t => lit (bank g c a t k).1
    firstDual := π, best := best
    Runit := unit_cast g.R g.hR, Cunit := unit_cast g.C g.hC
    anchorMix := (ApproximateGrid.mixed_cast_iff a.1).mpr a.2
    branchMix := fun k _ t => (ApproximateGrid.mixed_cast_iff _).mpr (bank g c a t k).2
    security_cert := safe
    table_best := ?_, first_certificate := ?_, rounded := ?_ }
  · intro t _ j
    rw [← center_eq]
    change base (table g.C) (lit (x t).1) j ≤ base (table g.C) (lit (x t).1) (best t)
    exact (le_top _ _).trans_eq (FilterAlgorithm.best_eq _ _)
  · intro t ht j
    rw [← center_eq]
    have h := ApproximateGates.step_none_first g.R g.C g.hR g.hC
      (x t).1 (x t).2 (failed t ht) j
    simpa only [gap, FilterAlgorithm.best_eq (table g.C) (lit (x t).1), base] using h
  · intro k hk t _
    change lit (update c (bank g c a t) (feedback g (x t)) k).1 =
      gridRow (c.D m) (mixRows (rate c.h k) (lit (bank g c a t k).1) (feedbackRow Inner (π t)))
    rw [update_val c _ _ k hk]
    rw [← ApproximateGates.step_q_cast g.R g.C g.hR g.hC (x t).1 (x t).2]
    exact qstep_cast c _ _ _

def ExcludeAtInner : Prop :=
  ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (z : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h Inner value)
    (second : MatrixRun.ReferenceOutputs Clock.long z),
    Inner < value → MatrixRun.ReferenceFails Clock.long z second → False

private theorem filter_total (exclude : ExcludeAtInner) (g : Game m n) (a : Row m) (v : ℝ)
    (hv : Inner < v) (safe : ∀ j, v ≤ base (table g.R) (lit a.1) j) :
    filter g Clock.long a ≠ none := by
  intro hf
  let c := Clock.long
  have hfail : ∀ t < c.T, (stage g (query g c a t)).output = none := by
    have h := loop_none g c a (qT c) 0 hf
    simpa only [Nat.zero_add, ClockRational.stepCount_eq] using h
  let z := physical g c a v safe hfail
  let second : MatrixRun.ReferenceOutputs c z := fun i =>
    Classical.choice (endpoint_saddle_exists _ _ _ _)
  apply exclude m n v z second hv
  intro i
  let x := query g c a i.val
  let q := lit (stage g x).q
  have hcast : q = feedbackRow Inner (z.firstDual i.val) :=
    ApproximateGates.step_q_cast g.R g.C g.hR g.hC x.1 x.2
  have hb : (ApproximateGates.b : ℝ) = TimeSupport.threshold Inner := by
    norm_num [ApproximateGates.b, ApproximateGates.p, ApproximateGates.s,
      ApproximateGates.r, TimeSupport.threshold, Inner]
  have hall (u : Fin m → ℝ) (hu : u = q)
      (w : EndpointSaddle (1/5) (table g.R) (base (table g.R) u) (gap (table g.C) u)) :
      TimeSupport.threshold Inner <
        psi (1/5) (rowRegret (table g.R) u w.y) (colRegret (table g.C) u w.y) := by
    subst u
    rw [← hb]
    exact ApproximateGates.step_none_reference g.R g.C g.hR g.hC x.1 x.2
      (hfail i.val i.isLt) w
  exact hall _ hcast.symm (second i)

def resolution : ℕ := 2^49
abbrev error : ℚ := 1/(resolution : ℚ)

def security (M : Fin m → Fin n → ℚ) (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    ApproximateLP.Certificate M error :=
  ApproximateCache.solveCached M resolution (by norm_num [resolution])
    (fun i j => ⟨(by norm_num : (-1 : ℚ) ≤ 0).trans (hM i j).1,(hM i j).2⟩)

/-- A high row upper bound gives a reliable maximizing anchor through the
same certificate's lower bound. With two low upper bounds cross the
minimizing strategies. A high column certificate is used after transposing. -/
def dispatch (g : Game m n) (r : ApproximateLP.Certificate g.R error)
    (d : ApproximateLP.Certificate g.flip.R error) : Option (Pair m n) :=
  if ApproximateGates.s < r.upper then
    filter g Clock.long ⟨r.x, r.x_nonneg, r.x_sum⟩
  else if ApproximateGates.s < d.upper then
    (filter g.flip Clock.long ⟨d.x, d.x_nonneg, d.x_sum⟩).map Prod.swap
  else some (d.y,r.y)

/-- The executable only calls the elementary rational oracle. -/
def solve (g : Game m n) : Option (Pair m n) :=
  let a := g.store
  dispatch a (security a.R a.hR) (security a.flip.R a.flip.hR)

theorem solve_eq_dispatch (g : Game m n) :
    solve g = dispatch g (security g.R g.hR) (security g.flip.R g.flip.hR) :=
  congrArg (fun a : Game m n => dispatch a (security a.R a.hR) (security a.flip.R a.flip.hR))
    (Game.store_eq g)

omit [NeZero m] [NeZero n] in
private theorem cheap_sound (g : Game m n) (r : ApproximateLP.Certificate g.R error)
    (d : ApproximateLP.Certificate g.flip.R error) (hr : r.upper ≤ ApproximateGates.s)
    (hd : d.upper ≤ ApproximateGates.s) : eqm ApproximateGates.s g.R g.C d.y r.y := by
  refine ⟨⟨d.y_nonneg,d.y_sum⟩,⟨r.y_nonneg,r.y_sum⟩,?_,?_⟩
  · intro i
    have h₁ : pay r.y (g.R i) ≤ ApproximateGates.s := by
      simpa only [pay, mul_comm] using (r.primal i).trans hr
    have h₂ : 0 ≤ pay d.y (fun k => pay r.y (g.R k)) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (d.y_nonneg k)
        (Finset.sum_nonneg (fun j _ => mul_nonneg (r.y_nonneg j) (g.hR k j).1)))
    exact (sub_le_self _ h₂).trans h₁
  · intro j
    have h₁ : pay d.y (swap g.C j) ≤ ApproximateGates.s := by
      simpa only [pay, Game.flip, swap, mul_comm] using (d.primal j).trans hd
    have h₂ : 0 ≤ pay r.y (fun l => pay d.y (swap g.C l)) :=
      Finset.sum_nonneg (fun l _ => mul_nonneg (r.y_nonneg l)
        (Finset.sum_nonneg (fun i _ => mul_nonneg (d.y_nonneg i) (g.hC i l).1)))
    exact (sub_le_self _ h₂).trans h₁

private theorem dispatch_sound (g : Game m n) (r : ApproximateLP.Certificate g.R error)
    (d : ApproximateLP.Certificate g.flip.R error) {pair : Pair m n}
    (h : dispatch g r d = some pair) : eqm ApproximateGates.s g.R g.C pair.1 pair.2 := by
  by_cases hr : ApproximateGates.s < r.upper
  · have hf : filter g Clock.long ⟨r.x,r.x_nonneg,r.x_sum⟩ = some pair := by
      simpa only [dispatch, if_pos hr] using h
    exact loop_sound _ _ _ _ _ hf
  · by_cases hd : ApproximateGates.s < d.upper
    · have hf : (filter g.flip Clock.long ⟨d.x,d.x_nonneg,d.x_sum⟩).map Prod.swap = some pair := by
        simpa only [dispatch, if_neg hr, if_pos hd] using h
      cases hh : filter g.flip Clock.long ⟨d.x,d.x_nonneg,d.x_sum⟩ with
      | none => simp [hh] at hf
      | some y =>
        have he := loop_sound _ _ _ _ _ hh
        have heq : y.swap = pair := by simpa only [hh, Option.map_some, Option.some.injEq] using hf
        subst pair
        exact ⟨he.2.1,he.1,he.2.2.2,he.2.2.1⟩
    · have heq : (d.y,r.y) = pair := by
        simpa only [dispatch, if_neg hr, if_neg hd, Option.some.injEq] using h
      subst pair
      exact cheap_sound g r d (le_of_not_gt hr) (le_of_not_gt hd)

theorem solve_sound (g : Game m n) {pair : Pair m n} (h : solve g = some pair) :
    eqm ApproximateGates.s g.R g.C pair.1 pair.2 := by
  rw [solve_eq_dispatch] at h
  exact dispatch_sound g _ _ h

private theorem high_filter (exclude : ExcludeAtInner) (g : Game m n)
    (r : ApproximateLP.Certificate g.R error) (hr : ApproximateGates.s < r.upper) :
    filter g Clock.long ⟨r.x,r.x_nonneg,r.x_sum⟩ ≠ none := by
  have hp : ApproximateGates.p + error ≤ ApproximateGates.s := by
    norm_num [ApproximateGates.p, ApproximateGates.s, error, resolution]
  have hv : ApproximateGates.p < r.lower := by linarith [r.gap]
  apply filter_total exclude g _ (r.lower : ℝ) (by exact_mod_cast hv)
  intro j
  change (r.lower : ℝ) ≤ ∑ i, (r.x i : ℝ)*(g.R i j : ℝ)
  exact_mod_cast r.dual j

theorem solve_ne_none (exclude : ExcludeAtInner) (g : Game m n) : solve g ≠ none := by
  let r := security g.R g.hR
  let d := security g.flip.R g.flip.hR
  rw [solve_eq_dispatch]
  change dispatch g r d ≠ none
  by_cases hr : ApproximateGates.s < r.upper
  · simpa only [dispatch, if_pos hr] using high_filter exclude g r hr
  · by_cases hd : ApproximateGates.s < d.upper
    · have h := high_filter exclude g.flip d hd
      cases hh : filter g.flip Clock.long ⟨d.x,d.x_nonneg,d.x_sum⟩ with
      | none => exact False.elim (h hh)
      | some y => simp [dispatch,hr,hd,hh]
    · simp [dispatch,hr,hd]

/-- Exact output at the published precision. The sole analytic premise
excludes physical failed trajectories at the explicitly smaller precision.
Without this premise solve_sound still certifies every returned pair. -/
theorem all_games (exclude : ExcludeAtInner) (g : Game m n) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), solve g = some (x,y) ∧
      eqm (39703/200000) g.R g.C x y ∧
      rowRegret (table g.R) (lit x) (lit y) ≤ (39703/200000 : ℝ) ∧
      colRegret (table g.C) (lit x) (lit y) ≤ (39703/200000 : ℝ) := by
  cases hs : solve g with
  | none => exact False.elim (solve_ne_none exclude g hs)
  | some pair =>
    have he := solve_sound g hs
    have hre := (eqm_cast_iff ApproximateGates.s g.R g.C pair.1 pair.2).mpr he
    have hmax := ((eqm_iff_regrets (table g.R) (table g.C) _ _).mp hre).2.2
    refine ⟨pair.1,pair.2,rfl,he,?_⟩
    simpa only [ApproximateGates.s, Rat.cast_div, Rat.cast_ofNat] using hmax

#print axioms physical
#print axioms solve_sound
#print axioms all_games

end Feedback.ApproximateRun
