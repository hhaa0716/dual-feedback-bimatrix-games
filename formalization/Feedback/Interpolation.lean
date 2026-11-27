import Feedback.Main
import Feedback.FilterConvolution

/-! Exact exponential evolution with the actual dual feedback held constant on
each time step.  The local grid error comes from the deterministic rounding of
the same matrix run. All real points of every cell are included. -/
noncomputable section
open scoped BigOperators
namespace Feedback

/-- New-input mass after a duration measured in units of the decay time. -/
def expMass (p : ℝ) : ℝ := 1 - Real.exp (-p)

theorem expMass_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ expMass p ∧ expMass p ≤ 1 ∧ expMass p ≤ p := by
  unfold expMass
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), ?_, ?_⟩
  · linarith [Real.exp_pos (-p)]
  · linarith [Real.add_one_le_exp (-p)]

theorem euler_mass_error {p : ℝ} (hp : 0 ≤ p) : |p - expMass p| ≤ p^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (expMass_bounds hp).2.2)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp p) (Real.exp_pos (-p)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hlow := (expMass_bounds hp).2.2
  unfold expMass at *
  nlinarith only [h, mul_nonneg hp (show 0 ≤ Real.exp (-p) - (1-p) by linarith)]

def expNodes {m : ℕ} (p : ℝ) (x₀ : Fin m → ℝ) (q : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => x₀
  | t+1 => mixRows (expMass p) (expNodes p x₀ q t) (q t)

/-- At physical time h*(t+θ), p=h*α and θ is the fraction of the cell. -/
def expCell {m : ℕ} (p : ℝ) (x₀ : Fin m → ℝ) (q : ℕ → Fin m → ℝ)
    (t : ℕ) (θ : ℝ) : Fin m → ℝ :=
  mixRows (expMass (θ*p)) (expNodes p x₀ q t) (q t)

theorem expNodes_mix {m : ℕ} {p : ℝ} (hp : 0 ≤ p) {x₀ : Fin m → ℝ}
    (hx₀ : isRowMix x₀) {q : ℕ → Fin m → ℝ} (hq : ∀ t, isRowMix (q t))
    (t : ℕ) : isRowMix (expNodes p x₀ q t) := by
  induction t with
  | zero => exact hx₀
  | succ t ih => exact rowMix_mixture _ ⟨(expMass_bounds hp).1, (expMass_bounds hp).2.1⟩ ih (hq t)

theorem expCell_mix {m : ℕ} {p θ : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    {x₀ : Fin m → ℝ} (hx₀ : isRowMix x₀) {q : ℕ → Fin m → ℝ}
    (hq : ∀ t, isRowMix (q t)) (t : ℕ) : isRowMix (expCell p x₀ q t θ) := by
  have he := expMass_bounds (mul_nonneg hθ hp)
  exact rowMix_mixture _ ⟨he.1, he.2.1⟩ (expNodes_mix hp hx₀ hq t) (hq t)

private theorem abs_sub_unit {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

/-- Stability at a mesh node. The discount 1-p absorbs the local mass error
p² and prevents growth proportional to the number of cells. -/
private theorem node_projection_error {m : ℕ} {p ε : ℝ} {L : ℕ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (x q : ℕ → Fin m → ℝ) (hx₀ : isRowMix (x 0)) (hq : ∀ t, isRowMix (q t))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hstep : ∀ t < L, |rowPay (x (t+1)) a -
      ((1-p)*rowPay (x t) a + p*rowPay (q t) a)| ≤ ε) (t : ℕ) (ht : t ≤ L) :
    |rowPay (x t) a - rowPay (expNodes p (x 0) q t) a| ≤ p + (t:ℝ)*ε := by
  induction t with
  | zero => simpa [expNodes] using hp
  | succ t ih =>
    have old := ih (by omega)
    let X := rowPay (x t) a
    let Q := rowPay (q t) a
    let Y := rowPay (expNodes p (x 0) q t) a
    have move : |Q-Y| ≤ 1 := abs_sub_unit (rowPay_bounds _ _ (hq t) ha)
      (rowPay_bounds _ _ (expNodes_mix hp hx₀ hq t) ha)
    have damp : |(1-p)*(X-Y)| ≤ (1-p)*(p+t*ε) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
      exact mul_le_mul_of_nonneg_left old (sub_nonneg.mpr hp1)
    have mass : |(p-expMass p)*(Q-Y)| ≤ p^2 := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (euler_mass_error hp) move (abs_nonneg _) (sq_nonneg p)
    rw [expNodes, rowPay_mixture]
    change |rowPay (x (t+1)) a - ((1-expMass p)*Y + expMass p*Q)| ≤ _
    have e := hstep t (by omega)
    change |rowPay (x (t+1)) a - ((1-p)*X+p*Q)| ≤ ε at e
    calc
      _ = |(rowPay (x (t+1)) a - ((1-p)*X+p*Q)) +
          (1-p)*(X-Y) + (p-expMass p)*(Q-Y)| := by congr 1; ring
      _ ≤ (|rowPay (x (t+1)) a - ((1-p)*X+p*Q)| + |(1-p)*(X-Y)|) +
          |(p-expMass p)*(Q-Y)| := (abs_add_le ..).trans
            (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ (ε + (1-p)*(p+t*ε)) + p^2 := add_le_add (add_le_add e damp) mass
      _ ≤ _ := by
        push_cast
        nlinarith only [mul_nonneg hp (mul_nonneg (Nat.cast_nonneg t) hε)]

theorem cell_projection_error {m : ℕ} {p ε θ : ℝ} {L : ℕ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (x q : ℕ → Fin m → ℝ) (hx₀ : isRowMix (x 0)) (hq : ∀ t, isRowMix (q t))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hstep : ∀ t < L, |rowPay (x (t+1)) a -
      ((1-p)*rowPay (x t) a + p*rowPay (q t) a)| ≤ ε) (t : ℕ) (ht : t ≤ L) :
    |rowPay (x t) a - rowPay (expCell p (x 0) q t θ) a| ≤ 2*p + (t:ℝ)*ε := by
  let Y := rowPay (expNodes p (x 0) q t) a
  let Q := rowPay (q t) a
  have node := node_projection_error hp hp1 hε x q hx₀ hq a ha hstep t ht
  have move : |Y-Q| ≤ 1 := abs_sub_unit
    (rowPay_bounds _ _ (expNodes_mix hp hx₀ hq t) ha) (rowPay_bounds _ _ (hq t) ha)
  have he := expMass_bounds (mul_nonneg hθ hp)
  have mass : |expMass (θ*p)*(Y-Q)| ≤ p := by
    rw [abs_mul, abs_of_nonneg he.1]
    exact (mul_le_of_le_one_right he.1 move).trans
      (he.2.2.trans (mul_le_of_le_one_left hp hθ1))
  rw [expCell, rowPay_mixture]
  change |rowPay (x t) a - ((1-expMass (θ*p))*Y+expMass (θ*p)*Q)| ≤ _
  calc
    _ = |(rowPay (x t) a - Y) + expMass (θ*p)*(Y-Q)| := by congr 1; ring
    _ ≤ |rowPay (x t) a - Y| + |expMass (θ*p)*(Y-Q)| := abs_add_le .. 
    _ ≤ _ := by linarith only [node, mass, show rowPay (expNodes p (x 0) q t) a = Y from rfl]

/-- Every normalized payoff projection of the branch interpolant is the
exact causal convolution of the same projected dual feedback. -/
theorem expCell_projection_convolution {m : ℕ} {h : ℝ} (hh : 0 < h) (α : ℝ)
    (x₀ : Fin m → ℝ) (q : ℕ → Fin m → ℝ) (hq : ∀ j, isRowMix (q j))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    rowPay (expCell (h*α) x₀ q n θ) a = filterConvolution α (rowPay x₀ a)
      (cellSignal h (fun j => rowPay (q j) a)) (((n:ℝ)+θ)*h) := by
  let xp (j : ℕ) := rowPay (expNodes (h*α) x₀ q j) a
  let qp (j : ℕ) := rowPay (q j) a
  have hbound (j : ℕ) : |qp j| ≤ 1 := by
    obtain ⟨h0,h1⟩ := rowPay_bounds _ _ (hq j) ha
    exact (abs_of_nonneg h0).trans_le h1
  have hstep (j : ℕ) :
      xp (j+1) = Real.exp (-(h*α))*xp j + (1-Real.exp (-(h*α)))*qp j := by
    simp [xp, qp, expNodes, rowPay_mixture, expMass]
  have h := filterConvolution_nodes α (rowPay x₀ a) hh qp xp hbound rfl hstep n hθ hθ'
  simpa [expCell, rowPay_mixture, expMass, xp, qp] using h.symm

theorem Clock.step_size_bound (c : Clock) : c.h < c.mu/40 := by
  have hc := (Nat.le_ceil (40*c.S/c.mu)).trans_lt (show (⌈40*c.S/c.mu⌉₊:ℝ) < c.T by
    unfold Clock.T
    push_cast
    linarith)
  have h := (div_lt_iff₀ c.mu_pos).mp hc
  unfold Clock.h
  apply (div_lt_iff₀ (Nat.cast_pos.mpr c.T_pos)).mpr
  linarith

namespace MatrixRun
variable {m n L : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K L (c.D m) c.h s value)

def continuousBranch (k t : ℕ) (θ : ℝ) : Fin m → ℝ :=
  expCell (rate c.h k) (z.branch k 0) (fun u => feedbackRow s (z.firstDual u)) t θ

def continuousCenter (t : ℕ) (θ : ℝ) : Fin m → ℝ :=
  anchoredRows z.anchor (fun k : Fin c.K => z.continuousBranch c k.val t θ)

theorem continuousBranch_mix {s₀ : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (k : ℕ) (hk : k < c.K) (t : ℕ) (hθ : 0 ≤ s₀) :
    isRowMix (z.continuousBranch c k t s₀) :=
  expCell_mix (rate_pos c.h_pos k).le hθ (z.branchMix k hk 0)
    (fun u => feedbackRow_mix s (z.firstDual u) hs hs') t

theorem paper_branch_projection (hm : 0 < m) (hL : L ≤ c.T) (hs : 0 < s) (hs' : s ≤ 1/2)
    (k : ℕ) (hk : k < c.K) (t : ℕ) (ht : t ≤ L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    |rowPay (z.branch k t) a - rowPay (z.continuousBranch c k t θ) a| < 11*c.mu/200 := by
  have main := cell_projection_error (rate_pos c.h_pos k).le (rate_le_one c.h_pos c.h_le_one k)
    (c.eps_nonneg hm) hθ hθ1 (z.branch k) (fun u => feedbackRow s (z.firstDual u))
    (z.branchMix k hk 0) (fun u => feedbackRow_mix s (z.firstDual u) hs hs') a ha
    (fun u hu => z.step_projection hs hs' c.h_pos c.h_le_one (c.D_pos hm) k hk u hu a ha) t ht
  have hp : rate c.h k ≤ c.h := by simpa [rate] using rate_antitone c.h_pos (Nat.zero_le k)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (ht.trans hL)) (c.eps_nonneg hm)
  exact main.trans_lt (by linarith only [hp, c.step_size_bound, he, c.total_round_error hm])

/-- A sign-indicator test recovers the variation norm because both rows have
mass one. In particular the uniform projection estimate also proves the
paper's unanchored ℓ¹ estimate for every branch. -/
theorem paper_branch_l1 (hm : 0 < m) (hL : L ≤ c.T) (hs : 0 < s) (hs' : s ≤ 1/2)
    (k : ℕ) (hk : k < c.K) (t : ℕ) (ht : t ≤ L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ i, |z.branch k t i - z.continuousBranch c k t θ i| < 11*c.mu/100 := by
  let x := z.branch k t
  let y := z.continuousBranch c k t θ
  let a : Fin m → ℝ := fun i => if 0 ≤ x i-y i then 1 else 0
  have ha (i : Fin m) : 0 ≤ a i ∧ a i ≤ 1 := by dsimp [a]; split <;> norm_num
  have hzero : ∑ i, (x i-y i) = 0 := by
    rw [Finset.sum_sub_distrib, (z.branchMix k hk t).2, (z.continuousBranch_mix c hs hs' k hk t hθ).2,
      sub_self]
  have hsgn (i : Fin m) : |x i-y i| = 2*(x i*a i - y i*a i) - (x i-y i) := by
    dsimp only [a]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have e := (abs_lt.mp (z.paper_branch_projection c hm hL hs hs' k hk t ht θ hθ hθ1 a ha)).2
  change rowPay x a - rowPay y a < _ at e
  change ∑ i, |x i-y i| < _
  simp_rw [hsgn]
  rw [Finset.sum_sub_distrib, hzero, sub_zero, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change 2*(rowPay x a - rowPay y a) < _
  linarith only [e]

theorem paper_center_projection (hm : 0 < m) (hL : L ≤ c.T) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t ≤ L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    |rowPay (bankCenter c.K z.anchor z.branch t) a -
      rowPay (z.continuousCenter c t θ) a| ≤ 33*c.mu/800 := by
  let D := fun k : Fin c.K => rowPay (z.branch k.val t) a - rowPay (z.continuousBranch c k.val t θ) a
  have hsum : |∑ k, D k| ≤ (c.K:ℝ)*(11*c.mu/200) := calc
    _ ≤ ∑ k, |D k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin c.K, 11*c.mu/200 := Finset.sum_le_sum
      fun k _ => (z.paper_branch_projection c hm hL hs hs' k.val k.isLt t ht θ hθ hθ1 a ha).le
    _ = _ := by simp
  have hdiff : rowPay (bankCenter c.K z.anchor z.branch t) a - rowPay (z.continuousCenter c t θ) a =
      (3/(4*(c.K:ℝ)))*∑ k, D k := by
    simp only [bankCenter, continuousCenter, rowPay_anchor, D, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/(4*(c.K:ℝ)))]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 3/(4*(c.K:ℝ)))).trans ?_
  have hK : (c.K:ℝ) ≠ 0 := (Nat.cast_pos.mpr c.K_pos).ne'
  exact le_of_eq (by field_simp; ring)

/-- Separation about the concrete normalized exponential center, with the
actual dual row, original best-response column, and prescribed anchor floor.
There is no independent interpolation-error hypothesis. -/
theorem paper_continuous_column_separation (hm : 0 < m) (hL : L ≤ c.T)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (t : ℕ) (ht : t < L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : Fin n) :
    let row := fun j => rowPay (z.continuousCenter c t θ) (fun i => z.R i j)
    let col := fun j => rowPay (z.continuousCenter c t θ) (fun i => z.C i j)
    let q := rowPay (feedbackRow s (z.firstDual t)) (fun i => z.R i j)
    let a := clipSlope s (z.rawSlope t)
    let anchor := rowPay z.anchor (fun i => z.R i j)
    1/5*(1+a) - (clipA s + clipB s*a)
        - payoffScale s*clipPenalty s (decide (t < window c.h (c.H-1))) - c.mu
      ≤ payoffScale s*(q-row j+a*(col (z.best t)-col j)) -
        (max (1/5) (payoffScale s*anchor) - payoffScale s*anchor)/4 := by
  let x := bankCenter c.K z.anchor z.branch t
  let y := z.continuousCenter c t θ
  let r := fun (u : Fin m → ℝ) (j : Fin n) => rowPay u (fun i => z.R i j)
  let b := fun (u : Fin m → ℝ) (j : Fin n) => rowPay u (fun i => z.C i j)
  let a := clipSlope s (z.rawSlope t)
  let err := (r y j-r x j) + a*((b x (z.best t)-b y (z.best t))+(b y j-b x j))
  have hr := (abs_le.mp (z.paper_center_projection c hm hL (by linarith) (by linarith)
    t ht.le θ hθ hθ1 _ (fun i => z.Runit i j))).1
  have hbest := (abs_le.mp (z.paper_center_projection c hm hL (by linarith) (by linarith)
    t ht.le θ hθ hθ1 _ (fun i => z.Cunit i (z.best t)))).2
  have hj := (abs_le.mp (z.paper_center_projection c hm hL (by linarith) (by linarith)
    t ht.le θ hθ hθ1 _ (fun i => z.Cunit i j))).1
  change _ ≤ r x j-r y j at hr
  change b x (z.best t)-b y (z.best t) ≤ _ at hbest
  change _ ≤ b x j-b y j at hj
  have hab := clipSlope_mem (c := z.rawSlope t) hs hs'
  have ha : 0 ≤ a := by dsimp [a]; linarith [hab.1]
  have ha' : a ≤ 4 := hab.2.trans (clip_parameters hs hs').2.2.2
  have hb : (b x (z.best t)-b y (z.best t)) + (b y j-b x j) ≤ 2*(33*c.mu/800) := by
    linarith only [hbest,hj]
  have he : err ≤ c.mu := by
    dsimp only [err]
    have h := (mul_le_mul_of_nonneg_left hb ha).trans
      (mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*(33*c.mu/800) by have := c.mu_pos; positivity))
    linarith only [hr, h, c.mu_pos]
  have hk := payoffScale_bounds hs hs'
  have hscaled : payoffScale s * err ≤ c.mu :=
    (mul_le_mul_of_nonneg_left he hk.1.le).trans (mul_le_of_le_one_left c.mu_pos.le hk.2)
  have main := z.paper_column_separation c hm hL hs hs' hv t ht j _ hscaled
  dsimp only at main ⊢
  dsimp only [err, a, r, b, x, y] at main
  linarith only [main]

/-- The matrix-run branch at physical time (t+θ)h uses the actual
stepwise dual feedback from the input matrices. -/
theorem continuousBranch_convolution {m n L : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K L (c.D m) c.h s value) (hs : 0 < s) (hs' : s ≤ 1/2)
    (k t : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    rowPay (z.continuousBranch c k t θ) a =
      filterConvolution ((1/64:ℝ)^k) (rowPay (z.branch k 0) a)
        (cellSignal c.h (fun j => rowPay (feedbackRow s (z.firstDual j)) a)) (((t:ℝ)+θ)*c.h) :=
  expCell_projection_convolution c.h_pos _ _ _ (fun j => feedbackRow_mix s (z.firstDual j) hs hs')
    a ha t θ hθ hθ'

end MatrixRun
end Feedback
