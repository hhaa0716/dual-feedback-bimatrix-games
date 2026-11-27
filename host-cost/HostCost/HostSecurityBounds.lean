import HostCost.HostSecurity
import OracleCost.ApproximateEncodedWidth
import OracleCost.ApproximateOraclePolynomial

namespace Feedback.HostSecurity
open ApproximateEncodedOracle HostEndpointCost HostCandidateCost
open Polynomial

def K : ℕ := 6*ApproximateRun.resolution
def steps {R : Type*} [Semiring R] (x k : R) : R := x*k^2
def width {R : Type*} [Semiring R] (x k : R) : R :=
  let u := steps x k
  (x+1)+(u+1)+(k+1)+((x+1)+(u+1)+(k+1)+1)*(u+1)

def basis {R : Type*} [Semiring R] (x k : R) := width x k+steps x k
def upperSize {R : Type*} [Semiring R] (x d k : R) :=
  x+1+width x k+d*(x+1)+steps x k

theorem natAbs_le {a : ℤ} {b : ℕ} (h : a.natAbs ≤ 2^b) : |a| ≤ (2:ℤ)^b := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem resolution_pos : 0 < ApproximateRun.resolution := by decide
theorem rate_bits : K ≤ 2^52 := by decide

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem security_bounds (M : Fin m → Fin n → ℚ) (L b : ℕ)
    (hu : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1)
    (hd : ∀ i j, (M i j).num.natAbs ≤ 2^b ∧ (M i j).den ≤ 2^b)
    (hm : m ≤ L) (hn : n ≤ L) :
    let z := security M
    z.ticks ≤ oraclePolynomial L b 52 K ∧
    HostOutput.Fits (row z.value) (basis L K) ∧
    HostOutput.Fits (col z.value) (basis L K) ∧
    (high z.value).ticks ≤ 3*(upperSize L b K+32+2)^2+1 := by
  let a := (security M).value
  have ha i j : -1 ≤ M i j ∧ M i j ≤ 1 := ⟨(by norm_num : (-1:ℚ) ≤ 0).trans (hu i j).1,(hu i j).2⟩
  have he i j : |(M i j).num| ≤ (2:ℤ)^b ∧ (M i j).den ≤ 2^b :=
    ⟨natAbs_le (hd i j).1,(hd i j).2⟩
  have hs := strategy_width_polynomial M _ L resolution_pos ha hm hn
  have hw := payoff_width_polynomial M _ L b resolution_pos ha he hm hn
  have hra := security_rep M hu
  have hrow : a.rowDen ≤ (2:ℤ)^(basis L K) := (le_abs_self _).trans (natAbs_le hs.row_den)
  have hcol : a.colDen ≤ (2:ℤ)^(basis L K) := (le_abs_self _).trans (natAbs_le hs.col_den)
  have hfixed : HostComparison.Bound (HostComparison.fixed ApproximateGates.s) 32 := by norm_num [HostComparison.Bound,HostComparison.fixed,ApproximateGates.s]
  have hup : HostComparison.Bound a.upper (upperSize L b K) := by
    refine ⟨(natAbs_le hw.2.1).trans ?_, natAbs_le hw.2.2.2⟩
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.le_add_right _ _)
  have hp := HostComparison.le_ticks _ _ _ _ hup hfixed
  exact ⟨solve_ticks M _ _ _ _ ha he rate_bits hm hn,⟨row_valid hra,hrow⟩,
    ⟨col_valid hra,hcol⟩,Nat.add_le_add_right hp 1⟩

noncomputable def clockPoly (k : ℕ) : ℕ[X] := basis X (C k)
noncomputable def upperPoly (k : ℕ) : ℕ[X] := upperSize X X (C k)

theorem clockPoly_eval (k x : ℕ) : (clockPoly k).eval x = basis x k := by
  simp [clockPoly,basis,width,steps]

theorem upperPoly_eval (k x : ℕ) : (upperPoly k).eval x = upperSize x x k := by
  simp [upperPoly,upperSize,width,steps]

end Feedback.HostSecurity

