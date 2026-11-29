import Feedback.Cube.Expr
import Feedback35.Cube.Objective
import Mathlib.Algebra.BigOperators.Fin

namespace Feedback.Cube.New35.HeadTail

open scoped BigOperators

variable {ι : Type}

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixl:70 " /ₑ " => Expr.div

private abbrev q (a b : ℤ) : Expr ι := .const a b

private def sumList : List (Expr ι) → Expr ι
  | [] => q 0 1
  | e :: es => e +ₑ sumList es

def finSum {n : ℕ} (fn : Fin n → Expr ι) : Expr ι :=
  sumList (List.ofFn fn)

private theorem real_sumList (ρ : ι → ℝ) (es : List (Expr ι)) :
    (sumList es).real ρ = (es.map (Expr.real ρ)).sum := by
  induction es with
  | nil => simp [sumList, q, Expr.real]
  | cons e es ih => simp [sumList, Expr.real, ih]

@[simp] theorem finSum_real (ρ : ι → ℝ) {n : ℕ} (fn : Fin n → Expr ι) :
    (finSum fn).real ρ = ∑ i : Fin n, (fn i).real ρ := by
  simp [finSum, real_sumList, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- Full 24-panel trapezoid including the half weights at its endpoints. -/
def trapezoidE (a b : Expr ι) : Expr ι :=
  (a.positive +ₑ b.positive) *ₑ q 1 384 +ₑ finSum (fun i : Fin 23 =>
    ((a *ₑ q (23 - (i.val : ℤ)) 24 +ₑ b *ₑ q ((i.val : ℤ) + 1) 24).positive) *ₑ q 1 192)

@[simp] theorem trapezoidE_real (ρ : ι → ℝ) (a b : Expr ι) :
    (trapezoidE a b).real ρ = trapezoid24 (a.real ρ) (b.real ρ) := by
  simp only [trapezoidE, trapezoid24, Expr.real, q, finSum_real,
    Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one, posPart]
  apply congrArg₂ (· + ·)
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, mul_comm (Expr.real ρ a), mul_comm (Expr.real ρ b), one_mul]

def ratioE (u v : Expr ι) : Expr ι :=
  .minimum (q 1 4) ((v -ₑ u).positive /ₑ (q 4 1 *ₑ v))

def tailKE (w : Expr ι) : Expr ι :=
  w *ₑ (q 2 1 -ₑ q 3 1 *ₑ w) *ₑ q 250000 344997

def tailE (u v : Expr ι) : Expr ι :=
  let w := ratioE u v
  let k := tailKE w
  let one := q 1 1
  (v -ₑ u).positive.square *ₑ
    ((one +ₑ w).square +ₑ (one -ₑ q 4 1 *ₑ w) *ₑ (one +ₑ k)) /ₑ
    (q 64 1 *ₑ ((one -ₑ w).square -ₑ w.square *ₑ k))

@[simp] theorem tailE_real (ρ : ι → ℝ) (u v : Expr ι) :
    (tailE u v).real ρ = tailBound (u.real ρ) (v.real ρ) := by
  simp only [tailE, tailKE, ratioE, tailBound, tailK, tailRatio, posPart, Expr.real, q]
  norm_num

/-- The gate is an input expression so that this component can be checked on
its own and composed with any enclosure of the same gate. -/
def endpointA (f u v : Expr ι) : Expr ι :=
  (v +ₑ f *ₑ u -ₑ q 2 1 *ₑ f) *ₑ q 1 2

def endpointB (f u v : Expr ι) : Expr ι :=
  (v -ₑ f *ₑ u) *ₑ q 1 2

def withTrapezoid (f u v J : Expr ι) : Expr ι :=
  let fu := f *ₑ u
  fu *ₑ q 1 8 -ₑ v *ₑ q 1 8 +ₑ
    (q 3 1 *ₑ (v +ₑ fu).square +ₑ (v +ₑ fu -ₑ q 2 1 *ₑ f).positive.square -ₑ
      q 4 1 *ₑ (v -ₑ fu).positive.square) /ₑ (q 64 1 *ₑ f) +ₑ
    J +ₑ tailE u v -ₑ f *ₑ u.square *ₑ q 1 10 -ₑ v.square *ₑ q 1 10

def headAndTailE (f u v : Expr ι) : Expr ι :=
  withTrapezoid f u v (trapezoidE (endpointA f u v) (endpointB f u v))

theorem withTrapezoid_real (ρ : ι → ℝ) (f u v J : Expr ι) (z : ℝ)
    (hGate : f.real ρ = gate z)
    (hJ : J.real ρ = trapezoid24 ((endpointA f u v).real ρ) ((endpointB f u v).real ρ)) :
    (withTrapezoid f u v J).real ρ = headAndTail z (u.real ρ) (v.real ρ) := by
  norm_num [withTrapezoid, headAndTail, Expr.real, q, tailE_real, hGate, endpointA,
    endpointB, hJ, posPart, div_eq_mul_inv]

theorem headAndTailE_real (ρ : ι → ℝ) (f u v : Expr ι) (z : ℝ)
    (hGate : f.real ρ = gate z) :
    (headAndTailE f u v).real ρ = headAndTail z (u.real ρ) (v.real ρ) := by
  exact withTrapezoid_real _ _ _ _ _ z hGate (trapezoidE_real _ _ _)

theorem headAndTailE_enclosed (env : ι → Interval) (ρ : ι → ℝ)
    (h : ∀ i, (env i).Contains (ρ i)) (f u v : Expr ι) (z : ℝ) (hGate : f.real ρ = gate z)
    (out : Interval) (ok : (headAndTailE f u v).enclose env = some out) :
    out.Contains (headAndTail z (u.real ρ) (v.real ρ)) := by
  rw [← headAndTailE_real ρ f u v z hGate]
  exact Expr.enclose_sound h ok

inductive TrapezoidMode where
  | full | nonpositive | nonnegative
  deriving DecidableEq

def TrapezoidMode.valid (m : TrapezoidMode) (a b : ℝ) : Prop :=
  match m with
  | .full => True
  | .nonpositive => a ≤ 0 ∧ b ≤ 0
  | .nonnegative => 0 ≤ a ∧ 0 ≤ b

def TrapezoidMode.term (m : TrapezoidMode) (a b : Expr ι) : Expr ι :=
  match m with
  | .full => trapezoidE a b
  | .nonpositive => q 0 1
  | .nonnegative => (a +ₑ b) *ₑ q 1 16

theorem TrapezoidMode.real_term (m : TrapezoidMode) (ρ : ι → ℝ) (a b : Expr ι)
    (h : m.valid (a.real ρ) (b.real ρ)) :
    (m.term a b).real ρ = trapezoid24 (a.real ρ) (b.real ρ) := by
  cases m with
  | full => exact trapezoidE_real ρ a b
  | nonpositive => rw [trapezoid24_nonpositive h.1 h.2]; norm_num [term, Expr.real, q]
  | nonnegative =>
    rw [trapezoid24_nonnegative h.1 h.2]
    norm_num [term, Expr.real, q, div_eq_mul_inv]

end Feedback.Cube.New35.HeadTail
