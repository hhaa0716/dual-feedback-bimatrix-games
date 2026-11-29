import Feedback.Cube.Expr
import Feedback35.Cube.Objective

/-! Expression instantiations of the gate, the two potentials, the variance
branches and the affine moment corrections in the final certificate. -/
namespace Feedback.Cube.New35.Elementary

open Expr (real)

private abbrev q (a : ℤ) (b : ℤ := 1) : Expr ι := Expr.const a b
local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixl:70 " /ₑ " => Expr.div

def gateE (z : Expr ι) : Expr ι :=
  Expr.minimum (q 43 25) (q 1 +ₑ q 47 50 *ₑ (z -ₑ q 7 8).positive -ₑ q 6 25 *ₑ (z -ₑ q 53 50).positive)

@[simp] theorem gateE_real (env : ι → ℝ) (z : Expr ι) :
    real env (gateE z) = gate (real env z) := by
  norm_num [gateE, gate, Expr.real, q, posPart]

def headPotentialE (z v : Expr ι) : Expr ι :=
  q (-264417) 5000000 *ₑ (z -ₑ v) +ₑ q 17571 5000000 +ₑ q 4839 2000000 *ₑ (z -ₑ q 1) +ₑ
  q 60181 2500000 *ₑ (z -ₑ q 1).positive +ₑ q 75913 5000000 *ₑ (z -ₑ q 5 4).positive +ₑ
  q 69119 10000000 *ₑ (v -ₑ q 1).positive -ₑ q 227587 10000000 *ₑ (v -ₑ q 5 4).positive +ₑ
  q 3991 5000000 *ₑ (v -ₑ q 3 2).positive -ₑ q 1 25 *ₑ (v -ₑ z).positive -ₑ
  q 10573 5000000 *ₑ Expr.minimum (q 1) (q 4 *ₑ (v -ₑ z).positive)

@[simp] theorem headPotentialE_real (env : ι → ℝ) (z v : Expr ι) :
    real env (headPotentialE z v) = headPotential (real env z) (real env v) := by
  norm_num [headPotentialE, headPotential, Expr.real, q, posPart]

def hingeE (v t : Expr ι) : Expr ι :=
  (v -ₑ t +ₑ q 1 4).positive.square -ₑ (v -ₑ t -ₑ q 1 4).positive.square

@[simp] theorem hingeE_real (env : ι → ℝ) (v t : Expr ι) :
    real env (hingeE v t) = hingeDifference (real env v) (real env t) := by
  norm_num [hingeE, hingeDifference, Expr.real, q, posPart]

def tailPotentialE (v : Expr ι) : Expr ι :=
  q 30251 2000000 +ₑ q 81177 5000000 *ₑ (v -ₑ q 1) -ₑ q 116521 10000000 *ₑ hingeE v (q 1) -ₑ
  q 2913 1000000 *ₑ hingeE v (q 5 4) -ₑ q 39061 2500000 *ₑ hingeE v (q 3 2)

@[simp] theorem tailPotentialE_real (env : ι → ℝ) (v : Expr ι) :
    real env (tailPotentialE v) = tailPotential (real env v) := by
  norm_num [tailPotentialE, tailPotential, Expr.real, q]

def headMultiplierE (z v : Expr ι) : Expr ι :=
  let f := gateE z
  f /ₑ q 8 +ₑ
    (q 3 *ₑ (v +ₑ f *ₑ z) +ₑ (v +ₑ f *ₑ z -ₑ q 2 *ₑ f).positive +ₑ q 4 *ₑ (v -ₑ f *ₑ z).positive) /ₑ q 32 -ₑ
    (v -ₑ z).positive /ₑ q 8 -ₑ f *ₑ z /ₑ q 5 +ₑ
    f /ₑ q 128 *ₑ Expr.minimum (q 1) (q 8 *ₑ (z -ₑ q 7 8).positive) *ₑ
       (q 1 +ₑ Expr.minimum (q 1) (q 4 *ₑ (v -ₑ z).positive)) +ₑ headPotentialE z v

@[simp] theorem headMultiplierE_real (env : ι → ℝ) (z v : Expr ι) :
    real env (headMultiplierE z v) = headMultiplier (real env z) (real env v) := by
  norm_num [headMultiplierE, headMultiplier, Expr.real, q, posPart]

def tailMultiplierE (v : Expr ι) : Expr ι := q 1 8 -ₑ v /ₑ q 80 +ₑ tailPotentialE v

@[simp] theorem tailMultiplierE_real (env : ι → ℝ) (v : Expr ι) :
    real env (tailMultiplierE v) = tailMultiplier (real env v) := by
  norm_num [tailMultiplierE, tailMultiplier, Expr.real, q]

def generalVarianceE (z : Expr ι) : Expr ι :=
  q 5 1536 *ₑ gateE z *ₑ (q 1 -ₑ Expr.minimum (q 1 2) (q 4 *ₑ (z -ₑ q 3 4).positive)).square

@[simp] theorem generalVarianceE_real (env : ι → ℝ) (z : Expr ι) :
    real env (generalVarianceE z) = generalVariance (real env z) := by
  norm_num [generalVarianceE, generalVariance, Expr.real, q, posPart]

def smallVarianceE (u v : Expr ι) : Expr ι :=
  let t := ((u +ₑ v) /ₑ q 2 -ₑ q 1 4).positive
  q 5 162 *ₑ (t.square *ₑ t)

@[simp] theorem smallVarianceE_real (env : ι → ℝ) (u v : Expr ι) :
    real env (smallVarianceE u v) = smallVariance (real env u) (real env v) := by
  norm_num [smallVarianceE, smallVariance, Expr.real, q, posPart, pow_succ]

/-- Assemble the base with a supplied head-and-tail expression and variance
expression. This permits branch-specific variance upper bounds. -/
def baseE (z u v headTail ev : Expr ι) : Expr ι :=
  let f := gateE z
  let a := q 287793251559 96782487180800
  let b := q 135415157559 75611318110000
  headTail -ₑ headMultiplierE z v *ₑ (u -ₑ z) -ₑ tailMultiplierE v *ₑ (z -ₑ v) +ₑ
    ev /ₑ (q 1 -ₑ q 5 *ₑ b) +ₑ a *ₑ (f *ₑ u +ₑ v) /ₑ q 2 +ₑ b *ₑ (f *ₑ u.square +ₑ v.square) /ₑ q 2

theorem baseE_real (env : ι → ℝ) (z u v headTail ev : Expr ι)
    (hh : real env headTail = headAndTail (real env z) (real env u) (real env v)) :
    real env (baseE z u v headTail ev) = baseWithVariance (real env z) (real env u) (real env v) (real env ev) := by
  norm_num [baseE, baseWithVariance, Expr.real, q, lossA, lossB, hh]

end Feedback.Cube.New35.Elementary

