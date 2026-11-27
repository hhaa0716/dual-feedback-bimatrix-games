import HostCost.HostControl
import Feedback.ApproximateRun

/-! Semantic simulation of the charged controller. A bank is related to
a rational run state, and each gate is queried on a represented row. The
reference oracle is only needed after both earlier gates fail. -/
namespace Feedback.HostRoundRefine
open HostControl ApproximateRun ApproximateCandidates ApproximateGates
variable {m n : ℕ} [NeZero m] [NeZero n]
variable {B X Y M A P : Type}

def weight : Bool → ℚ | false => p | true => r

theorem weight_unit (j : Bool) : 0 ≤ weight j ∧ weight j ≤ 1 := by
  cases j <;> norm_num [weight,p,r,s]

def solveQ (j : Bool) (g : Game m n) (x : Row m) :=
  ApproximateGateData.solveAt (weight j) g.R g.C x.1 g.hR g.hC x.2 (weight_unit j)

def pureColumn (g : Game m n) (x : Row m) : Fin n → ℚ :=
  AlgorithmExit.pureAt (pureMinimum p g.R g.C x.1)

def reply (k : Kernels B X Y M A P) (j : Bool) (x : X) : A :=
  (k.oracle (k.endpoint j x).value).value

/-- The relations may include invariants (positive denominator, simplex
conditions or width bounds) for each encoded operand. No behavior on
unrelated encodings is required. -/
structure Semantics (k : Kernels B X Y M A P) (g : Game m n) (c : Clock)
    (anchor : Row m) (bankRep : B → Bank m → Prop) (rowRep : X → Row m → Prop)
    (colRep : Y → (Fin n → ℚ) → Prop) (readPair : P → Pair m n) : Prop where
  center : ∀ h b, bankRep h b → rowRep (k.center h).value (ApproximateRun.center c anchor b)
  first : ∀ v x, rowRep v x →
    rowRep (k.feedback (reply k false v)).value (ApproximateRun.feedback g x) ∧
    colRep (k.column (reply k false v)) (solveQ false g x).y ∧
    (k.gate false (reply k false v)).value = decide ((solveQ false g x).upper ≤ p+δ)
  pureScan : ∀ v x, rowRep v x →
    colRep (k.pureScan v).value.1 (pureColumn g x) ∧ (k.pureScan v).value.2 =
      decide (score p g.R g.C x.1 (pureColumn g x) ≤ p)
  reference : ∀ v x, rowRep v x →
    colRep (k.column (reply k true v)) (solveQ true g x).y ∧
    (k.gate true (reply k true v)).value = decide ((solveQ true g x).upper ≤ b+δ)
  repair : ∀ v x w y, rowRep v x → colRep w y →
    readPair (k.repair v w).value = fixPair s g.R g.C x.1 y
  update : ∀ h b v x, bankRep h b → rowRep v x →
    bankRep (k.update h v).value (ApproximateRun.update c b x)

private theorem stage_output (g : Game m n) (x : Row m) :
    (stage g x).output =
      if (solveQ false g x).upper ≤ p+δ then some (fixPair s g.R g.C x.1 (solveQ false g x).y)
      else if score p g.R g.C (ApproximateRun.feedback g x).1 (pureColumn g (ApproximateRun.feedback g x)) ≤ p
        then some (fixPair s g.R g.C (ApproximateRun.feedback g x).1 (pureColumn g (ApproximateRun.feedback g x)))
      else if (solveQ true g (ApproximateRun.feedback g x)).upper ≤ b+δ then
        some (fixPair s g.R g.C (ApproximateRun.feedback g x).1 (solveQ true g (ApproximateRun.feedback g x)).y)
      else none := rfl

private theorem round_outcome (k : Kernels B X Y M A P) (hb : B) :
    let x := (k.center hb).value
    let a := reply k false x
    let q := (k.feedback a).value
    let scan := (k.pureScan q).value
    let a' := reply k true q
    (HostControl.round k hb).outcome =
      if (k.gate false a).value then .stop (k.repair x (k.column a)).value
      else if scan.2 then .stop (k.repair q scan.1).value
      else if (k.gate true a').value then .stop (k.repair q (k.column a')).value
      else .next (k.update hb q).value := by
  dsimp only [HostControl.round, reply]
  split_ifs <;> rfl

/-- The outcome of one executed host round either returns precisely the
reference output, or advances to a related state after a failed stage. -/
theorem round_refines (k : Kernels B X Y M A P) (g : Game m n) (c : Clock)
    (anchor : Row m) (bankRep : B → Bank m → Prop) (rowRep : X → Row m → Prop)
    (colRep : Y → (Fin n → ℚ) → Prop) (readPair : P → Pair m n)
    (h : Semantics k g c anchor bankRep rowRep colRep readPair)
    (hb : B) (b₀ : Bank m) (hr : bankRep hb b₀) :
    let x := ApproximateRun.center c anchor b₀
    match (HostControl.round k hb).outcome with
    | .stop o => (stage g x).output = some (readPair o)
    | .next h' => (stage g x).output = none ∧
        bankRep h' (ApproximateRun.update c b₀ (ApproximateRun.feedback g x)) := by
  let x := ApproximateRun.center c anchor b₀
  let xx := (k.center hb).value
  let q := ApproximateRun.feedback g x
  let qq := (k.feedback (reply k false xx)).value
  have hx : rowRep xx x := h.center hb b₀ hr
  obtain ⟨hq, hy, hf⟩ := h.first xx x hx
  change rowRep qq q at hq
  dsimp only
  rw [round_outcome]
  change (match (if (k.gate false (reply k false xx)).value then .stop (k.repair xx (k.column (reply k false xx))).value
    else if (k.pureScan qq).value.2 then .stop (k.repair qq (k.pureScan qq).value.1).value
    else if (k.gate true (reply k true qq)).value then .stop (k.repair qq (k.column (reply k true qq))).value
    else .next (k.update hb qq).value : Outcome B P) with
    | .stop o => (stage g x).output = some (readPair o)
    | .next h' => (stage g x).output = none ∧ bankRep h' (ApproximateRun.update c b₀ q))
  by_cases ha : (solveQ false g x).upper ≤ p+δ
  · have hflag : (k.gate false (reply k false xx)).value = true := hf.trans (decide_eq_true ha)
    simp only [hflag, if_true]
    rw [stage_output, if_pos ha, h.repair _ _ _ _ hx hy]
  · have hflag : (k.gate false (reply k false xx)).value = false := hf.trans (decide_eq_false ha)
    simp only [hflag, Bool.false_eq_true, if_false]
    obtain ⟨hc,hh⟩ := h.pureScan qq q hq
    by_cases hp : score p g.R g.C q.1 (pureColumn g q) ≤ p
    · have hpflag := hh.trans (decide_eq_true hp)
      simp only [hpflag, if_true]
      rw [stage_output, if_neg ha, if_pos hp, h.repair _ _ _ _ hq hc]
    · have hpflag := hh.trans (decide_eq_false hp)
      simp only [hpflag, Bool.false_eq_true, if_false]
      obtain ⟨hy',hh'⟩ := h.reference qq q hq
      by_cases hs : (solveQ true g q).upper ≤ b+δ
      · have hrf := hh'.trans (decide_eq_true hs)
        simp only [hrf, if_true]
        rw [stage_output, if_neg ha, if_neg hp, if_pos hs, h.repair _ _ _ _ hq hy']
      · have hrf := hh'.trans (decide_eq_false hs)
        simp only [hrf, Bool.false_eq_true, if_false]
        exact ⟨by rw [stage_output, if_neg ha, if_neg hp, if_neg hs], h.update _ _ _ _ hr hq⟩

theorem loop_refines (k : Kernels B X Y M A P) (g : Game m n) (c : Clock)
    (anchor : Row m) (bankRep : B → Bank m → Prop) (rowRep : X → Row m → Prop)
    (colRep : Y → (Fin n → ℚ) → Prop) (readPair : P → Pair m n)
    (h : Semantics k g c anchor bankRep rowRep colRep readPair)
    (fuel : ℕ) (hb : B) (b₀ : Bank m) (hr : bankRep hb b₀) :
    (HostControl.loop k fuel hb).result.map readPair = ApproximateRun.loop g c anchor fuel b₀ := by
  induction fuel generalizing hb b₀ with
  | zero => rfl
  | succ t ih =>
    let x := ApproximateRun.center c anchor b₀
    have H := round_refines k g c anchor bankRep rowRep colRep readPair h hb b₀ hr
    cases he : (HostControl.round k hb).outcome with
    | stop pair =>
      simp only [he] at H
      simp only [HostControl.loop, he, Option.map_some, ApproximateRun.loop, H]
    | next bank =>
      simp only [he] at H
      simp only [HostControl.loop, he, ApproximateRun.loop, H.1]
      exact ih bank _ H.2

end Feedback.HostRoundRefine
