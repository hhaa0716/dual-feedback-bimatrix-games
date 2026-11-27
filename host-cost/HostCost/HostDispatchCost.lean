import HostCost.HostControl

/-! A whole execution performs two initialization games, compares their
upper bounds in order, and visits at most one oriented filter. The functions
constructing the two filters are deliberately evaluated inside the branches. -/
namespace Feedback.HostControl
open ApproximateMeter Polynomial

variable {B X Y M A P Q : Type}

/-- Materializing the initial finite grid is part of the selected filter. -/
def filter (k : Kernels B X Y M A P) (fuel : ℕ) (init : Charged B) : Run P :=
  let z := loop k fuel init.value
  { z with ticks := init.ticks+z.ticks }

structure Totals where
  input : ℕ
  security : ℕ
  securityTest : ℕ
  init : ℕ
  finish : ℕ
  steps : Limits

def Totals.total (l : Totals) (fuel : ℕ) : ℕ :=
  l.input+2*l.security+2*l.securityTest+l.init+l.finish+4+fuel*(l.steps.round+1)

structure Driver (G L R P Q : Type) where
  input : Charged G
  rowSecurity : G → Charged L
  colSecurity : G → Charged R
  rowHigh : L → Charged Bool
  colHigh : R → Charged Bool
  rowFilter : G → L → Run P
  colFilter : G → R → Run Q
  finishLeft : Option P → Charged (Option P)
  finishRight : Option Q → Charged (Option P)
  cross : L → R → Charged P

inductive Direction | low | row | column deriving Repr, DecidableEq

structure Execution (P : Type) extends Run P where
  direction : Direction
  securityCalls : ℕ

private def attach (side : Direction) (z : Run Q) (final : Charged (Option P))
    (setup : ℕ) : Execution P :=
  { result := final.value, direction := side, securityCalls := 2
    visits := z.visits, references := z.references, pureScans := z.pureScans
    updates := z.updates, repairs := z.repairs, ticks := setup+z.ticks+final.ticks }

/-- The first high upper value has priority. Both security certificates are
computed once, including on the cheap path. -/
def solve {G L R : Type} (d : Driver G L R P Q) : Execution P :=
  let g := d.input
  let r := d.rowSecurity g.value
  let c := d.colSecurity g.value
  let hi := d.rowHigh r.value
  let t := g.ticks+r.ticks+c.ticks+hi.ticks+1
  if hi.value then
    let z := d.rowFilter g.value r.value
    attach .row z (d.finishLeft z.result) t
  else
    let hi := d.colHigh c.value
    let t := t+hi.ticks+1
    if hi.value then
      let z := d.colFilter g.value c.value
      attach .column z (d.finishRight z.result) t
    else
      let p := d.cross r.value c.value
      ⟨⟨some p.value,0,0,0,0,0,t+p.ticks⟩,.low,2⟩

def Run.Within (z : Run P) (fuel : ℕ) (l : Totals) : Prop :=
  z.visits ≤ fuel ∧ z.pureScans ≤ z.visits ∧ z.references ≤ z.pureScans ∧
  z.repairs ≤ 1 ∧ z.repairs+z.updates=z.visits ∧
  z.ticks ≤ l.init+1+z.visits*(l.steps.round+1)

theorem filter_within (k : Kernels B X Y M A P) (fuel : ℕ) (init : Charged B)
    (l : Totals) (v : Valid B X Y M A P) (h : LocalBounds k v l.steps)
    (hinit : v.bank init.value) (ht : init.ticks ≤ l.init) :
    (filter k fuel init).Within fuel l := by
  obtain ⟨_,hv,hp,hr,hrep,hu,hw⟩ := loop_bounds k v l.steps h fuel init.value hinit
  exact ⟨hv,hp,hr,hrep,hu,by dsimp [filter]; omega⟩

/-- Each bound is on a kernel evaluated on the very input and initialized
certificates of this driver. Unreachable orientations need no filter bound. -/
structure DriverBounds {G L R : Type} (d : Driver G L R P Q) (fuel : ℕ)
    (l : Totals) : Prop where
  input : d.input.ticks ≤ l.input
  rowSecurity : (d.rowSecurity d.input.value).ticks ≤ l.security
  colSecurity : (d.colSecurity d.input.value).ticks ≤ l.security
  rowHigh : (d.rowHigh (d.rowSecurity d.input.value).value).ticks ≤ l.securityTest
  colHigh : (d.colHigh (d.colSecurity d.input.value).value).ticks ≤ l.securityTest
  rowFilter : (d.rowHigh (d.rowSecurity d.input.value).value).value = true →
    (d.rowFilter d.input.value (d.rowSecurity d.input.value).value).Within fuel l
  colFilter : (d.rowHigh (d.rowSecurity d.input.value).value).value = false →
    (d.colHigh (d.colSecurity d.input.value).value).value = true →
    (d.colFilter d.input.value (d.colSecurity d.input.value).value).Within fuel l
  finishLeft : (d.finishLeft
    (d.rowFilter d.input.value (d.rowSecurity d.input.value).value).result).ticks ≤ l.finish
  finishRight : (d.finishRight
    (d.colFilter d.input.value (d.colSecurity d.input.value).value).result).ticks ≤ l.finish
  cross : (d.cross (d.rowSecurity d.input.value).value (d.colSecurity d.input.value).value).ticks
    ≤ l.finish

def Execution.Within (z : Execution P) (fuel : ℕ) (l : Totals) : Prop :=
  z.securityCalls = 2 ∧ z.visits ≤ fuel ∧ z.pureScans ≤ z.visits ∧
  z.references ≤ z.pureScans ∧ z.repairs ≤ 1 ∧ z.repairs+z.updates=z.visits ∧
  z.ticks ≤ l.total fuel

theorem solve_within {G L R : Type} (d : Driver G L R P Q) (fuel : ℕ)
    (l : Totals) (h : DriverBounds d fuel l) : (solve d).Within fuel l := by
  have hg := h.input
  have h₁ := h.rowSecurity
  have h₂ := h.colSecurity
  have h₃ := h.rowHigh
  have h₄ := h.colHigh
  unfold solve
  dsimp only
  split
  · rename_i g₁
    let z := d.rowFilter d.input.value (d.rowSecurity d.input.value).value
    obtain ⟨hv,hp,hr,hrep,hu,ht⟩ := h.rowFilter g₁
    have hf := h.finishLeft
    have hm := Nat.mul_le_mul_right (l.steps.round+1) hv
    exact ⟨rfl,hv,hp,hr,hrep,hu, by dsimp [attach]; unfold Totals.total; omega⟩
  · rename_i g₁
    split
    · rename_i g₂
      let z := d.colFilter d.input.value (d.colSecurity d.input.value).value
      obtain ⟨hv,hp,hr,hrep,hu,ht⟩ := h.colFilter (Bool.eq_false_iff.mpr g₁) g₂
      have hf := h.finishRight
      have hm := Nat.mul_le_mul_right (l.steps.round+1) hv
      exact ⟨rfl,hv,hp,hr,hrep,hu, by dsimp [attach]; unfold Totals.total; omega⟩
    · have hf := h.cross
      exact ⟨rfl,Nat.zero_le _,le_rfl,le_rfl,Nat.zero_le _,rfl,by dsimp; unfold Totals.total; omega⟩

/-- Published precision fixes the fuel. Each component polynomial is a
function of the common explicit input bit length, including both dimensions. -/
structure PolynomialLimits where
  input : ℕ[X]
  security : ℕ[X]
  securityTest : ℕ[X]
  init : ℕ[X]
  finish : ℕ[X]
  center : ℕ[X]
  endpoint : ℕ[X]
  oracle : ℕ[X]
  feedback : ℕ[X]
  gate : ℕ[X]
  pureScan : ℕ[X]
  repair : ℕ[X]
  update : ℕ[X]

noncomputable def PolynomialLimits.atLength (p : PolynomialLimits) (L : ℕ) : Totals :=
  ⟨p.input.eval L,p.security.eval L,p.securityTest.eval L,p.init.eval L,p.finish.eval L,
    ⟨p.center.eval L,p.endpoint.eval L,p.oracle.eval L,p.feedback.eval L,
      p.gate.eval L,p.pureScan.eval L,p.repair.eval L,p.update.eval L⟩⟩

noncomputable def PolynomialLimits.combined (p : PolynomialLimits) (fuel : ℕ) : ℕ[X] :=
  p.input+2*p.security+2*p.securityTest+p.init+p.finish+4+
  C fuel*(p.center+2*(p.endpoint+p.oracle+p.gate)+p.feedback+p.pureScan+p.repair+p.update+3+1)

theorem PolynomialLimits.combined_eval (p : PolynomialLimits) (fuel L : ℕ) :
    (p.combined fuel).eval L = (p.atLength L).total fuel := by
  simp [PolynomialLimits.combined,PolynomialLimits.atLength,Totals.total,Limits.round]

theorem solve_polynomial {G L R : Type} (d : Driver G L R P Q) (fuel N : ℕ)
    (p : PolynomialLimits) (h : DriverBounds d fuel (p.atLength N)) :
    (solve d).ticks ≤ (p.combined fuel).eval N := by
  rw [PolynomialLimits.combined_eval]
  exact (solve_within d fuel _ h).2.2.2.2.2.2

end Feedback.HostControl

