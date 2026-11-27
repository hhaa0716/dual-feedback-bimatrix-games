import Feedback.Cube.ElementaryExpr


/-! Positive common-weight savings on 32 panels and variance-stratified gains.
The supplied variance may be the exact one or any upper bound, in which case
the computed saving is conservative. -/
namespace Feedback.Cube.Gain
open Expr (real)
open Elementary (gateE)

private abbrev q (a : ℤ) (b : ℤ := 1) : Expr ι := .const a b
local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixl:70 " /ₑ " => Expr.div

structure PanelE (ι : Type) where
  lowerA : Expr ι
  upperA : Expr ι
  lowerD : Expr ι
  upperD : Expr ι

noncomputable def PanelE.eval (env : ι → ℝ) (p : PanelE ι) : Panel :=
  ⟨real env p.lowerA, real env p.upperA, real env p.lowerD, real env p.upperD⟩

def panelE (z u v : Expr ι) (j : Fin 32) : PanelE ι :=
  let peak := q 3 4 *ₑ gateE z
  let span := peak *ₑ u
  let start := q 3 8 *ₑ (v -ₑ gateE z *ₑ u)
  let l := q (j.val : ℤ) 32
  let r := q ((j.val : ℤ)+1) 32
  ⟨Expr.maximum (q 0) (Expr.maximum (l *ₑ span /ₑ q 4) (peak -ₑ q 4 *ₑ (q 1 -ₑ l) *ₑ span)),
   Expr.minimum peak (Expr.minimum (q 4 *ₑ r *ₑ span) (peak -ₑ (q 1 -ₑ r) *ₑ span /ₑ q 4)),
   (start +ₑ l *ₑ span).positive, (start +ₑ r *ₑ span).positive⟩

@[simp] theorem panelE_eval (env : ι → ℝ) (z u v : Expr ι) (j : Fin 32) :
    (panelE z u v j).eval env = panel (real env z) (real env u) (real env v) j := by
  norm_num [PanelE.eval, panelE, panel, Expr.real, q, posPart]

def restrictE (z radius : Expr ι) (j : Fin 32) (p : PanelE ι) : PanelE ι :=
  let peak := q 3 4 *ₑ gateE z
  {p with lowerA := Expr.maximum p.lowerA (peak *ₑ q (j.val : ℤ) 32 -ₑ radius),
          upperA := Expr.minimum p.upperA (peak *ₑ q ((j.val : ℤ)+1) 32 +ₑ radius)}

@[simp] theorem restrictE_eval (env : ι → ℝ) (z radius : Expr ι) (j : Fin 32) (p : PanelE ι) :
    (restrictE z radius j p).eval env = restrictPanel (real env z) (real env radius) j (p.eval env) := by
  norm_num [PanelE.eval, restrictE, restrictPanel, Expr.real, q]

private def totalE : (n : ℕ) → (Fin n → Expr ι) → Expr ι
  | 0, _ => q 0
  | n+1, f => f 0 +ₑ totalE n (fun i => f i.succ)

private theorem totalE_real (env : ι → ℝ) (n : ℕ) (f : Fin n → Expr ι) :
    real env (totalE n f) = ∑ i, real env (f i) := by
  induction n with
  | zero => simp [totalE, q, Expr.real]
  | succ n ih => rw [Fin.sum_univ_succ, totalE, Expr.real, ih]

private def erow (p : PanelE ι) := (p.lowerA -ₑ p.upperD).positive
private def ecol (p : PanelE ι) := (p.lowerD -ₑ p.upperA).positive

private def normalE (p : Fin 32 → PanelE ι) : Expr ι :=
  totalE 32 fun j => Expr.maximum (erow (p j)) (ecol (p j))

private def lowE (p : Fin 32 → PanelE ι) : Expr ι :=
  totalE 32 fun j => Expr.minimum (q 3 4 *ₑ (p j).lowerD) (q 5 4 *ₑ erow (p j))

private def highE (p : Fin 32 → PanelE ι) : Expr ι :=
  totalE 32 fun j => Expr.minimum (q 3 4 *ₑ (p j).lowerA) (q 5 4 *ₑ ecol (p j))

@[local simp] private theorem normalE_real (env : ι → ℝ) (p : Fin 32 → PanelE ι) :
    real env (normalE p) = sumNormal (fun j => (p j).eval env) := by
  simp [normalE, sumNormal, totalE_real, erow, ecol, Expr.real, Panel.excessRow,
    Panel.excessCol, PanelE.eval, posPart]

@[local simp] private theorem lowE_real (env : ι → ℝ) (p : Fin 32 → PanelE ι) :
    real env (lowE p) = sumLow (fun j => (p j).eval env) := by
  norm_num [lowE, sumLow, totalE_real, erow, Expr.real, q, Panel.excessRow, PanelE.eval, posPart]

@[local simp] private theorem highE_real (env : ι → ℝ) (p : Fin 32 → PanelE ι) :
    real env (highE p) = sumHigh (fun j => (p j).eval env) := by
  norm_num [highE, sumHigh, totalE_real, ecol, Expr.real, q, Panel.excessCol, PanelE.eval, posPart]

private abbrev κ : Expr ι := q 1122079 1123564
private abbrev loss : Expr ι := q 158812 801485

def fallbackE (z u v : Expr ι) : Expr ι :=
  let p := panelE z u v
  u /ₑ q 48 *ₑ ((q 1 -ₑ κ) *ₑ normalE p +ₑ κ *ₑ loss *ₑ Expr.minimum (lowE p) (highE p))

@[simp] theorem fallbackE_real (env : ι → ℝ) (z u v : Expr ι) :
    real env (fallbackE z u v) = fallbackGain (real env z) (real env u) (real env v) := by
  norm_num [fallbackE, fallbackGain, Expr.real, q, κ, loss, weightFactor, lossFactor]

def varianceCapE (u : Expr ι) : Expr ι := q 2 3 *ₑ (u -ₑ q 1 4).positive *ₑ (q 4 -ₑ u).positive

@[simp] theorem varianceCapE_real (env : ι → ℝ) (u : Expr ι) :
    real env (varianceCapE u) = varianceCap (real env u) := by
  norm_num [varianceCapE, varianceCap, Expr.real, q, posPart]

def binStartE : ℕ → Expr ι
  | 0 => q 0
  | 1 => q 1 256
  | 2 => q 1 128
  | 3 => q 1 64
  | 4 => q 1 32
  | _ => q 1 16

@[simp] theorem binStartE_real (env : ι → ℝ) (i : ℕ) :
    real env (binStartE i) = binStart i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => norm_num [binStartE, binStart, Expr.real, q]
  | n+5 =>
    change ((1 : ℤ) : ℝ) / (16 : ℤ) = (1 : ℝ) / 16
    norm_num

def binEndE (u : Expr ι) (i : Fin 6) : Expr ι :=
  if i.val = 5 then varianceCapE u else Expr.minimum (varianceCapE u) (binStartE (i.val+1))

@[simp] theorem binEndE_real (env : ι → ℝ) (u : Expr ι) (i : Fin 6) :
    real env (binEndE u i) = binEnd (real env u) i := by
  unfold binEndE binEnd
  split <;> simp [Expr.real]

def signedMassE (z u v : Expr ι) : Expr ι :=
  let f := gateE z
  let start := q 3 8 *ₑ (v -ₑ f *ₑ u)
  let span := q 3 4 *ₑ f *ₑ u
  let m := q 4 9 *ₑ ((start +ₑ span).square -ₑ start.positive.square) /ₑ f -ₑ f *ₑ u /ₑ q 4
  Expr.maximum m m.neg

@[simp] theorem signedMassE_real (env : ι → ℝ) (z u v : Expr ι) :
    real env (signedMassE z u v) = signedPanelMass (real env z) (real env u) (real env v) := by
  norm_num [signedMassE, signedPanelMass, Expr.real, q, posPart, abs_eq_max_neg]

private abbrev β : Expr ι := q 121780097246511 75554089269100000

private def creditE (z ev : Expr ι) (i : Fin 6) : Expr ι :=
  let curv := q 3 4 *ₑ gateE z *ₑ (q 1 5 -ₑ β)
  let old := ev /ₑ (q 1 -ₑ q 5 *ₑ β)
  ((curv *ₑ binStartE i.val).sqrt -ₑ old.sqrt).positive.square

private def binRestE (z u v : Expr ι) (i : Fin 6) : Expr ι :=
  let f := gateE z
  let e := binEndE u i
  let radius := q 9 8 *ₑ f /ₑ u *ₑ (e /ₑ q 6).sqrt
  let p := fun j => restrictE z radius j (panelE z u v j)
  let signedLo := (signedMassE z u v -ₑ f *ₑ (e /ₑ q 32).sqrt).positive
  (q 1 -ₑ κ) *ₑ Expr.maximum (u /ₑ q 48 *ₑ normalE p) signedLo +ₑ
    κ *ₑ loss *ₑ (u /ₑ q 48) *ₑ Expr.minimum (lowE p) (highE p)

def binGainE (z u v ev : Expr ι) (i : Fin 6) : Expr ι :=
  binRestE z u v i +ₑ creditE z ev i

theorem binGainE_real (env : ι → ℝ) (z u v ev : Expr ι) (i : Fin 6)
    (he : real env ev = headVariance (real env z) (real env u) (real env v)) :
    real env (binGainE z u v ev i) = binGain (real env z) (real env u) (real env v) i := by
  norm_num [binGainE, binRestE, creditE, binGain, Expr.real, q, κ, loss, β, he,
    weightFactor, lossFactor, ErrorLedger.B, posPart]

theorem binGainE_le (env : ι → ℝ) (z u v ev : Expr ι) (i : Fin 6)
    (he : headVariance (real env z) (real env u) (real env v) ≤ real env ev) :
    real env (binGainE z u v ev i) ≤ binGain (real env z) (real env u) (real env v) i := by
  let t := headVariance (real env z) (real env u) (real env v)
  have hs : Real.sqrt (t/(1-5*ErrorLedger.B .long)) ≤ Real.sqrt (real env ev/(1-5*ErrorLedger.B .long)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he variance_denominator_pos.le)
  let c := Real.sqrt ((3/4*gate (real env z)*(1/5-ErrorLedger.B .long))*binStart i.val)
  have hc := max_le_max_left (0:ℝ) (sub_le_sub_left hs c)
  have hsq := pow_le_pow_left₀ (le_max_left (0:ℝ) _) hc 2
  unfold t c at hsq
  norm_num [binGainE, binRestE, creditE, binGain, Expr.real, q, κ, loss, β,
    weightFactor, lossFactor, ErrorLedger.B, posPart] at hsq ⊢
  linarith only [hsq]

end Feedback.Cube.Gain





