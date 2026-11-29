import Feedback35.Cube.FiniteGains
import Feedback35.Cube.GainExpr

namespace Feedback.Cube.New35

private abbrev zVar : Expr (Fin 3) := .var 0
private abbrev uVar : Expr (Fin 3) := .var 1
private abbrev vVar : Expr (Fin 3) := .var 2

/-- An unsuccessful enclosure cannot certify a saving. -/
def enoughSaving (env : Fin 3 → Interval) (base limit : ℤ) (e : Expr (Fin 3)) : Bool :=
  match Expr.enclose env e with
  | none => false
  | some a => decide (base - a.lo ≤ limit)

theorem enoughSaving_sound {env : Fin 3 → Interval} {ρ : Fin 3 → ℝ}
    (hρ : ∀ j, (env j).Contains (ρ j)) {base limit : ℤ} {e : Expr (Fin 3)}
    (h : enoughSaving env base limit e = true) :
    Interval.value base - Interval.value limit ≤ e.real ρ := by
  unfold enoughSaving at h
  cases he : Expr.enclose env e with
  | none => simp [he] at h
  | some a =>
    simp only [he, decide_eq_true_eq] at h
    have hm := Interval.value_mono h
    have hva : Interval.value (base - a.lo) = Interval.value base - Interval.value a.lo := by
      simp [sub_eq_add_neg]
    rw [hva] at hm
    linarith [(Expr.enclose_sound hρ he).1]

/-- Real-box saving stage after the basic value enclosure (direct or centered).
Short-circuiting the three alternatives avoids computing gains for easy boxes. -/
def checkSaving (env : Fin 3 → Interval) (ev : Expr (Fin 3)) (base limit : ℤ) : Bool :=
  if base ≤ limit then true else
  if enoughSaving env base limit (Gain.fallbackE zVar uVar vVar) then true else
  match Expr.enclose env (Gain.varianceCapE uVar) with
  | none => false
  | some cap => decide (∀ i : Fin 6, binStartInt i ≤ cap.hi →
      enoughSaving env base limit (Gain.binGainE zVar uVar vVar ev i) = true)

theorem checkSaving_sound {env : Fin 3 → Interval} {ρ : Fin 3 → ℝ}
    (hρ : ∀ j, (env j).Contains (ρ j)) (hu : 0 ≤ ρ 1)
    {ev : Expr (Fin 3)} (hev : headVariance (ρ 0) (ρ 1) (ρ 2) ≤ ev.real ρ)
    {base limit : ℤ} (hb : baseValue (ρ 0) (ρ 1) (ρ 2) ≤ Interval.value base)
    (ok : checkSaving env ev base limit = true) :
    finalObjective (ρ 0) (ρ 1) (ρ 2) ≤ Interval.value limit := by
  unfold checkSaving at ok
  split at ok
  next h => exact (finalObjective_le_base hu).trans (hb.trans (Interval.value_mono h))
  next =>
    split at ok
    next h =>
      have hh := enoughSaving_sound hρ h
      rw [Gain.fallbackE_real] at hh
      change Interval.value base - Interval.value limit ≤ fallbackGain (ρ 0) (ρ 1) (ρ 2) at hh
      linarith [finalObjective_le_fallback (ρ 0) (ρ 1) (ρ 2)]
    next =>
      cases hc : Expr.enclose env (Gain.varianceCapE uVar) with
      | none => simp [hc] at ok
      | some a =>
        simp only [hc, decide_eq_true_eq] at ok
        have hup := (Expr.enclose_sound hρ hc).2
        rw [Gain.varianceCapE_real] at hup
        have lower : Interval.value base - Interval.value limit ≤ binnedGain (ρ 0) (ρ 1) (ρ 2) := by
          apply Finset.le_inf'
          intro i hi
          have hi' : binStart i.val ≤ varianceCap (ρ 1) := (Finset.mem_filter.mp hi).2
          have map := enoughSaving_sound hρ (ok i (binStartInt_le_cap hup hi'))
          exact map.trans (Gain.binGainE_le ρ zVar uVar vVar ev i hev)
        linarith [finalObjective_le_binned (ρ 0) (ρ 1) (ρ 2)]

end Feedback.Cube.New35
