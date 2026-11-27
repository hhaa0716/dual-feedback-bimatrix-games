import Feedback.RationalRun
import Feedback.EndpointEncoding

/-! Use a particular rational primal/dual oracle at every rational input.
The total real selector is needed by the analytic trajectory. On an embedded
rational query its complete output is exactly the designated oracle return. -/
noncomputable section
open scoped BigOperators
namespace Feedback.OracleLift
open RationalStage RationalGateOutput WeightedTest

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
abbrev Mat (ι κ : Type*) := ι → κ → ℚ
abbrev Solve (ι κ : Type*) [Fintype ι] [Fintype κ] :=
    (M : Mat ι κ) → Saddle M

abbrev column (M : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) := EndpointEncoding.baseQ M u

abbrev maxColumn (C : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) := EndpointEncoding.maxBaseQ C u

def gapColumn (C : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) (j : Fin n) :=
  maxColumn C u - column C u j

abbrev raw (p : ℚ) (R C : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) :=
  EndpointEncoding.rawMatrix p R C u

omit [Nonempty (Fin m)] in
theorem best_raw (C : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) :
    ∃ j, maxColumn C u = column C u j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (column C u) Finset.univ_nonempty
  exact ⟨j,le_antisymm (Finset.sup'_le _ _ hj) (Finset.le_sup' _ (Finset.mem_univ _))⟩

omit [Nonempty (Fin m)] [Nonempty (Fin n)] in
theorem column_cast (M : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) (j : Fin n) :
    (column M u j : ℝ) = base (castMatrix M) (lit u) j := by
  simp [column, EndpointEncoding.baseQ, base, castMatrix, lit, rowPay]

omit [Nonempty (Fin m)] in
theorem gapColumn_cast (C : Mat (Fin m) (Fin n)) (u : Fin m → ℚ) (j : Fin n) :
    ((EndpointEncoding.maxBaseQ C u - EndpointEncoding.baseQ C u j : ℚ) : ℝ) = gap (castMatrix C) (lit u) j := by
  have H : (maxColumn C u : ℝ) = top (base (castMatrix C) (lit u)) := by
    obtain ⟨i,hi⟩ := best_raw C u
    obtain ⟨k,hk⟩ := top_attained (base (castMatrix C) (lit u))
    apply le_antisymm
    · rw [hi,column_cast]
      exact le_top _ _
    · rw [hk, ← column_cast]
      exact_mod_cast (Finset.le_sup' (column C u) (Finset.mem_univ k))
  change (↑(maxColumn C u - column C u j) : ℝ) = _
  simp only [Rat.cast_sub, H, column_cast, gap]

variable (R C : Mat (Fin m) (Fin n)) (O : Solve (Fin m ⊕ Fin m) (Fin n))

/-- Embed the paired exact solution at a rational query without changing any
strategy coordinate. The same value, column, and dual appear on both sides. -/
def atInput (p : ℚ) (u : Fin m → ℚ) :
    EndpointSaddle p (castMatrix R) (base (castMatrix R) (lit u)) (gap (castMatrix C) (lit u)) :=
  let z := (O (raw p R C u)).toEndpoint
  { π := z.π, y := z.y, y_mix := z.y_mix, value := z.value
    primal := fun k => by
      have hb : (fun j => (column R u j : ℝ)) = base (castMatrix R) (lit u) :=
        funext (column_cast R u)
      have hg : (fun j => ((maxColumn C u - column C u j : ℚ) : ℝ)) = gap (castMatrix C) (lit u) :=
        funext (gapColumn_cast C u)
      rw [←hb,←hg]
      exact z.primal k
    dual := fun j => by simpa only [column_cast,gapColumn_cast,castMatrix] using z.dual j }

structure Input (p : ℝ) (x : Fin m → ℝ) where
  weight : ℚ
  row : Fin m → ℚ
  cast_weight : (weight : ℝ) = p
  cast_row : lit row = x

instance (p : ℝ) (x : Fin m → ℝ) : Subsingleton (Input p x) where
  allEq a b := by
    obtain ⟨p₁,u₁,h₁,hx₁⟩ := a
    obtain ⟨p₂,u₂,h₂,hx₂⟩ := b
    have e : p₁=p₂ := Rat.cast_injective (α:=ℝ) (h₁.trans h₂.symm)
    have eu : u₁=u₂ := funext fun i => Rat.cast_injective (α:=ℝ) (congrFun (hx₁.trans hx₂.symm) i)
    subst p₂ u₂
    rfl

def fromInput {p : ℝ} {x : Fin m → ℝ} (r : Input p x) :
    EndpointSaddle p (castMatrix R) (base (castMatrix R) x) (gap (castMatrix C) x) := by
  obtain ⟨v,u,rfl,rfl⟩ := r
  exact atInput R C O v u

def selector : FilterAlgorithm.Selector (castMatrix R) (castMatrix C) := by
  classical
  intro p x
  exact if h : Nonempty (Input p x) then fromInput R C O (Classical.choice h)
    else Classical.choice (endpoint_saddle_exists _ _ _ _)

theorem selector_apply (p : ℚ) (u : Fin m → ℚ) :
    selector R C O (p:ℝ) (lit u) = atInput R C O p u := by
  classical
  let r : Input (p:ℝ) (lit u) := ⟨p,u,rfl,rfl⟩
  have h : Nonempty (Input (p:ℝ) (lit u)) := ⟨r⟩
  rw [selector,dif_pos h,Subsingleton.elim (Classical.choice h) r]
  rfl

theorem selector_feedback (p : ℚ) (u : Fin m → ℚ) :
    feedbackRow p (selector R C O p (lit u)).π = lit (feedback (O (raw p R C u))) := by
  rw [selector_apply]
  funext i
  exact (feedback_cast (O (raw p R C u)) i).symm

theorem selector_y (p : ℚ) (u : Fin m → ℚ) :
    (selector R C O p (lit u)).y = lit (O (raw p R C u)).y := by rw [selector_apply]; rfl

theorem selector_value (p : ℚ) (u : Fin m → ℚ) :
    (selector R C O p (lit u)).value = ((O (raw p R C u)).v:ℝ) := by rw [selector_apply]; rfl

end Feedback.OracleLift




