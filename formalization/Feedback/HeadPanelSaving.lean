import Feedback.HeadPanels

/-! Lower bounds for each sign of a single separating weight on any head panel. -/
noncomputable section
namespace Feedback.Head
open Set MeasureTheory

def panelE (f u v l h e : ℝ) : ℝ := max (panelAlo f u l e - panelD f u v h) 0
def panelQ (f u v l h e : ℝ) : ℝ := max (panelD f u v l - panelAhi f u h e) 0
def panelN (f u v l h e : ℝ) : ℝ := max (panelE f u v l h e) (panelQ f u v l h e)
def panelLeft (f u v l h e : ℝ) : ℝ :=
  min (3*panelD f u v l/4) (5*panelE f u v l h e/4)
def panelRight (f u v l h e : ℝ) : ℝ :=
  min (3*panelAlo f u l e/4) (5*panelQ f u v l h e/4)

/-- For any genuine two coefficient enclosures, these are simultaneously valid
bounds on the absolute and the two one-sided improvements at this point. -/
theorem panel_costs_of_enclosures {a t f u v l h e : ℝ}
    (ha : a ∈ Icc (panelAlo f u l e) (panelAhi f u h e))
    (ht : max t 0 ∈ Icc (panelD f u v l) (panelD f u v h)) :
    panelN f u v l h e ≤ |max a 0-max t 0| ∧
    panelLeft f u v l h e ≤ Support.gainLeft a t ∧
    panelRight f u v l h e ≤ Support.gainRight a t := by
  have hA0 : 0 ≤ panelAlo f u l e :=
    ((le_max_left 0 _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hA : 0 ≤ a := hA0.trans ha.1
  have he : panelE f u v l h e ≤ max (a-max t 0) 0 :=
    max_le_max_right _ (sub_le_sub ha.1 ht.2)
  have hq : panelQ f u v l h e ≤ max (max t 0-a) 0 :=
    max_le_max_right _ (sub_le_sub ht.1 ha.2)
  have heabs : max (a-max t 0) 0 ≤ |a-max t 0| :=
    max_le (le_abs_self _) (abs_nonneg _)
  have hqabs : max (max t 0-a) 0 ≤ |a-max t 0| := by
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  simp only [Support.gainRight, Support.gainLeft, max_eq_left hA]
  refine ⟨max_le (he.trans heabs) (hq.trans hqabs), ?_, ?_⟩
  · exact min_le_min (by linarith only [ht.1]) (by linarith only [he])
  · exact min_le_min (by linarith only [ha.1]) (by linarith only [hq])

/-- The three panel costs bound the actual costs of the affine and cumulative
coefficients on the same head and the same variance bin. -/
theorem panel_costs {c : ℝ → ℝ} {f u v l h x e : ℝ}
    (hf : 0 < f) (hu : 0 < u) (hx : x ∈ Icc 0 (2/3))
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ y ∈ Icc 0 (2/3), c y ∈ Icc (1/4) 4)
    (hm : (∫ y in (0:ℝ)..(2/3), c y) = 2/3*u)
    (he : (∫ y in (0:ℝ)..(2/3), (c y-u)^2) ≤ e)
    (hp : headT c f u v x ∈ Icc (headDL f u v + l*headS f u) (headDL f u v + h*headS f u)) :
    panelN f u v l h e ≤ |max (headA f x) 0-max (headT c f u v x) 0| ∧
    panelLeft f u v l h e ≤ Support.gainLeft (headA f x) (headT c f u v x) ∧
    panelRight f u v l h e ≤ Support.gainRight (headA f x) (headT c f u v x) := by
  obtain ⟨ha,ht⟩ := panel_coefficients hf hu hx hc hb hm he hp
  exact panel_costs_of_enclosures ha ht

end Feedback.Head

