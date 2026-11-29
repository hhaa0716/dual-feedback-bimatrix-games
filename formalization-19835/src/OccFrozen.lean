import Mathlib.Tactic

/-! Positive normalized averages on bounded signals.  A column chosen at
the outer source time stays fixed inside every subsequent delay. -/

namespace Feedback.OccFrozen
noncomputable section

private abbrev Signal := ℕ → ℝ
private abbrev LagKernel := Signal → Signal

def Bounded {α : Type*} (f : α → ℝ) : Prop := ∃ c : ℝ, ∀ i, |f i| ≤ c

theorem b_const {α : Type*} (c : ℝ) : Bounded (fun _ : α => c) := ⟨|c|, fun _ => le_rfl⟩
theorem b_add {α : Type*} {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun i => f i + g i) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨c+b,fun i => (abs_add_le _ _).trans (add_le_add (hc i) (hb i))⟩

theorem b_mul {α : Type*} (r : ℝ) {f : α → ℝ} (hf : Bounded f) :
    Bounded (fun i => r * f i) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨|r| * c,fun i => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg r)⟩

theorem b_sub {α : Type*} {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun i => f i - g i) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using b_add hf (b_mul (-1) hg)

theorem b_unit {α : Type*} {f : α → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Bounded f := ⟨1, fun i => by rw [abs_of_nonneg (hf i).1]; exact (hf i).2⟩

/-- Four laws of an average; only bounded integrands may be combined. -/
structure IsAverage {α β : Type*} (K : (α → ℝ) → (β → ℝ)) : Prop where
  const (r : ℝ) (x : β) : K (fun _ => r) x = r
  add {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) (x : β) :
    K (fun i => f i + g i) x = K f x + K g x
  smul (r : ℝ) {f : α → ℝ} (hf : Bounded f) (x : β) :
    K (fun i => r * f i) x = r * K f x
  mono {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hfg : ∀ i, f i ≤ g i) (x : β) : K f x ≤ K g x

variable {α β γ : Type*} {K : (α → ℝ) → β → ℝ}

theorem IsAverage.sub (h : IsAverage K) {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) (x : β) :
    K (fun i => f i - g i) x = K f x - K g x := by
  have he := h.add hf (b_mul (-1) hg) x
  rw [h.smul (-1) hg] at he
  simpa only [neg_one_mul, ← sub_eq_add_neg] using he

theorem IsAverage.bound (h : IsAverage K) {f : α → ℝ} {c : ℝ}
    (hc : ∀ i, |f i| ≤ c) (x : β) : |K f x| ≤ c := by
  apply abs_le.mpr
  have hf : Bounded f := ⟨c,hc⟩
  constructor
  · simpa only [h.const] using h.mono (b_const (-c)) hf (fun i => (abs_le.mp (hc i)).1) x
  · simpa only [h.const] using h.mono hf (b_const c) (fun i => (abs_le.mp (hc i)).2) x

theorem IsAverage.bounded (h : IsAverage K) {f : α → ℝ} (hf : Bounded f) : Bounded (K f) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c,h.bound hc⟩

theorem id_average : IsAverage (id : (α → ℝ) → α → ℝ) := by
  constructor
  · intro r x; rfl
  · intro f g hf hg x; rfl
  · intro r f hf x; rfl
  · intro f g hf hg h x; exact h x

theorem IsAverage.comp {H : (β → ℝ) → γ → ℝ} (hH : IsAverage H) (hK : IsAverage K) :
    IsAverage (H ∘ K) := by
  constructor
  · intro r x
    simp only [Function.comp_apply, funext (hK.const r), hH.const]
  · intro f g hf hg x
    simp only [Function.comp_apply, funext (hK.add hf hg), hH.add (hK.bounded hf) (hK.bounded hg)]
  · intro r f hf x
    simp only [Function.comp_apply, funext (hK.smul r hf), hH.smul r (hK.bounded hf)]
  · intro f g hf hg hfg x
    exact hH.mono (hK.bounded hf) (hK.bounded hg) (hK.mono hf hg hfg) x

theorem IsAverage.iter {W : LagKernel} (hW : IsAverage W) (k : ℕ) : IsAverage (W^[k]) := by
  induction k with
  | zero => exact id_average
  | succ k ih =>
    rw [Function.iterate_succ]
    exact ih.comp hW

/-- The best column may depend on all the information at the outer
source (lag n).  It is evaluated once, before applying the inner operator. -/
def frozen {J : Type*} (W : LagKernel) (j : ℕ → J)
    (f : J × ℕ → ℝ) (n : ℕ) : ℝ := W (fun d => f (j n,d)) n

theorem frozen_average {J : Type*} (W : LagKernel) (hW : IsAverage W) (j : ℕ → J) :
    IsAverage (frozen W j) := by
  have hb (f : J × ℕ → ℝ) (hf : Bounded f) (a : J) : Bounded (fun d => f (a,d)) := by
    obtain ⟨c,hc⟩ := hf
    exact ⟨c,fun d => hc (a,d)⟩
  constructor
  · intro r n
    exact hW.const r n
  · intro f g hf hg n
    exact hW.add (hb f hf (j n)) (hb g hg (j n)) n
  · intro r f hf n
    exact hW.smul r (hb f hf (j n)) n
  · intro f g hf hg hfg n
    exact hW.mono (hb f hf (j n)) (hb g hg (j n)) (fun d => hfg (j n,d)) n

def delayed {J : Type*} (M W : LagKernel) (j : ℕ → J) (k : ℕ) :
    (J × ℕ → ℝ) → Signal := M ∘ frozen (W^[k]) j

theorem delayed_average {J : Type*} (M W : LagKernel) (hM : IsAverage M)
    (hW : IsAverage W) (j : ℕ → J) (k : ℕ) : IsAverage (delayed M W j k) :=
  hM.comp (frozen_average (W^[k]) (hW.iter k) j)

theorem delayed_step {J : Type*} (M W : LagKernel) (j : ℕ → J) (k n : ℕ) (Q : J × ℕ → ℝ) :
    delayed M W j k (fun p => W (fun d => Q (p.1,d)) p.2) n = delayed M W j (k+1) Q n := by
  unfold delayed
  simp only [Function.comp_apply]
  congr 1

theorem delayed_constColumn {J : Type*} (M W : LagKernel) (j : ℕ → J) (k n : ℕ) (f : Signal) :
    delayed M W j k (fun p => f p.2) n = M ((W^[k]) f) n := rfl

end
end Feedback.OccFrozen
