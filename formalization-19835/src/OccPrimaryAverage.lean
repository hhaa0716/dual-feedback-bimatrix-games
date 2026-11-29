import OccFrozen

/-! The earlier primary separation is integrated on the very same
column as the upper estimate. All four error terms are kept distinct. -/

namespace Feedback.OccFrozen
noncomputable section

private def plusTerm {α : Type*} (a : ℝ) (f g : α → ℝ) (p : α) : ℝ := a*f p+g p

private theorem b_plus {α : Type*} (a : ℝ) {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (plusTerm a f g) := b_add (b_mul a hf) hg

private theorem plus_avg {α β : Type*} {E : (α → ℝ) → β → ℝ} (hE : IsAverage E)
    (a : ℝ) {f g : α → ℝ} (hf : Bounded f) (hg : Bounded g) (x : β) :
    E (plusTerm a f g) x = a * E f x + E g x := by
  unfold plusTerm
  rw [hE.add (b_mul a hf) hg, hE.smul a hf]

/-- Integrate a separated row on a future best-response column. A violation
can occur only when a delay goes beyond the initial time. -/
theorem primary_average {J : Type*} (M W : (ℕ → ℝ) → ℕ → ℝ)
    (hM : IsAverage M) (hW : IsAverage W) (j : ℕ → J)
    (k n : ℕ) (q d : J × ℕ → ℝ) (b bad : ℕ → ℝ)
    (hq : Bounded q) (hd : Bounded d) (hb : Bounded b) (hinv : Bounded bad)
    (s ell nu : ℝ)
    (hrow : ∀ a x, s/4 + ell + 3/4 * W (fun u => q (a,u)) x - d (a,x)/4 -
      b x - 2*bad x - nu ≤ q (a,x)) :
    s/4 + ell + 3/4*delayed M W j (k+1) q n - delayed M W j k d n/4 -
      M ((W^[k]) b) n - 2*M ((W^[k]) bad) n - nu ≤ delayed M W j k q n := by
  let wr (p : J × ℕ) := W (fun u => q (p.1,u)) p.2
  let br (p : J × ℕ) := b p.2
  let ir (p : J × ℕ) := bad p.2
  let c := s/4+ell-nu
  have hw : Bounded wr := by
    obtain ⟨C,hC⟩ := hq
    exact ⟨C, fun p => hW.bound (fun u => hC (p.1,u)) p.2⟩
  have hbr : Bounded br := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,fun p => hC p.2⟩
  have hir : Bounded ir := by
    obtain ⟨C,hC⟩ := hinv
    exact ⟨C,fun p => hC p.2⟩
  let k0 : J × ℕ → ℝ := fun _ => c
  let k1 := plusTerm (-2) ir k0
  let k2 := plusTerm (-1) br k1
  let k3 := plusTerm (-1/4) d k2
  let lhs := plusTerm (3/4) wr k3
  have h0 : Bounded k0 := b_const c
  have h1 : Bounded k1 := b_plus _ hir h0
  have h2 : Bounded k2 := b_plus _ hbr h1
  have h3 : Bounded k3 := b_plus _ hd h2
  let A := delayed M W j k
  have ha : IsAverage A := delayed_average M W hM hW j k
  have hp (p : J × ℕ) : lhs p ≤ q p := by
    dsimp [lhs,k3,k2,k1,k0,plusTerm,wr,br,ir,c]
    linarith [hrow p.1 p.2]
  have h := ha.mono (b_plus _ hw h3) hq hp n
  dsimp only [lhs,k3,k2,k1,k0] at h
  rw [plus_avg ha _ hw h3, plus_avg ha _ hd h2, plus_avg ha _ hbr h1,
    plus_avg ha _ hir h0, ha.const] at h
  dsimp only [A,wr,br,ir,c] at h
  rw [delayed_step,delayed_constColumn,delayed_constColumn] at h
  linarith

end
end Feedback.OccFrozen
