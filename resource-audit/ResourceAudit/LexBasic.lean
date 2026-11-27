import ResourceAudit.PolytopeEncoding

/-! Recover a basic point using only exact optimum values. At stage i the
objective is coordinate e i, restricted by the preceding value equalities.
An optimizing point can be chosen arbitrarily because only its objective
value is retained. The original extreme-point exponent bounds every answer. -/

noncomputable section
open Set
open scoped BigOperators

namespace Feedback.LexBasic

variable {δ : Type*} {d : ℕ}

def face (P : Set (δ → ℝ)) (e : Fin d ≃ δ) (v : Set (δ → ℝ) → δ → ℝ) :
    ℕ → Set (δ → ℝ)
  | 0 => P
  | k+1 =>
    let Q := face P e v k
    if hk : k < d then Q ∩ {x | x (e ⟨k,hk⟩) = v Q (e ⟨k,hk⟩)} else Q

def answer (P : Set (δ → ℝ)) (e : Fin d ≃ δ) (v : Set (δ → ℝ) → δ → ℝ)
    (i : Fin d) : ℝ := v (face P e v i.val) (e i)

def result (P : Set (δ → ℝ)) (e : Fin d ≃ δ) (v : Set (δ → ℝ) → δ → ℝ)
    (j : δ) : ℝ := answer P e v (e.symm j)

/-- The oracle contract is required only on the d actual prefix problems. -/
def Correct (P : Set (δ → ℝ)) (e : Fin d ≃ δ) (v : Set (δ → ℝ) → δ → ℝ) : Prop :=
  ∀ i : Fin d, ∃ x ∈ face P e v i.val, x (e i) = answer P e v i ∧
    ∀ y ∈ face P e v i.val, answer P e v i ≤ y (e i)

variable (P : Set (δ → ℝ)) (e : Fin d ≃ δ) (v : Set (δ → ℝ) → δ → ℝ)

@[simp] theorem result_apply (i : Fin d) : result P e v (e i) = answer P e v i := by
  simp [result]

theorem mem_face_iff (x : δ → ℝ) (k : ℕ) : x ∈ face P e v k ↔
    x ∈ P ∧ ∀ i : Fin d, i.val < k → x (e i) = answer P e v i := by
  induction k with
  | zero => simp [face]
  | succ k ih =>
    by_cases hk : k < d
    · let i : Fin d := ⟨k,hk⟩
      change (x ∈ (if h : k < d then _ else _)) ↔ _
      rw [dif_pos hk]
      change (x ∈ face P e v k ∧ x (e i) = answer P e v i) ↔ _
      rw [ih]
      constructor
      · rintro ⟨⟨hx,hprev⟩,hi⟩
        refine ⟨hx,fun j hj => ?_⟩
        by_cases hji : j.val = k
        · have eq : j = i := Fin.ext hji
          simpa only [eq] using hi
        · exact hprev j (by omega)
      · rintro ⟨hx,hall⟩
        exact ⟨⟨hx,fun j hj => hall j (by omega)⟩,hall i (Nat.lt_succ_self k)⟩
    · rw [face, dif_neg hk, ih]
      constructor
      · rintro ⟨hx,hprev⟩
        exact ⟨hx,fun j _ => hprev j (by have := j.isLt; omega)⟩
      · rintro ⟨hx,hall⟩
        exact ⟨hx,fun j hj => hall j (by omega)⟩

private theorem extremal_level (Q : Set (δ → ℝ)) (i : δ) (r : ℝ)
    (lower : ∀ x ∈ Q, r ≤ x i) : IsExtreme ℝ Q (Q ∩ {x | x i = r}) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro x hx y hy z ⟨_,hz⟩ ⟨a,b,ha,hb,hab,rfl⟩
  change a*x i + b*y i = r at hz
  refine ⟨hx,le_antisymm ?_ (lower x hx)⟩
  by_contra! h
  have hs : (a+b)*r = r := by rw [hab,one_mul]
  nlinarith only [mul_pos ha (sub_pos.mpr h),
    mul_nonneg hb.le (sub_nonneg.mpr (lower y hy)), hs, hz]

private theorem stage (hn : P.Nonempty) (hv : Correct P e v) (k : ℕ) :
    (face P e v k).Nonempty ∧ IsExtreme ℝ P (face P e v k) := by
  induction k with
  | zero => exact ⟨hn,IsExtreme.rfl⟩
  | succ k ih =>
    by_cases hk : k < d
    · obtain ⟨x,hx,hxi,hmin⟩ := hv ⟨k,hk⟩
      rw [face,dif_pos hk]
      refine ⟨⟨x,hx,hxi⟩,ih.2.trans ?_⟩
      exact extremal_level _ _ _ hmin
    · simpa only [face,dif_neg hk] using ih

/-- After d scalar optimizations the remaining face consists of one point. -/
theorem final_face (hn : P.Nonempty) (hv : Correct P e v) :
    face P e v d = {result P e v} := by
  have eq (x : δ → ℝ) (hx : x ∈ face P e v d) : x = result P e v := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [result_apply]
    exact ((mem_face_iff P e v x d).mp hx).2 i i.isLt
  obtain ⟨x,hx⟩ := (stage P e v hn hv d).1
  exact Subset.antisymm (fun y hy => eq y hy) (singleton_subset_iff.mpr (eq x hx ▸ hx))

theorem result_extreme (hn : P.Nonempty) (hv : Correct P e v) :
    result P e v ∈ P.extremePoints ℝ := by
  apply isExtreme_singleton.mp
  rw [← final_face P e v hn hv]
  exact (stage P e v hn hv d).2

/-- Two correct value oracles produce exactly the same prefix faces;
arbitrary choices of optimizing witnesses do not enter subsequent queries. -/
theorem face_independent (w : Set (δ → ℝ) → δ → ℝ)
    (hv : Correct P e v) (hw : Correct P e w) (k : ℕ) :
    face P e v k = face P e w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · let i : Fin d := ⟨k,hk⟩
      obtain ⟨x,hx,ex,lo⟩ := hv i
      obtain ⟨y,hy,ey,lo'⟩ := hw i
      have hy' : y ∈ face P e v k := ih.symm ▸ hy
      have hx' : x ∈ face P e w k := ih ▸ hx
      have he : answer P e v i = answer P e w i :=
        le_antisymm ((lo y hy').trans_eq ey) ((lo' x hx').trans_eq ex)
      change face P e v (k+1) = face P e w (k+1)
      simp only [face,dif_pos hk]
      change face P e v k ∩ {x | x (e i) = answer P e v i} =
        face P e w k ∩ {x | x (e i) = answer P e w i}
      rw [he,ih]
    · simpa only [face,dif_neg hk] using ih

theorem result_independent (w : Set (δ → ℝ) → δ → ℝ) (hn : P.Nonempty)
    (hv : Correct P e v) (hw : Correct P e w) : result P e v = result P e w := by
  have h := face_independent P e v w hv hw d
  rw [final_face P e v hn hv,final_face P e w hn hw] at h
  exact singleton_injective h
/-- Only the d scalar answers enter later queries. All are coordinates of
one original extreme point and have one common denominator. -/
theorem rational_answers {m : ℕ} (Q : Set (Fin d → ℝ))
    (f : Fin d ≃ Fin d) (w : Set (Fin d → ℝ) → Fin d → ℝ)
    (hQ : Q.Nonempty) (hw : Correct Q f w)
    (A : Matrix (Fin m) (Fin d) ℚ) (r : Fin m → ℚ) {b : ℕ}
    (hA : ∀ i j, |(A i j).num| ≤ (2:ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(r i).num| ≤ (2:ℤ)^b ∧ (r i).den ≤ 2^b)
    (hs : ∀ x, x ∈ Q ↔ ∀ i, (∑ j, (A i j : ℝ)*x j) ≤ (r i : ℝ)) :
    let s := b+b*(d+1)
    let B := (d+(m+(s+s)))*d
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2:ℤ)^B ∧ ∃ N : Fin d → ℤ,
      (∀ i, |N i| ≤ (2:ℤ)^B) ∧ ∀ i, (N i:ℝ)/D = answer Q f w i := by
  obtain ⟨D,hD,hb,N,hN,he⟩ := PolytopeEncoding.bounded_at_rational_extreme A r hA hr Q hs
    (result_extreme Q f w hQ hw)
  exact ⟨D,hD,hb,fun i => N (f i),fun i => hN (f i),fun i =>
    (congrFun he (f i)).trans (result_apply Q f w i)⟩

/-- Scalar values from any minimizing oracle satisfy the path-local contract
for every compact nonempty P; only the current prefix face needs optimization. -/
theorem correct_of_compact_oracle (hc : IsCompact P) (hn : P.Nonempty)
    (hopt : ∀ Q : Set (δ → ℝ), IsCompact Q → Q.Nonempty → ∀ j : δ,
      ∃ x ∈ Q, x j = v Q j ∧ ∀ y ∈ Q, v Q j ≤ y j) : Correct P e v := by
  have h (k : ℕ) : IsCompact (face P e v k) ∧ (face P e v k).Nonempty := by
    induction k with
    | zero => exact ⟨hc,hn⟩
    | succ k ih =>
      by_cases hk : k < d
      · obtain ⟨x,hx,he,_⟩ := hopt (face P e v k) ih.1 ih.2 (e ⟨k,hk⟩)
        rw [face,dif_pos hk]
        exact ⟨ih.1.inter_right (isClosed_eq (continuous_apply _) continuous_const),x,hx,he⟩
      · simpa only [face,dif_neg hk] using ih
  intro i
  exact hopt _ (h i.val).1 (h i.val).2 (e i)

/-- Existence of an exact value oracle on the compact stages (this is a
semantic choice; implementable LP value solvers can replace it). -/
theorem exists_correct (hc : IsCompact P) (hn : P.Nonempty) :
    ∃ w : Set (δ → ℝ) → δ → ℝ, Correct P e w := by
  classical
  let w := fun (Q : Set (δ → ℝ)) (j : δ) =>
    if h : ∃ x ∈ Q, ∀ y ∈ Q, x j ≤ y j then (Classical.choose h) j else 0
  refine ⟨w,correct_of_compact_oracle P e w hc hn ?_⟩
  intro Q hQ hne j
  obtain ⟨x,hx,hmin⟩ := hQ.exists_isMinOn hne (continuous_apply j).continuousOn
  have H : ∃ x ∈ Q, ∀ y ∈ Q, x j ≤ y j := ⟨x,hx,(isMinOn_iff.mp hmin)⟩
  exact ⟨Classical.choose H,(Classical.choose_spec H).1,by simp [w,H],by
    simpa only [w,dif_pos H] using (Classical.choose_spec H).2⟩

#print axioms result_extreme
#print axioms rational_answers

end Feedback.LexBasic
