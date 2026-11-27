import ResourceAudit.BasicSaddle
import ResourceAudit.CenterEncoding
import ResourceAudit.OracleLift
import ResourceAudit.ExitEncoding

/-! Size bounds for the two actual queries at an arbitrary round of a run.
The solver may choose any basic saddle, including a deterministic lexicographic
one. The reference input uses the actual normalized dual of the first answer. -/
noncomputable section
open scoped BigOperators
namespace Feedback.ExactRoundBudget
open RationalStage RationalGateOutput EndpointEncoding OracleLift

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- Separate the sizes of the stored center, the two raw tables, both paired
LP answers, and the normalized row passed from the first to the second. -/
structure Sizes where
  center : ℕ
  firstTable : ℕ
  firstAnswer : ℕ
  feedback : ℕ
  secondTable : ℕ
  secondAnswer : ℕ

def sizes (c : Clock) (m n p b : ℕ) : Sizes :=
  let anchor := BasicSaddle.exponent m n b
  let x := CenterEncoding.centerExponent c m anchor
  let u := rawExp m p b x
  let a := BasicSaddle.exponent (m+m) n u
  let q := feedbackExp m p a
  let v := rawExp m 3 b q
  ⟨x,u,a,q,v,BasicSaddle.exponent (m+m) n v⟩

def exitSize (m n p b : ℕ) (f : Sizes) : ℕ :=
  ExitEncoding.outputExp m n p b (f.center+f.feedback) (f.firstAnswer+f.secondAnswer)

private theorem encoded_parts {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Mat ι κ}
    {z : Saddle M} {b : ℕ} (h : BasicSaddle.Encoded b z) :
    (∀ i, Bits b (z.x i)) ∧ (∀ j, Bits b (z.y j)) ∧ Bits b z.v := by
  obtain ⟨D,hD,hd,N,hN,hx,hy,hv⟩ := h
  exact ⟨fun i => ⟨_,D,hD,hN _,hd,hx i⟩, fun j => ⟨_,D,hD,hN _,hd,hy j⟩,
    ⟨_,D,hD,hN _,hd,hv⟩⟩

def AnswerSizes {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Mat ι κ}
    (e : ℕ) (z : Saddle M) : Prop :=
  (∀ i, Bits e (z.x i)) ∧ (∀ j, Bits e (z.y j)) ∧ Bits e z.v

structure Record (R C : Mat (Fin m) (Fin n)) (O : Solve (Fin m ⊕ Fin m) (Fin n))
    (c : Clock) (s : ℚ) (anchor : Fin m → ℚ) (t : ℕ) (h : Sizes) where
  x : Fin m → ℚ
  x_eq : lit x = FilterAlgorithm.center (castMatrix R) (castMatrix C)
    (OracleLift.selector R C O) c s (lit anchor) t
  x_bits : ∀ i, Bits h.center (x i)
  first_table : ∀ i j, Bits h.firstTable (raw s R C x i j)
  first_answer : AnswerSizes h.firstAnswer (O (raw s R C x))
  next_row : ∀ i, Bits h.feedback (feedback (O (raw s R C x)) i)
  second_table : ∀ i j, Bits h.secondTable (raw (1/5) R C (feedback (O (raw s R C x))) i j)
  second_answer : AnswerSizes h.secondAnswer (O (raw (1/5) R C (feedback (O (raw s R C x)))))

/-- The very oracle calls accessible along either orientation of the run.
The polynomial bounds are independent of the round index. -/
theorem actual_round {b p : ℕ} {s : ℚ} (hsbits : Bits p s)
    (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) ≤ 1/2) (c : Clock)
    (R C : Mat (Fin m) (Fin n)) (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j))
    (row : Saddle R) (hrow : BasicSaddle.IsBasic row)
    (O : Solve (Fin m ⊕ Fin m) (Fin n)) (hO : ∀ M, BasicSaddle.IsBasic (O M)) (t : ℕ) :
    Nonempty (Record R C O c s row.x t (sizes c m n p b)) := by
  let a := BasicSaddle.exponent m n b
  have sa : BasicSaddle.Encoded a row := by
    simpa only [a, Fintype.card_fin] using BasicSaddle.basic_encoding R b
      (fun i j => (hR i j).canonical) row hrow
  obtain ⟨D,hD,hd,N,_,hX,_,_⟩ := sa
  have denPos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  have denSize : D.natAbs ≤ 2^a := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using hd :
    (D.natAbs:ℤ) ≤ (2:ℤ)^a)
  have grid := CenterEncoding.OnGrid.of_signed_rat hD (fun i => N (.inl i)) row.simplex_x hX
  have hm : 0 < m := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin m))).isLt
  obtain ⟨x,eqx,hxb⟩ := CenterEncoding.center_coordinates (castMatrix R) (castMatrix C)
    (OracleLift.selector R C O) c (s:ℝ) (lit row.x) denPos denSize grid hm hs hs' t
  let f := sizes c m n p b
  have hx (i) : Bits f.center (x i) := of_canonical (hxb i)
  have table₁ (k j) : Bits f.firstTable (raw s R C x k j) :=
    (raw_matrix_encoding hsbits hR hC hx k j).1
  have answer {e : ℕ} (M : Mat (Fin m ⊕ Fin m) (Fin n))
      (hM : ∀ i j, Bits e (M i j)) : AnswerSizes (BasicSaddle.exponent (m+m) n e) (O M) := by
    have aux := encoded_parts (BasicSaddle.basic_encoding M e (fun i j => (hM i j).canonical)
      (O M) (hO M))
    simpa only [AnswerSizes, Fintype.card_sum, Fintype.card_fin] using aux
  have a₁ := answer _ table₁
  let q := feedback (O (raw s R C x))
  have hq (i) : Bits f.feedback (q i) := feedback_bits _ hsbits a₁.1 i
  have hr : Bits 3 (1/5) := ⟨1,5,by decide,by decide,by decide,by norm_num⟩
  have table₂ (k j) : Bits f.secondTable (raw (1/5) R C q k j) :=
    (raw_matrix_encoding hr hR hC hq k j).1
  exact ⟨⟨x,eqx,hx,table₁,a₁,hq,table₂,answer _ table₂⟩⟩

/-- The output of each of the three actual branches has bounded coordinates;
the bound also covers the unused mathematical output on a non-passing round. -/
theorem repair_size {c : Clock} {t b p : ℕ} {s : ℚ} {R C : Mat (Fin m) (Fin n)}
    {O : Solve (Fin m ⊕ Fin m) (Fin n)} {anchor : Fin m → ℚ} {h : Sizes}
    (rec : Record R C O c s anchor t h) (hs : Bits p s)
    (hR : ∀ i j, Bits b (R i j)) (hC : ∀ i j, Bits b (C i j)) :
    let solve := OracleLift.selector R C O
    let x := FilterAlgorithm.center (castMatrix R) (castMatrix C) solve c s (lit anchor) t
    let first := solve s x
    let second := solve (1/5) (feedbackRow s first.π)
    ∃ rx : Fin m → ℚ, ∃ ry : Fin n → ℚ,
      AlgorithmExit.roundOutput (castMatrix R) (castMatrix C) x first second = (lit rx,lit ry) ∧
      (∀ i, Bits (exitSize m n p b h) (rx i)) ∧ (∀ j, Bits (exitSize m n p b h) (ry j)) := by
  classical
  dsimp only
  rw [←rec.x_eq]
  let f := O (raw s R C rec.x)
  let q := feedback f
  let g := O (raw (1/5) R C q)
  have hq := selector_feedback R C O s rec.x
  have hr : ((1/5 : ℚ):ℝ) = 1/5 := by norm_num
  have y₁ := selector_y R C O s rec.x
  have y₂ := selector_y R C O (1/5) q
  rw [hr] at y₂
  unfold AlgorithmExit.roundOutput
  split
  · rw [y₁]
    exact ExitEncoding.repaired_pair_bits hs hR hC
      (fun i => (rec.x_bits i).mono (Nat.le_add_right _ _))
      (fun j => (rec.first_answer.2.1 j).mono (Nat.le_add_right _ _))
  · dsimp only
    rw [hq]
    split
    · rename_i hp
      have pure (j : Fin n) : AlgorithmExit.pureAt (Classical.choose hp) j =
          (lit (AlgorithmExit.pureAt (F:=ℚ) (Classical.choose hp))) j := by
        by_cases he : j=Classical.choose hp <;> simp [AlgorithmExit.pureAt,lit,he]
      rw [funext pure]
      exact ExitEncoding.repaired_pair_bits hs hR hC
        (fun i => (rec.next_row i).mono (Nat.le_add_left _ _))
        (fun j => (ExitEncoding.pure_bits _ j).mono (Nat.zero_le _))
    · rw [y₂]
      exact ExitEncoding.repaired_pair_bits hs hR hC
        (fun i => (rec.next_row i).mono (Nat.le_add_left _ _))
        (fun j => (rec.second_answer.2.1 j).mono (Nat.le_add_left _ _))

end Feedback.ExactRoundBudget

