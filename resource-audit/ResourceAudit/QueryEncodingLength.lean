import ResourceAudit.QueryLengthBounds
import ResourceAudit.ValueOraclePrefix
import ResourceAudit.DenseLPBits
import Feedback.EndpointEncoding

/-! The object sent to the ordinary LP oracle at each prefix is a binary
list. Its rational data depend only on the matrix and the previous scalar
answers. Global extremality is used to bound the width of those answers. -/
open scoped BigOperators
namespace Feedback.QueryEncodingLength

variable {ι κ : Type*} {m n : ℕ}

private def concatenate {α β : Type*} {a b : ℕ} (ea : Fin a ≃ α) (eb : Fin b ≃ β) :
    Fin (a+b) ≃ α ⊕ β := finSumFinEquiv.symm.trans (Equiv.sumCongr ea eb)

def rowOrder (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (k : ℕ) :
    Fin (rows m n k) ≃ ValueOraclePrefix.Row ι κ k :=
  let actions := concatenate rOrd cOrd
  let original := concatenate actions (concatenate (concatenate finTwoEquiv finTwoEquiv) actions)
  concatenate original (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))

def right (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (k : Fin (dim m n))
    (q : Fin k.val → ℚ) (i : Fin (rows m n k.val)) : ℚ :=
  ValueOraclePrefix.rhs q (rowOrder rOrd cOrd k.val i)

variable [DecidableEq ι] [DecidableEq κ]

def matrix (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ)
    (k : Fin (dim m n)) (i : Fin (rows m n k.val)) (j : Fin (dim m n)) : ℚ :=
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  ValueOraclePrefix.coeff M e k (rowOrder rOrd cOrd k.val i) (e j)

def objective (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (maximize : Bool)
    (k j : Fin (dim m n)) : ℚ :=
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  ValueOraclePrefix.directionObjective maximize e k (e j)

def packet (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b : ℕ)
    (maximize : Bool) (k : Fin (dim m n)) (q : Fin k.val → ℚ) : List Bool :=
  maximize :: DenseLPBits.wire (width m n b) (matrix rOrd cOrd M k)
    (right rOrd cOrd k q) (objective rOrd cOrd maximize k)

def readPacket : List Bool → Option (Bool × DenseLPBits.QueryData × List Bool)
  | [] => none
  | sense::rest => do
    let (data, tail) ← DenseLPBits.readQuery rest
    return (sense,data,tail)

theorem packet_length (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b : ℕ)
    (maximize : Bool) (k : Fin (dim m n)) (q : Fin k.val → ℚ) :
    (packet rOrd cOrd M b maximize k q).length =
    wireSize (rows m n k.val) (dim m n) (width m n b) := by
  rw [packet, List.length_cons, DenseLPBits.wire_length]
  unfold wireSize
  omega

theorem packet_le_cap (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b : ℕ)
    (maximize : Bool) (k : Fin (dim m n)) (q : Fin k.val → ℚ) :
    (packet rOrd cOrd M b maximize k q).length ≤ cap m n b := by
  rw [packet_length]
  exact prefixSize_le_cap _ _ _ _

variable [Fintype ι] [Fintype κ]

theorem objective_value (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (maximize : Bool)
    (k : Fin (dim m n)) (x : BasicSaddle.Var ι κ → ℝ) :
    let e := BasicSaddle.coordinateOrder rOrd cOrd
    (∑ j, (objective rOrd cOrd maximize k j : ℝ)*x (e j)) =
      if maximize then -x (e k) else x (e k) := by
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  calc
    _ = ∑ c, (ValueOraclePrefix.directionObjective maximize e k c : ℝ)*x c :=
      e.sum_comp (fun c => (ValueOraclePrefix.directionObjective maximize e k c : ℝ)*x c)
    _ = _ := ValueOraclePrefix.direction_dot maximize e k x

theorem matrix_face (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ)
    (v : Set (BasicSaddle.Var ι κ → ℝ) → BasicSaddle.Var ι κ → ℝ)
    (k : Fin (dim m n)) (q : Fin k.val → ℚ)
    (hq : ∀ a, (q a : ℝ) = LexBasic.answer (BasicSaddle.feasibleSet M)
      (BasicSaddle.coordinateOrder rOrd cOrd) v (ValueOraclePrefix.prefixIndex k a))
    (x : BasicSaddle.Var ι κ → ℝ) :
    let e := BasicSaddle.coordinateOrder rOrd cOrd
    (∀ i, (∑ j, (matrix rOrd cOrd M k i j : ℝ)*x (e j)) ≤ (right rOrd cOrd k q i : ℝ)) ↔
    x ∈ LexBasic.face (BasicSaddle.feasibleSet M) e v k.val := by
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  let ρ := rowOrder rOrd cOrd k.val
  have dot (i : Fin (rows m n k.val)) :
      (∑ j, (matrix rOrd cOrd M k i j : ℝ)*x (e j)) =
      ∑ c, (ValueOraclePrefix.coeff M e k (ρ i) c : ℝ)*x c :=
    e.sum_comp (fun c => (ValueOraclePrefix.coeff M e k (ρ i) c : ℝ)*x c)
  apply Iff.trans _ (ValueOraclePrefix.real_face_iff M e v k q hq x)
  constructor
  · intro hh r
    have h := hh (ρ.symm r)
    rw [dot] at h
    change _ ≤ (ValueOraclePrefix.rhs q (ρ (ρ.symm r)) : ℝ) at h
    simpa only [Equiv.apply_symm_apply] using h
  · intro hh i
    rw [dot]
    exact hh (ρ i)

variable [Nonempty ι] [Nonempty κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Scalar replies need no extra width as the prefix gets longer. -/
theorem answerQ (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b : ℕ)
    (hM : ∀ i j, BasicSaddle.Fits b (M i j))
    (v : Set (BasicSaddle.Var ι κ → ℝ) → BasicSaddle.Var ι κ → ℝ)
    (hv : LexBasic.Correct (BasicSaddle.feasibleSet M) (BasicSaddle.coordinateOrder rOrd cOrd) v)
    (k : Fin (dim m n)) (q : Fin k.val → ℚ)
    (hq : ∀ a, (q a : ℝ) = LexBasic.answer (BasicSaddle.feasibleSet M)
      (BasicSaddle.coordinateOrder rOrd cOrd) v (ValueOraclePrefix.prefixIndex k a)) :
    ∀ a, BasicSaddle.Fits (BasicSaddle.exponent m n b) (q a) := by
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  obtain ⟨_,_,_,D,hD,hd,N,hN,_,ha⟩ := BasicSaddle.lex_saddle_encoding M b hM e v hv
  have hi : Fintype.card ι = m := by simpa using (Fintype.card_congr rOrd).symm
  have hj : Fintype.card κ = n := by simpa using (Fintype.card_congr cOrd).symm
  rw [hi,hj] at hd hN
  intro a
  let c := e (ValueOraclePrefix.prefixIndex k a)
  have he : (q a : ℝ) = (N c:ℝ)/D := (hq a).trans (ha _)
  have hbits : EndpointEncoding.Bits (BasicSaddle.exponent m n b) (q a) :=
    ⟨N c,D,hD,hN c,hd,by exact_mod_cast he⟩
  exact hbits.canonical

/-- The binary decoder returns the direction and every specified coefficient,
including all earlier exact replies. -/
theorem packet_decodes (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (b : ℕ)
    (hM : ∀ i j, BasicSaddle.Fits b (M i j)) (maximize : Bool)
    (v : Set (BasicSaddle.Var ι κ → ℝ) → BasicSaddle.Var ι κ → ℝ)
    (hv : LexBasic.Correct (BasicSaddle.feasibleSet M) (BasicSaddle.coordinateOrder rOrd cOrd) v)
    (k : Fin (dim m n)) (q : Fin k.val → ℚ)
    (hq : ∀ a, (q a : ℝ) = LexBasic.answer (BasicSaddle.feasibleSet M)
      (BasicSaddle.coordinateOrder rOrd cOrd) v (ValueOraclePrefix.prefixIndex k a)) :
    readPacket (packet rOrd cOrd M b maximize k q) =
      some (maximize, DenseLPBits.queryData (width m n b) (matrix rOrd cOrd M k)
        (right rOrd cOrd k q) (objective rOrd cOrd maximize k),[]) := by
  let e := BasicSaddle.coordinateOrder rOrd cOrd
  have prev := answerQ rOrd cOrd M b hM v hv k q hq
  obtain ⟨hA,hr,_⟩ := ValueOraclePrefix.data_fits M e k q b _ hM prev
  simp only [packet, readPacket]
  rw [DenseLPBits.readQuery_wire (width m n b) (matrix rOrd cOrd M k)
    (right rOrd cOrd k q) (objective rOrd cOrd maximize k)
    (fun i j => hA (rowOrder rOrd cOrd k.val i) (e j))
    (fun i => hr (rowOrder rOrd cOrd k.val i))
    (fun j => ValueOraclePrefix.direction_fits maximize e k (width m n b) (e j))]
  rfl

#print axioms matrix_face
#print axioms packet_decodes
#print axioms packet_le_cap
end Feedback.QueryEncodingLength


