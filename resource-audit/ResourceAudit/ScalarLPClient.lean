import ResourceAudit.ScalarTranscript
import ResourceAudit.QueryEncodingLength
import ResourceAudit.MatrixWidth

/-! Executable reduction from paired rational saddle queries to a binary
ordinary LP value oracle. The computation uses only the scalar reply and
the stored preceding answers. All Real-valued terms occur inside proofs. -/
open scoped BigOperators
namespace Feedback.ScalarLPClient
open BasicSaddle QueryEncodingLength

abbrev Oracle := List Bool → ℚ

/-- Exact minimization on any decoded dense rational LP with an attained
optimum. No restriction is placed on malformed packets. -/
def Exact (lp : Oracle) : Prop :=
  ∀ {r d : ℕ} (msg : List Bool) (b : ℕ) (A : Fin r → Fin d → ℚ) (rhs : Fin r → ℚ)
    (c : Fin d → ℚ) (x : Fin d → ℝ),
    readPacket msg = some (false,DenseLPBits.queryData b A rhs c,[]) →
    (∀ i, (∑ j, (A i j:ℝ)*x j) ≤ (rhs i:ℝ)) →
    (∀ y : Fin d → ℝ, (∀ i, (∑ j, (A i j:ℝ)*y j) ≤ (rhs i:ℝ)) →
      (∑ j, (c j:ℝ)*x j) ≤ ∑ j, (c j:ℝ)*y j) →
    (lp msg:ℝ) = ∑ j, (c j:ℝ)*x j

/-- A decoded ordinary query with a specified attained minimum. -/
def MinValue (msg : List Bool) (value : ℝ) : Prop :=
  ∃ (r d b : ℕ) (A : Fin r → Fin d → ℚ) (rhs : Fin r → ℚ) (c : Fin d → ℚ) (x : Fin d → ℝ),
    readPacket msg = some (false,DenseLPBits.queryData b A rhs c,[]) ∧
    (∀ i, (∑ j, (A i j:ℝ)*x j) ≤ (rhs i:ℝ)) ∧
    (∀ y : Fin d → ℝ, (∀ i, (∑ j, (A i j:ℝ)*y j) ≤ (rhs i:ℝ)) →
      (∑ j, (c j:ℝ)*x j) ≤ ∑ j, (c j:ℝ)*y j) ∧
    (∑ j, (c j:ℝ)*x j) = value

variable {ι κ : Type*} {m n : ℕ} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ)

def query (lp : Oracle) : ScalarTranscript.Ask (dim m n) :=
  let b := MatrixWidth.width M
  fun k q => lp (packet rOrd cOrd M b false k q)

variable [Nonempty ι] [Nonempty κ]

theorem packet_minimizes
    (v : Set (Var ι κ → ℝ) → Var ι κ → ℝ)
    (hv : LexBasic.Correct (feasibleSet M) (coordinateOrder rOrd cOrd) v)
    (k : Fin (dim m n)) (q : Fin k.val → ℚ)
    (hq : ∀ a, (q a : ℝ) = LexBasic.answer (feasibleSet M) (coordinateOrder rOrd cOrd) v
      (ValueOraclePrefix.prefixIndex k a)) :
    MinValue (packet rOrd cOrd M (MatrixWidth.width M) false k q)
      (LexBasic.answer (feasibleSet M) (coordinateOrder rOrd cOrd) v k) := by
  let e : Fin (dim m n) ≃ Var ι κ := coordinateOrder rOrd cOrd
  let P := feasibleSet M
  let b := MatrixWidth.width M
  let A := matrix rOrd cOrd M k
  let rhs := right rOrd cOrd k q
  let obj := objective rOrd cOrd false k
  let msg := packet rOrd cOrd M b false k q
  have parsed := packet_decodes rOrd cOrd M b (MatrixWidth.fits M) false v hv k q hq
  have hf (z : Var ι κ → ℝ) : (∀ i, (∑ j, (A i j:ℝ)*z (e j)) ≤ (rhs i:ℝ)) ↔
      z ∈ LexBasic.face P e v k.val := matrix_face rOrd cOrd M v k q hq z
  have cost (z : Var ι κ → ℝ) : (∑ j, (obj j:ℝ)*z (e j)) = z (e k) :=
    objective_value rOrd cOrd false k z
  obtain ⟨x,hx,ex,lo⟩ := hv k
  have best (y : Fin (dim m n) → ℝ) (hy : ∀ i, (∑ j, (A i j:ℝ)*y j) ≤ (rhs i:ℝ)) :
      (∑ j, (obj j:ℝ)*x (e j)) ≤ ∑ j, (obj j:ℝ)*y j := by
    let z := fun c => y (e.symm c)
    have ze (j : Fin (dim m n)) : z (e j) = y j := by simp [z]
    have hz := (hf z).1 (by simpa only [ze] using hy)
    have cz := cost z
    simp only [ze] at cz
    have hzlast : z (e k) ≤ ∑ j, (obj j:ℝ)*y j := (ze k).le.trans cz.ge
    exact (cost x).le.trans (ex.le.trans ((lo z hz).trans hzlast))
  exact ⟨_,_,_,A,rhs,obj,(fun j => x (e j)),parsed,(hf x).2 hx,best,(cost x).trans ex⟩

theorem query_correct (lp : Oracle) (hlp : Exact lp) :
    ScalarTranscript.Correct M (coordinateOrder rOrd cOrd) (query rOrd cOrd M lp) := by
  intro v hv k q hq
  obtain ⟨_,_,b,A,rhs,obj,x,parsed,feas,best,hval⟩ := packet_minimizes rOrd cOrd M v hv k q hq
  have called := hlp _ b A rhs obj x parsed feas best
  obtain ⟨z,hz,he,hlo⟩ := hv k
  have eq : (query rOrd cOrd M lp k q:ℝ) = _ := called.trans hval
  exact ⟨z,hz,he.trans eq.symm, fun y hy => eq.le.trans (hlo y hy)⟩

def solve (lp : Oracle) (hlp : Exact lp) : RationalStage.Saddle M :=
  ScalarTranscript.solve M (coordinateOrder rOrd cOrd) (query rOrd cOrd M lp)
    (query_correct rOrd cOrd M lp hlp)

theorem solve_eq (lp : Oracle) (hlp : Exact lp) :
    solve rOrd cOrd M lp hlp = lexSelectWith (coordinateOrder rOrd cOrd) M :=
  ScalarTranscript.solve_eq _ _ _ _

omit [Nonempty ι] [Nonempty κ] in
theorem message_bound {b : ℕ} (hM : ∀ i j, Fits b (M i j))
    (k : Fin (dim m n)) (q : Fin k.val → ℚ) :
    (packet rOrd cOrd M (MatrixWidth.width M) false k q).length ≤ cap m n b :=
  (packet_le_cap _ _ _ _ _ _ _).trans (cap_mono m n (MatrixWidth.width_le M hM))

#print axioms query_correct
#print axioms solve_eq
#print axioms message_bound
end Feedback.ScalarLPClient
