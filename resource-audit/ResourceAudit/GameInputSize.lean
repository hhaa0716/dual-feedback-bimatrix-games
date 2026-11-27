import ResourceAudit.MatrixWidth
import ResourceAudit.GameInputTable
import Feedback.EndpointEncoding

/-! The input consists of the dimensions, a measured rational width, and two
dense payoff matrices. Dimensions and width have self-delimiting headers.
Within each row-major table a rational is its sign, numerator and denominator.
The binary input contains no oracle data or algorithmic parameters. -/
namespace Feedback.GameInputSize

variable {m n : ℕ}

abbrev Table (m n : ℕ) := Fin m → Fin n → ℚ

def exponent (R C : Table m n) : ℕ :=
  max (MatrixWidth.width R) (MatrixWidth.width C)

theorem fits (R C : Table m n) :
    (∀ i j, EndpointEncoding.Bits (exponent R C) (R i j)) ∧
    (∀ i j, EndpointEncoding.Bits (exponent R C) (C i j)) := by
  constructor
  · intro i j
    exact (EndpointEncoding.of_canonical (MatrixWidth.fits R i j)).mono (le_max_left ..)
  · intro i j
    exact (EndpointEncoding.of_canonical (MatrixWidth.fits C i j)).mono (le_max_right ..)

def encode (R C : Table m n) : List Bool :=
  let b := exponent R C
  DenseLPBits.header m ++ DenseLPBits.header n ++ DenseLPBits.header b ++
    GameInputTable.encode b R ++ GameInputTable.encode b C

theorem encode_length (R C : Table m n) :
    (encode R C).length =
      (m+1)+(n+1)+(exponent R C+1)+2*m*n*(2*(exponent R C+1)+1) := by
  simp only [encode, List.length_append, DenseLPBits.header_length, GameInputTable.size]
  ring

theorem bounds (R C : Table m n) :
    m ≤ (encode R C).length ∧ n ≤ (encode R C).length ∧
    exponent R C ≤ (encode R C).length := by
  rw [encode_length]
  omega

/-- A common field width causes at most quadratic overhead compared to any
dense input size that counts each entry and covers the largest scalar width. -/
theorem length_le_quadratic (R C : Table m n) (L : ℕ) (hm : m ≤ L) (hn : n ≤ L)
    (hentries : m*n ≤ L) (hb : exponent R C ≤ L) :
    (encode R C).length ≤ 4*L^2+9*L+3 := by
  rw [encode_length]
  have hp : 2*(m*n)*(2*(exponent R C+1)+1) ≤ 2*L*(2*(L+1)+1) := by gcongr
  rw [Nat.mul_assoc 2 m n]
  nlinarith only [hp,hm,hn,hb]

structure Data where
  rows : ℕ
  columns : ℕ
  width : ℕ
  rowPayoffs : List (List ℚ)
  columnPayoffs : List (List ℚ)
deriving DecidableEq

def data (R C : Table m n) : Data :=
  ⟨m,n,exponent R C,DenseLPBits.matrixRows R,DenseLPBits.matrixRows C⟩

def read (s : List Bool) : Option (Data × List Bool) := do
  let (r,s) ← DenseLPBits.parseHeader s
  let (d,s) ← DenseLPBits.parseHeader s
  let (b,s) ← DenseLPBits.parseHeader s
  let (R,s) ← GameInputTable.decode r d b s
  let (C,s) ← GameInputTable.decode r d b s
  return (⟨r,d,b,R,C⟩,s)

theorem read_append (R C : Table m n) (tail : List Bool) :
    read (encode R C ++ tail) = some (data R C,tail) := by
  obtain ⟨hR,hC⟩ := fits R C
  have rr (t : List Bool) := GameInputTable.decode_append _ R t (fun i j => (hR i j).canonical)
  have rc (t : List Bool) := GameInputTable.decode_append _ C t (fun i j => (hC i j).canonical)
  simp [read, encode, data, List.append_assoc,rr,rc]

theorem read_encode (R C : Table m n) : read (encode R C) = some (data R C,[]) := by
  simpa only [List.append_nil] using read_append R C []

private theorem rows_injective :
    Function.Injective (DenseLPBits.matrixRows (r:=m) (d:=n)) := by
  intro A B h
  have hr := List.ofFn_injective h
  funext i
  exact List.ofFn_injective (congrFun hr i)

theorem encode_injective {R C R' C' : Table m n} (h : encode R C = encode R' C') :
    R = R' ∧ C = C' := by
  have hs := congrArg read h
  rw [read_encode,read_encode] at hs
  have hd : data R C = data R' C' := congrArg Prod.fst (Option.some.inj hs)
  exact ⟨rows_injective (congrArg Data.rowPayoffs hd),
    rows_injective (congrArg Data.columnPayoffs hd)⟩

#print axioms bounds
#print axioms read_encode
#print axioms encode_injective
end Feedback.GameInputSize
