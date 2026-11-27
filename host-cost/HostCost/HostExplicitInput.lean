import HostCost.HostInputPair
import Feedback.ApproximateRun

/-! An explicit pair of rectangular rational arrays. The initial games read
these arrays in opposite orientations. The outer arithmetic shares a single
clearing of denominators between both payoff tables. -/
namespace Feedback.HostExplicitInput
open HostInputCost ApproximateMeter

structure Source (m n : ℕ) where
  rows : Vector (Vector ℚ n) m
  columns : Vector (Vector ℚ n) m

def Source.R {m n : ℕ} (g : Source m n) (i : Fin m) (j : Fin n) : ℚ := g.rows[i][j]
def Source.C {m n : ℕ} (g : Source m n) (i : Fin m) (j : Fin n) : ℚ := g.columns[i][j]

structure Admissible {m n : ℕ} (g : Source m n) : Prop where
  hR : ∀ i j, 0 ≤ g.R i j ∧ g.R i j ≤ 1
  hC : ∀ i j, 0 ≤ g.C i j ∧ g.C i j ≤ 1

def game {m n : ℕ} (g : Source m n) (h : Admissible g) : ApproximateRun.Game m n :=
  ⟨g.R,g.C,h.hR,h.hC⟩

structure Frame (m n : ℕ) where
  den : ℕ
  nums : Vector ℤ (m*n+m*n)

def prepare {m n : ℕ} (s : Source m n) : Charged (Frame m n) :=
  let z := encode (flatten s.R s.C)
  ⟨⟨z.value.1,z.value.2⟩,z.ticks⟩

def Frame.R {m n : ℕ} (f : Frame m n) (i : Fin m) (j : Fin n) : ℤ :=
  f.nums[rowIndex i j]

def Frame.C {m n : ℕ} (f : Frame m n) (i : Fin m) (j : Fin n) : ℤ :=
  f.nums[colIndex i j]

/-- Size hypotheses admit a total explicit input length as a common
majorant. The exponents refer to canonical numerators and denominators seen
by the security games. -/
structure Width {m n : ℕ} (g : Source m n) (b : ℕ) : Prop where
  row : ∀ i j, (g.R i j).num.natAbs ≤ 2^b ∧ (g.R i j).den ≤ 2^b
  col : ∀ i j, (g.C i j).num.natAbs ≤ 2^b ∧ (g.C i j).den ≤ 2^b

theorem prepare_exact {m n : ℕ} (s : Source m n) :
    let f := (prepare s).value
    0 < f.den ∧ (∀ i j, (f.R i j:ℚ)/f.den = s.R i j) ∧
    (∀ i j, (f.C i j:ℚ)/f.den = s.C i j) := by
  exact ⟨denominator_positive _,fun i j => (coordinate_exact _ _).trans (flatten_row _ _ _ _),
    fun i j => (coordinate_exact _ _).trans (flatten_col _ _ _ _)⟩

theorem prepare_width {m n : ℕ} (s : Source m n) (b : ℕ) (h : Width s b) :
    let N := m*n+m*n
    (prepare s).ticks ≤ 3*N*(b*(N+1)+2)^2 ∧ (prepare s).value.den ≤ 2^(b*N) := by
  have hz := pair_budget s.R s.C b h.row h.col
  exact ⟨hz.1,hz.2.2.1⟩

theorem prepare_unit {m n : ℕ} (s : Source m n) (h : Admissible s) :
    let f := (prepare s).value
    (∀ i j, 0 ≤ f.R i j ∧ f.R i j ≤ f.den) ∧
    (∀ i j, 0 ≤ f.C i j ∧ f.C i j ≤ f.den) := by
  let f := (prepare s).value
  obtain ⟨hd,hr,hc⟩ := prepare_exact s
  have unit (u : ℤ) (q : ℚ) (he : (u:ℚ)/f.den=q) (hq : 0 ≤ q ∧ q ≤ 1) :
      0 ≤ u ∧ u ≤ (f.den:ℤ) := by
    have hp : (0:ℚ) < f.den := by exact_mod_cast hd
    have hlo := (le_div_iff₀ hp).mp (he ▸ hq.1)
    have hhi := (div_le_iff₀ hp).mp (he ▸ hq.2)
    simp only [zero_mul,one_mul] at hlo hhi
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  exact ⟨fun i j => unit _ _ (hr i j) (h.hR i j),fun i j => unit _ _ (hc i j) (h.hC i j)⟩

end Feedback.HostExplicitInput

