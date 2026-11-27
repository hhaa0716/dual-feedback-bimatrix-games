import HostCost.HostEuclidTrace
import Feedback.ApproximateMeterBasic
import Mathlib.Data.Rat.Lemmas

/-! Normalize a signed numerator and a positive denominator in the host
integer instruction model. The sign comparison and subtraction, every
Euclidean remainder, and both final quotients figure in the trace. -/
namespace Feedback.HostNormalize
open ApproximatePrimitives ApproximateMeter

def signTest (n : ℤ) : Instruction := ⟨.lt,n,0⟩
def negate (n : ℤ) : Instruction := ⟨.sub,0,n⟩

def magnitude (n : ℤ) : ℕ :=
  (if (signTest n).result = 1 then (negate n).result else n).toNat

theorem magnitude_eq (n : ℤ) : magnitude n = n.natAbs := by
  cases n with
  | ofNat k =>
    simp [magnitude,signTest,Instruction.result,eval,not_lt.mpr (Int.natCast_nonneg k)]
  | negSucc k => simp [magnitude,signTest,negate,Instruction.result,eval]

def divide (n : ℤ) (g : ℕ) : Instruction := ⟨.floorDiv,n,(g:ℤ)⟩

structure Execution where
  fields : ℤ × ℕ
  trace : List Instruction

/-- Both exact quotient instructions consume the value produced by the
Euclidean loop, including in the zero-numerator case. -/
def run (n : ℤ) (d : ℕ) : Execution :=
  let g := HostEuclidTrace.run (magnitude n) d
  let num := divide n g.1
  let den := divide (d:ℤ) g.1
  ⟨(num.result,den.result.toNat), [signTest n,negate n] ++ g.2 ++ [num,den]⟩

def normalize (n : ℤ) (d : ℕ) : Charged (ℤ × ℕ) :=
  let r := run n d
  ⟨r.fields,traceCost r.trace⟩

theorem trace_length (n : ℤ) (d : ℕ) :
    (run n d).trace.length = 4*HostEuclidSteps.steps n.natAbs d+5 := by
  simp only [run,List.length_append,List.length_cons,List.length_nil,
    HostEuclidTrace.run_length,magnitude_eq]
  omega

/-- Input domain and exactness of the divisions in the trace. -/
theorem quotient_domain (n : ℤ) (d : ℕ) (hd : 0 < d) :
    let g := (HostEuclidTrace.run (magnitude n) d).1
    0 < g ∧ (g:ℤ) ∣ n ∧ g ∣ d := by
  simp only [HostEuclidTrace.run_value,magnitude_eq]
  exact ⟨Nat.gcd_pos_of_pos_right _ hd,Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _),Nat.gcd_dvd_right _ _⟩

theorem normalize_exact (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (normalize n d).value = ((mkRat n d).num,(mkRat n d).den) := by
  rw [Rat.num_mkRat,Rat.den_mkRat,if_neg hd.ne',if_neg hd.ne',Nat.gcd_comm d]
  simp only [normalize,run,divide,HostEuclidTrace.run_value,magnitude_eq,
    Instruction.result,eval,← Int.natCast_ediv,Int.toNat_natCast]

theorem normalize_value (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (normalize n d).value = (((n:ℚ)/d).num,((n:ℚ)/d).den) := by
  rw [normalize_exact n d hd, Rat.mkRat_eq_div]

/-- Construct a rational directly from the computed fields. Only the
erased proofs refer to the library normalization. -/
def rat (n : ℤ) (d : ℕ) (hd : 0 < d) : Charged ℚ :=
  let r := normalize n d
  have h : r.value = ((mkRat n d).num,(mkRat n d).den) := normalize_exact n d hd
  ⟨⟨r.value.1,r.value.2,by rw [h]; exact (mkRat n d).den_nz,
    by rw [h]; exact (mkRat n d).reduced⟩,r.ticks⟩

theorem rat_value (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (rat n d hd).value = (n:ℚ)/d := by
  apply Rat.ext
  · exact congrArg Prod.fst (normalize_value n d hd)
  · exact congrArg Prod.snd (normalize_value n d hd)

theorem normalize_budget (n : ℤ) (d B : ℕ) (hd : 0 < d)
    (hn : n.natAbs ≤ 2^B) (hden : d ≤ 2^B) :
    (normalize n d).ticks ≤ (8*B+13)*(B+2)^2 := by
  let g := HostEuclidTrace.run (magnitude n) d
  have ha : magnitude n ≤ 2^B := (magnitude_eq n).le.trans hn
  have hg : g.1 ≤ 2^B := by
    dsimp only [g]
    rw [HostEuclidTrace.run_value]
    exact (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hden
  have hloop := HostEuclidTrace.run_cost (magnitude n) d B ha hden
  change traceCost g.2 ≤ _ at hloop
  have hzero : (0:ℤ).natAbs ≤ 2^B := Nat.zero_le _
  have hsign := costBound .lt n 0 B hn hzero
  have hneg := costBound .sub 0 n B hzero hn
  have hnum := costBound .floorDiv n (g.1:ℤ) B hn hg
  have hdiv := costBound .floorDiv (d:ℤ) (g.1:ℤ) B hden hg
  change traceCost ([signTest n,negate n] ++ g.2 ++ [divide n g.1,divide (d:ℤ) g.1]) ≤ _
  simp only [traceCost_append,traceCost,Instruction.charge,signTest,negate,divide,add_zero]
  linarith only [hsign,hneg,hnum,hdiv,hloop]

theorem rat_budget (n : ℤ) (d B : ℕ) (hd : 0 < d)
    (hn : n.natAbs ≤ 2^B) (hden : d ≤ 2^B) :
    (rat n d hd).ticks ≤ (8*B+13)*(B+2)^2 :=
  normalize_budget n d B hd hn hden

end Feedback.HostNormalize
