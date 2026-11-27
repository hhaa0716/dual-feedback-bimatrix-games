import HostCost.HostCandidateCost
import HostCost.HostComparison
import Feedback.ApproximateGates

/-! The pure gate compares the score attached to the selected minimum. -/
namespace Feedback.HostPhysicalScan
open HostCandidateCost HostEndpointCost ApproximateMeter ApproximateGates ApproximateCandidates AlgorithmExit
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Reduced integer representation of the constant used in the actual pure gate. -/
theorem p_parts : p.num = 174615640630358987 ∧ p.den = 879609302220800000 := by
  let a : ℤ := 174615640630358987
  let b : ℤ := 879609302220800000
  have h : p = (a / b : ℚ) := by norm_num [p,s,a,b]
  have hb : 0 < b := by decide
  have hc : Nat.Coprime a.natAbs b.natAbs := by decide
  rw [h]
  refine ⟨Rat.num_div_eq_of_coprime hb hc,?_⟩
  have he := Rat.den_div_eq_of_coprime hb hc
  change ((a / b : ℚ).den : ℤ) = (879609302220800000 : ℕ) at he
  exact_mod_cast he

theorem p_fixed_bound : HostComparison.Bound (HostComparison.fixed p) 80 := by
  change |p.num| ≤ (2:ℤ)^80 ∧ |(p.den:ℤ)| ≤ (2:ℤ)^80
  rw [p_parts.1,p_parts.2]
  norm_num

def run (R C : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m) : Charged (Strategy n × Bool) :=
  let z := pureScan R C H p.num p.den x
  let cmp := HostComparison.le (z.value.num,z.value.den) (HostComparison.fixed p)
  ⟨(pure z.value.index,cmp.value),z.ticks+cmp.ticks⟩

theorem correct (R C : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m)
    (hH : 0 < H) (hx : Valid x) :
    let j := pureMinimum p (HostCandidateCost.table R H) (HostCandidateCost.table C H) (decode x)
    decode (run R C H x).value.1 = pureAt j ∧
    (run R C H x).value.2 = decide (score p (HostCandidateCost.table R H) (HostCandidateCost.table C H)
      (decode x) (pureAt j) ≤ p) := by
  have hp : rat p.num p.den = p := Rat.num_div_den p
  have hdpos : (0:ℤ) < p.den := by exact_mod_cast p.den_pos
  obtain ⟨hj,hd,he⟩ := pureScan_correct R C H p.num p.den x hH hdpos hx
  rw [hp] at hj he
  refine ⟨(pure_decode _).trans (congrArg (pureAt (F := ℚ)) hj),?_⟩
  dsimp only [run]
  rw [HostComparison.le_value _ _ hd hdpos,HostComparison.fixed_value]
  exact congrArg (fun z : ℚ => decide (z ≤ p)) he

theorem budget (R C : Fin m → Fin n → ℤ) (H : ℤ) (x : Strategy m) (B : ℕ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H)
    (hH : 0 < H) (hx : Valid x) (bH : H ≤ (2:ℤ)^B) (bx : x.den ≤ (2:ℤ)^B) (hB : 80 ≤ B) :
    Valid (run R C H x).value.1 ∧ (run R C H x).value.1.den = 1 ∧
    (run R C H x).ticks ≤ pureCost m n B+3*(3*B+80+2)^2 := by
  have hdpos : (0:ℤ) < p.den := by exact_mod_cast p.den_pos
  have hnum : 0 ≤ p.num := by rw [p_parts.1]; norm_num
  have hfrac : p.num ≤ (p.den:ℤ) := by rw [p_parts.1,p_parts.2]; norm_num
  have bp : (p.den:ℤ) ≤ (2:ℤ)^B :=
    ((le_abs_self _).trans p_fixed_bound.2).trans (pow_le_pow_right₀ (by decide) hB)
  obtain ⟨ht,hn,hu,hpos,hd⟩ := pureScan_resources R C H p.num p.den x B hR hC hH
    hnum hfrac hdpos hx bH bp bx
  let z := (pureScan R C H p.num p.den x).value
  have bound : HostComparison.Bound (z.num,z.den) (3*B) :=
    ⟨(abs_of_nonneg hn).le.trans (hu.trans hd),(abs_of_pos hpos).le.trans hd⟩
  have hc := HostComparison.le_ticks (z.num,z.den) (HostComparison.fixed p) (3*B) 80 bound p_fixed_bound
  exact ⟨pure_valid _,rfl,Nat.add_le_add ht hc⟩

#print axioms correct
#print axioms budget

end Feedback.HostPhysicalScan
