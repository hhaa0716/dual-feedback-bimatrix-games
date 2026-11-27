import HostCost.HostRoundCommon
import HostCost.HostCenterCost

/-! The controller materializes the center once, on a common denominator.
Its integer representation decodes to the center of the rational execution. -/
namespace Feedback.HostRoundGrid
open HostCandidateCost HostEndpointCost HostGridBridge ApproximateRun ApproximateGrid ApproximateMeter
open scoped BigOperators

variable {m : ℕ}

def makeCenter {c : Clock} (D : ℕ) (anchor : Strategy m) (u : Counts c m) :
    Charged (Strategy m) :=
  let out := HostCenterCost.materialize D anchor.den.toNat anchor.nums (u.map (·.map Int.ofNat))
  ⟨⟨out.value.1, out.value.2⟩, out.ticks⟩

theorem makeCenter_correct [NeZero m] (c : Clock) (anchor : Strategy m) (hx : Valid anchor)
    (u : Counts c m) (bank : Bank m) (hu : Represents c u bank) (i : Fin m) :
    decode (makeCenter (qD c m) anchor u).value i = (center c (mixedRow anchor hx) bank).1 i := by
  have hd := hx.den_pos
  apply HostCenterCost.center_eq c anchor.den.toNat (by omega)
  · intro j
    simp only [mixedRow, decode, rat, ← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hx.den_pos.le]
  · intro k j
    simpa using (hu k j).symm

theorem makeCenter_den {c : Clock} (D : ℕ) (anchor : Strategy m) (hx : Valid anchor)
    (u : Counts c m) :
    (makeCenter D anchor u).value.den = 4*(((c.K:ℤ)*D)*anchor.den) := by
  change (HostCenterCost.materialize D anchor.den.toNat anchor.nums (u.map (·.map Int.ofNat))).value.2 = _
  rw [HostCenterCost.materialize_den,Int.toNat_of_nonneg hx.den_pos.le]

theorem makeCenter_valid [NeZero m] (c : Clock) (anchor : Strategy m) (hx : Valid anchor)
    (u : Counts c m) (hu : BankOK c u) :
    Valid (makeCenter (qD c m) anchor u).value := by
  obtain ⟨b,hb⟩ := hu
  have hk := c.K_pos
  have hd : 0 < qD c m := by rw [qD_eq]; exact c.D_pos (NeZero.pos m)
  have hpos : 0 < (makeCenter (qD c m) anchor u).value.den := by
    rw [makeCenter_den _ _ hx]
    exact mul_pos (by norm_num) (mul_pos (mul_pos (by exact_mod_cast hk) (by exact_mod_cast hd)) hx.den_pos)
  have hp : (0:ℚ) < (makeCenter (qD c m) anchor u).value.den := by exact_mod_cast hpos
  let z := center c (mixedRow anchor hx) b
  have e (i : Fin m) := makeCenter_correct c anchor hx u b hb i
  refine ⟨hpos, fun i => ?_, ?_⟩
  · have h := (z.2.1 i)
    change 0 ≤ (center c (mixedRow anchor hx) b).1 i at h
    rw [← e i] at h
    have hn := (le_div_iff₀ hp).mp h
    rw [zero_mul] at hn
    exact_mod_cast hn
  · have hs : (∑ i : Fin m, decode (makeCenter (qD c m) anchor u).value i) = 1 := by
      simpa only [e] using z.2.2
    simp only [decode, rat, ← Finset.sum_div, ← Int.cast_sum] at hs
    rw [div_eq_iff hp.ne',one_mul] at hs
    exact_mod_cast hs

theorem makeCenter_spec [NeZero m] (c : Clock) (anchor : Strategy m) (hx : Valid anchor)
    (u : Counts c m) (hu : BankOK c u) (B : ℕ) (hK : c.K ≤ 2^B)
    (hD : qD c m ≤ 2^B) (hA : anchor.den ≤ (2:ℤ)^B) :
    Valid (makeCenter (qD c m) anchor u).value ∧
    (makeCenter (qD c m) anchor u).value.den ≤ (2:ℤ)^(3*B+2) ∧
    (makeCenter (qD c m) anchor u).ticks ≤ (4+m*(c.K+3))*(3*B+4)^2 := by
  refine ⟨makeCenter_valid c anchor hx u hu, ?_, ?_⟩
  · rw [makeCenter_den _ _ hx, pow_add, Nat.mul_comm 3 B, pow_mul]
    have hk : (c.K:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hK
    have hd : (qD c m:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hD
    calc
      4*(((c.K:ℤ)*qD c m)*anchor.den) ≤ 4*(((2:ℤ)^B*(2:ℤ)^B)*(2:ℤ)^B) := by
        have := hx.den_pos
        gcongr
      _ = _ := by ring
  · obtain ⟨b,hb⟩ := hu
    have hd : 0 < qD c m := by rw [qD_eq]; exact c.D_pos (NeZero.pos m)
    have hH : anchor.den.toNat ≤ 2^B := by
      have h : (anchor.den.toNat:ℤ) ≤ (2:ℤ)^B := by
        simpa only [Int.toNat_of_nonneg hx.den_pos.le] using hA
      exact_mod_cast h
    apply HostCenterCost.materialize_ticks _ _ B _ _ hK hD hH
    · intro i
      exact ⟨hx.nonneg i, by rw [Int.toNat_of_nonneg hx.den_pos.le]; exact hx.coord_le i⟩
    · intro k i
      have hi := (counts_invariant hd _ (b k.val) (hb k)).2 i
      simpa using And.intro (Int.natCast_nonneg u[k][i]) (Int.ofNat_le.mpr hi)

end Feedback.HostRoundGrid
