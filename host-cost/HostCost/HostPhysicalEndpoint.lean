import HostCost.HostRoundCommon
import HostCost.HostEndpointOracle

namespace Feedback.HostPhysicalEndpoint
open HostEndpointCost HostEndpointOracle HostCandidateCost
variable {m n : ℕ} [NeZero n]

theorem spec (R C : Fin m → Fin n → ℤ) (H p d : ℤ) (x : Strategy m) (B : ℕ)
    (hH : 0 < H) (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H)
    (hx : Valid x) (hp : 0 ≤ p) (hd : 0 < d) (hpd : p ≤ d)
    (bH : H ≤ (2:ℤ)^B) (bd : d ≤ (2:ℤ)^B) (bx : x.den ≤ (2:ℤ)^B) :
    let z := endpointTable R C H x p d
    RawWidth z.value (3*B+1) ∧ (∀ i j, -1 ≤ flat z.value i j ∧ flat z.value i j ≤ 1) ∧
    z.ticks ≤ (12*m*n+2*n+3)*(3*B+2)^2 := by
  have unit {u v : ℤ} (h : 0 ≤ u ∧ u ≤ v) (hv : 0 < v) : 0 ≤ rat u v ∧ rat u v ≤ 1 := by
    have hq : (0:ℚ) < v := by exact_mod_cast hv
    refine ⟨div_nonneg (by exact_mod_cast h.1) hq.le, (div_le_iff₀ hq).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast h.2
  refine ⟨table_width R C H x p d hH bH hR hC hx.nonneg hx.mass hx.den_pos bx hp hpd hd bd,?_,
    (endpoint_resources R C H x p d hH.le bH hR hC hx.nonneg hx.mass bx hp hpd bd).1⟩
  exact flat_unit _ (rat p d) (table R H) (table C H) (decode x)
    (fun i j => unit (hR i j) hH) (fun i j => unit (hC i j) hH) (HostRoundGrid.mixedRow x hx).2
    (unit ⟨hp,hpd⟩ hd) (endpoint_correct R C H x p d hH hx.den_pos hd.ne' hx.nonneg
      (fun i j => (hC i j).1))

end Feedback.HostPhysicalEndpoint
