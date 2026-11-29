import OccCenterGame
import OccDensityAnchor
import OccDensityMax
import OccLedger

/-! Specialize the anchored tangent to the degrees and the numerical
deficit threshold used by the 32-step certificate. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen Occupancy35
variable {m n K T D : ℕ} {h s value : ℝ}

theorem sharp_delayed_center_of_winner (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hK : 0 < K)
    (hs : 0 < s) (hs' : s ≤ 1/2) (t k : ℕ) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (M W : LagKernel) (hM : IsAverage M) (hW : IsAverage W) {ν err : ℝ}
    (htrack : ∀ A : Fin m → ℝ, (∀ i, 0 ≤ A i ∧ A i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) A - (rowPay z.anchor A/4 +
        (3/4)*W (fun l => rowPay (pastQ z init t l) A) d)| ≤ ν)
    (hwinner : ∀ f : Signal, UnitSignal f → ∀ d,
      W^[k+1] f d ≤ 1-(1-W f d)^(k+1)+err)
    (hcap : M (pastEta z t) 0+ν ≤ deficitCap) :
    delayed M W (pastBest z t) k (fun p => 1-colPay z.C (pastX z t p.2) p.1) 0 ≤
      winnerCap k+ν+(3/4)*err := by
  let L := ((k+1:ℕ):ℝ)*(1-anchorPoint)^((k+1)-1)
  have hd : 1 ≤ L := Occ35.deficit_tangent_slope_ge_one (by omega) (by omega)
    (by norm_num [anchorPoint,deficitCap])
  unfold winnerCap
  apply actual_delayed_center_deficit (u₀:=anchorPoint) (e:=deficitCap) z init hinit hK hs hs' t k M W hM hW
    (le_trans (by norm_num) hd) htrack hwinner _ hcap
  intro A u hA hu
  have ht := Occ35.anchored_deficit_tangent (k+1) (ρ:=(1/4:ℝ)) (g:=(3/4:ℝ))
    (a:=A) (m:=u) (z:=anchorPoint) (by positivity) (by norm_num) hu.2
    (by norm_num [anchorPoint,deficitCap]) hd
  change _ ≤ _ + L * _
  change _ ≤ _ + L * _ at ht
  have he : (3/4:ℝ)*anchorPoint = deficitCap := by unfold anchorPoint; ring
  rw [he] at ht
  linarith only [ht]

end Feedback.OccTrace
