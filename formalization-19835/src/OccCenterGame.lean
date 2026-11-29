import OccCenterDeficit
import OccTraceBackward

/-! Payoffs of the same two matrices at an actual, padded run are
bounded signals. The rounded center estimate can be used in both
directions on the same column. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

variable {m n K T D : ℕ} {h s value : ℝ}

/-- Sharply averaged column deficit along a failed run at observation time
`t`. The cap on the best-column deficit is an integrated hypothesis. -/
theorem actual_delayed_center_deficit (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hK : 0 < K)
    (hs : 0 < s) (hs' : s ≤ 1/2) (t k : ℕ) (M W : LagKernel)
    (hM : IsAverage M) (hW : IsAverage W) {ν err u₀ e L : ℝ} (hL : 0 ≤ L)
    (htrack : ∀ A : Fin m → ℝ, (∀ i, 0 ≤ A i ∧ A i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) A - (rowPay z.anchor A/4 +
        (3/4)*W (fun l => rowPay (pastQ z init t l) A) d)| ≤ ν)
    (hwinner : ∀ f : Signal, UnitSignal f → ∀ d,
      W^[k+1] f d ≤ 1-(1-W f d)^(k+1)+err)
    (htangent : ∀ A u : ℝ, 0 ≤ A → u ∈ Set.Icc 0 1 →
      A/4+(3/4)*(1-(1-u)^(k+1)) ≤ (3/4)*(1-(1-u₀)^(k+1)) +
        L * (A/4+(3/4)*u-e))
    (hcap : M (pastEta z t) 0+ν ≤ e) :
    delayed M W (pastBest z t) k (fun p => 1-colPay z.C (pastX z t p.2) p.1) 0 ≤
      (3/4)*(1-(1-u₀)^(k+1))+ν+(3/4)*err := by
  let a := fun j => 1-colPay z.C z.anchor j
  let X := fun p : Fin n × ℕ => 1-colPay z.C (pastX z t p.2) p.1
  let Q := fun p : Fin n × ℕ => 1-colPay z.C (pastQ z init t p.2) p.1
  have hp (r : Fin m → ℝ) (hr : isRowMix r) (j : Fin n) :
      colPay z.C r j ∈ Set.Icc 0 1 :=
    rowPay_bounds _ _ hr (fun i => z.Cunit i j)
  have hd (r : Fin m → ℝ) (hr : isRowMix r) (j : Fin n) :
      1-colPay z.C r j ∈ Set.Icc 0 1 := by
    obtain ⟨hlo,hhi⟩ := hp r hr j
    constructor <;> linarith
  have hQ (p : Fin n × ℕ) : Q p ∈ Set.Icc 0 1 :=
    hd _ (pastQ_mix z init hinit hs hs' t p.2) p.1
  have track (i : Fin n) (d : ℕ) :
      |X (i,d) - (a i/4 + (3/4)*W (fun b => Q (i,b)) d)| ≤ ν := by
    have hu : Bounded (fun l => colPay z.C (pastQ z init t l) i) :=
      b_unit fun l => hp _ (pastQ_mix z init hinit hs hs' t l) i
    have hcomp := hW.sub (b_const 1) hu d
    rw [hW.const] at hcomp
    have ht := htrack (fun r => z.C r i) (fun r => z.Cunit r i) d
    change |colPay z.C (pastX z t d) i - (colPay z.C z.anchor i / 4 +
      (3/4)*W (fun l => colPay z.C (pastQ z init t l) i) d)| ≤ ν at ht
    dsimp only [X,a,Q]
    rw [hcomp, ← abs_neg]
    exact le_trans (le_of_eq (congrArg abs (by ring))) ht
  apply delayed_center_deficit M W hM hW (pastBest z t) a X Q (pastEta z t) k 0 hL
    (fun i => (hd _ z.anchorMix i).1) (fun p => hd _ (pastX_mix z hK t p.2) p.1)
    hQ (pastEta_range z hK t) _ _ (fun i => hwinner _ (fun d => hQ (i,d))) htangent hcap
  · intro i d
    linarith only [(abs_le.mp (track i d)).2]
  · intro d
    have hh := (abs_le.mp (track (pastBest z t d) d)).1
    change _ ≤ X (pastBest z t d,d)+ν
    linarith only [hh]

end Feedback.OccTrace
