import HostCost.HostActualRun
import HostCost.HostFilterPolynomial
import ResourceAudit.GameInputSize

/-! Actual operand charges of the outward execution, including input
preparation, both security games, comparisons, the selected finite filter
and copying the two output strategies. The polynomial below is independent
of the rectangular dimensions, payoffs and branch taken. -/

noncomputable section
namespace Feedback.HostFullExecution
open Polynomial HostExplicitInput HostInitialExecution HostEndpointCost HostSecurity HostOutput
open HostControl HostRoundPolynomial
variable {m n : ℕ} [NeZero m] [NeZero n]

def fullPolynomial : ℕ[X] :=
  lowPolynomial + filterBudget .long + (X+X+2)*(outputWidthPoly .long+2)^2+1

private theorem threshold_ticks (s : Source m n) (J : ℕ) (left : Oriented m n) (right : Flipped m n)
    (front out F : ℕ)
    (base : (prepare s).ticks + (security s.R).ticks +
      (security (fun j i => s.C i j)).ticks + (high (security s.R).value).ticks + 1 +
      (high (security (fun j i => s.C i j)).value).ticks + 1 ≤ front)
    (cross : (pack (col (security (fun j i => s.C i j)).value,col (security s.R).value)).ticks ≤ out)
    (rowCost : let r := left (prepare s).value (row (security s.R).value)
           r.ticks + (finish r.result).ticks ≤ F)
    (colCost : let r := right (prepare s).value (row (security (fun j i => s.C i j)).value)
           r.ticks + (finish (r.result.map Prod.swap)).ticks ≤ F)
    (budget : front+out+F ≤ J) :
    (solve (driver s left right)).ticks ≤ J := by
  unfold solve driver
  dsimp only
  split
  · change (prepare s).ticks + _ + _ + _ + 1 + _ + _ ≤ J
    dsimp only at rowCost
    omega
  · split
    · change (prepare s).ticks + _ + _ + _ + 1 + _ + 1 + _ + _ ≤ J
      dsimp only at colCost
      omega
    · exact ((Nat.add_le_add base cross).trans (by omega))

omit [NeZero m] [NeZero n] in
private theorem swapped_fits {p : Option (Pair n m)} {B : ℕ}
    (h : ∀ z, p=some z → Between z B) :
    ∀ z, p.map Prod.swap=some z → Between z B := by
  intro z hz
  cases hp : p with
  | none => simp [hp] at hz
  | some v =>
    have he : v.swap=z := by simpa only [hp, Option.map_some, Option.some.injEq] using hz
    subst z
    exact ⟨(h v hp).2, (h v hp).1⟩

theorem run_ticks (s : Source m n) (hs : Admissible s) (J : ℕ)
    (wh : Width s J) (hm : m ≤ J) (hn : n ≤ J) :
    (run s).ticks ≤ fullPolynomial.eval J := by
  let f := (prepare s).value
  let a := security s.R
  let b := security (fun j i => s.C i j)
  let c := Clock.long
  let B := driverWidth c J
  let output := (outputWidthPoly c).eval J
  let F := (filterBudget c).eval J + (J+J+2)*(output+2)^2+1
  have ha := security_bounds s.R J J hs.hR wh.row hm hn
  have hb := security_bounds (fun j i => s.C i j) J J (fun j i => hs.hC i j)
    (fun j i => wh.col i j) hn hm
  have hcost := prepare_width s J wh
  have count : m*n+m*n ≤ 2*J*J :=
    (Nat.add_le_add (Nat.mul_le_mul hm hn) (Nat.mul_le_mul hm hn)).trans_eq (by ring)
  have start : (prepare s).ticks ≤ 3*(2*J*J)*(J*(2*J*J+1)+2)^2 := hcost.1.trans (by gcongr)
  have caps := driver_width_caps c hm hn
  have hB : basis J K ≤ B := (strategy_mono (show J ≤ 2*J by omega)).trans caps.2.2.1
  have fits {d : ℕ} {x : Strategy d} (h : Fits x (basis J K)) :
      HostPhysicalRound.StrategyOK B x := ⟨h.1, h.2.trans (pow_le_pow_right₀ (by decide) hB)⟩
  have hDpos : 0 < (f.den : ℤ) := by exact_mod_cast (prepare_exact s).1
  have hDnat : f.den ≤ 2^B := hcost.2.trans (Nat.pow_le_pow_right (by decide) caps.2.2.2)
  have hD : (f.den:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hDnat
  obtain ⟨hR,hC⟩ := prepare_unit s hs
  have hL := filter_resources c f.R f.C f.den (row a.value) J hm hn (fits ha.2.1)
    hDpos hD hR hC
  have hS := filter_resources c (fun j i => f.C i j) (fun j i => f.R i j) f.den
    (row b.value) J hn hm (fits hb.2.1) hDpos hD (fun j i => hC i j) (fun j i => hR i j)
  let lr := left f (row a.value)
  let rr := right f (row b.value)
  have hlf : (finish lr.result).ticks ≤ (J+J+2)*(output+2)^2+1 :=
    (finish_ticks _ output hL.1).trans (by gcongr)
  have hrf : (finish (rr.result.map Prod.swap)).ticks ≤ (J+J+2)*(output+2)^2+1 :=
    (finish_ticks _ output (swapped_fits hS.1)).trans (by gcongr)
  have lbudget : lr.ticks+(finish lr.result).ticks ≤ F :=
    (Nat.add_le_add hL.2.2 hlf).trans_eq (Nat.add_assoc ..).symm
  have rbudget : rr.ticks+(finish (rr.result.map Prod.swap)).ticks ≤ F :=
    (Nat.add_le_add hS.2.2 hrf).trans_eq (Nat.add_assoc ..).symm
  let O := ApproximateEncodedOracle.oraclePolynomial J J 52 K
  let G := 3*(upperSize J J K+32+2)^2+1
  let front := 3*(2*J*J)*(J*(2*J*J+1)+2)^2+2*O+2*G+2
  let cross := (J+J+2)*(basis J K+2)^2
  apply threshold_ticks s _ left right front cross F
  · have h₁ : a.ticks ≤ O := ha.1
    have h₂ : b.ticks ≤ O := hb.1
    have g₁ : (high a.value).ticks ≤ G := ha.2.2.2
    have g₂ : (high b.value).ticks ≤ G := hb.2.2.2
    change (prepare s).ticks + a.ticks + b.ticks + (high a.value).ticks + 1 +
      (high b.value).ticks+1 ≤ front
    dsimp only [front]
    omega
  · exact (pack_ticks _ (basis J K) ⟨hb.2.2.1,ha.2.2.1⟩).trans (by dsimp only [cross]; gcongr)
  · exact lbudget
  · exact rbudget
  · simp only [fullPolynomial, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one,
      lowPolynomial_eval, lowFormula, ApproximateOraclePolynomial.formula_nat]
    dsimp only [front,cross,F,output,O,G,c]
    omega

/-- The bound parameter is now the length of the actual encoded game.
Both dimensions and both tables' coefficient widths follow from its bits. -/
theorem encoded_ticks (s : Source m n) (hs : Admissible s) :
    (run s).ticks ≤ fullPolynomial.eval (GameInputSize.encode s.R s.C).length := by
  obtain ⟨hm,hn,hb⟩ := GameInputSize.bounds s.R s.C
  obtain ⟨hr,hc⟩ := GameInputSize.fits s.R s.C
  have canonical {b : ℕ} {q : ℚ} (h : EndpointEncoding.Bits b q) :
      q.num.natAbs ≤ 2^b ∧ q.den ≤ 2^b := by
    obtain ⟨h₁,h₂⟩ := h.canonical
    rw [← Int.natCast_natAbs] at h₁
    exact ⟨by exact_mod_cast h₁,h₂⟩
  exact run_ticks s hs _ ⟨fun i j => canonical ((hr i j).mono hb),
    fun i j => canonical ((hc i j).mono hb)⟩ hm hn

#print axioms run_ticks
#print axioms encoded_ticks

end Feedback.HostFullExecution
