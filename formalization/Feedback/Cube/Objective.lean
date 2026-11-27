import Feedback.ErrorLedger
import Feedback.TailFunctional
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The real objective for the final 0.198515 cube

The constants and all finite sums below are the real functions corresponding to
the two acceptance gains and the uncorrected value in the integer verifier.
This file defines that objective; an inequality for every point of the cube is
a separate statement.
-/

namespace Feedback.Cube

noncomputable section
open scoped BigOperators

def posPart (x : ℝ) : ℝ := max 0 x

def gate (z : ℝ) : ℝ :=
  min (43/25) (1 + posPart (z - 7/8) - 7/20 * posPart (z - 11/10))

def target : ℝ := 39703/200000

def lossFactor : ℝ := 158812/801485

def weightFactor : ℝ := 1122079/1123564

theorem target_factors :
    lossFactor = 4/5 * (target / (1-target)) ∧
    weightFactor = (7/4) / (2 - target / (1-target)) := by
  norm_num [lossFactor, weightFactor, target]

theorem variance_denominator_pos : 0 < 1 - 5 * ErrorLedger.B .long := by
  norm_num [ErrorLedger.B]

theorem gate_bounds (z : ℝ) : 1 ≤ gate z ∧ gate z ≤ 43/25 := by
  have h : posPart (z - 11/10) ≤ posPart (z - 7/8) :=
    max_le_max_left 0 (by linarith)
  have h' : 0 ≤ posPart (z - 11/10) := le_max_left _ _
  exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem gate_eq_one {z : ℝ} (hz : z ≤ 7/8) : gate z = 1 := by
  have h : z - 11/10 ≤ 0 := by linarith
  norm_num [gate, posPart, max_eq_left (sub_nonpos.mpr hz), max_eq_left h]

/-- Composite trapezoidal upper bound for the positive part of the affine
    chord with endpoint values a and b. The interior indices are 1,...,23. -/
def trapezoid24 (a b : ℝ) : ℝ :=
  (posPart a + posPart b)/384 +
    ∑ i : Fin 23,
      posPart (((23 - (i.val : ℝ))/24)*a + (((i.val : ℝ)+1)/24)*b)/192

def tailRatio (u v : ℝ) : ℝ := min (1/4) (posPart (v-u)/(4*v))

def tailK (w : ℝ) : ℝ := w*(2-3*w) * (25000/49497)

def tailBound (u v : ℝ) : ℝ :=
  let w := tailRatio u v
  let k := tailK w
  posPart (v-u)^2 * ((1+w)^2 + (1-4*w)*(1+k)) /
    (64*((1-w)^2 - w^2*k))

theorem tailRatio_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    tailRatio u v = max (v-u) 0 / (4*v) := by
  unfold tailRatio posPart
  rw [max_comm]
  apply min_eq_right
  apply (div_le_iff₀ (by positivity)).mpr
  apply max_le <;> linarith

theorem tailK_eq (w : ℝ) :
    tailK w = Feedback.tailK w (16499/100000) := by
  unfold tailK Feedback.tailK
  ring

theorem tailDenominator_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    let w := tailRatio u v
    1/2 < (1-w)^2 - w^2 * tailK w := by
  have hn : 0 ≤ tailRatio u v := by
    rw [tailRatio_eq hu hv]
    exact div_nonneg (le_max_right _ _) (by positivity)
  have hh : tailRatio u v ≤ 1/4 := min_le_left _ _
  simpa only [tailK_eq, Feedback.tailDen] using
    (Feedback.tail_den_bounds hn hh (by norm_num : (4:ℝ)/25 ≤ 16499/100000)).2.2

/-- The previously proved supremum over actual tail profiles lies below the
    exact real expression used by this cube, including the clipped ratio. -/
theorem tailGains_le_tailBound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    sSup (Feedback.tailGains u v (16499/100000)) ≤ tailBound u v := by
  simpa only [tailBound, tailRatio_eq hu hv, posPart, max_comm 0 (v-u),
    tailK_eq, Feedback.tailDen] using
    Feedback.tailGains_sup_bound hu hv (by norm_num : (4:ℝ)/25 ≤ 16499/100000)

def headAndTail (z u v : ℝ) : ℝ :=
  let f := gate z
  let a := (v+f*u-2*f)/2
  let b := (v-f*u)/2
  f*u/8-v/8 +
    (3*(v+f*u)^2 + posPart (v+f*u-2*f)^2 - 4*posPart (v-f*u)^2)/(64*f) +
    trapezoid24 a b + tailBound u v - f*u^2/10 - v^2/10

def headPotential (z v : ℝ) : ℝ :=
  -(85497/2000000)*(z-v) - 13913/10000000 - (31323/10000000)*(z-1) +
  (227179/5000000)*posPart (z-1) + (39973/2500000)*posPart (z-5/4) +
  (69119/10000000)*posPart (v-1) - (543551/10000000)*posPart (v-5/4)

def hingeDifference (v t : ℝ) : ℝ :=
  (posPart (v-t+1/4))^2 - (posPart (v-t-1/4))^2

def tailPotential (v : ℝ) : ℝ :=
  41593/2500000 + 120799/10000000*(v-1) - 2633/500000*hingeDifference v 1 -
  2633/2000000*hingeDifference v (5/4) - 17653/2500000*hingeDifference v (3/2)

def headMultiplier (z v : ℝ) : ℝ :=
  let f := gate z
  f/8 + (3*(v+f*z) + posPart (v+f*z-2*f) + 4*posPart (v-f*z))/32 -
    posPart (v-z)/8 - f*z/5 +
    f/128 * min 1 (8*posPart (z-7/8)) * (1+min 1 (4*posPart (v-z))) +
    headPotential z v

def tailMultiplier (v : ℝ) : ℝ := 1/8 - v/80 + tailPotential v

def generalVariance (z : ℝ) : ℝ :=
  5/1536 * gate z * (1 - min (1/2) (4*posPart (z-3/4)))^2

def smallVariance (u v : ℝ) : ℝ := 5/162 * (posPart ((u+v)/2-1/4))^3

def headVariance (z u v : ℝ) : ℝ :=
  if z ≤ 3/4 ∧ u+v ≤ 2 then min (generalVariance z) (smallVariance u v)
  else generalVariance z

theorem generalVariance_low {z : ℝ} (hz : z ≤ 3/4) :
    generalVariance z = 5/1536 := by
  norm_num [generalVariance, gate_eq_one (by linarith : z ≤ 7/8),
    posPart, max_eq_left (sub_nonpos.mpr hz)]

theorem generalVariance_middle {z : ℝ} (hz : z ≤ 7/8) :
    generalVariance z = 5/1536 * (1-min (1/2) (4*posPart (z-3/4)))^2 := by
  simp only [generalVariance, gate_eq_one hz, mul_one]

theorem generalVariance_high {z : ℝ} (hz : 7/8 ≤ z) :
    generalVariance z = gate z * (5/6144) := by
  have hp : 0 ≤ z-3/4 := by linarith
  have hm : 1/2 ≤ 4*(z-3/4) := by linarith
  rw [generalVariance, posPart, max_eq_right hp, min_eq_left hm]
  ring

def baseWithVariance (z u v ev : ℝ) : ℝ :=
  let f := gate z
  headAndTail z u v - headMultiplier z v * (u-z) - tailMultiplier v * (z-v) +
    ev / (1 - 5*ErrorLedger.B .long) + ErrorLedger.A .long*(f*u+v)/2 +
    ErrorLedger.B .long*(f*u^2+v^2)/2

def baseValue (z u v : ℝ) : ℝ := baseWithVariance z u v (headVariance z u v)

theorem base_le_generalVariance (z u v : ℝ) :
    baseValue z u v ≤ baseWithVariance z u v (generalVariance z) := by
  have h : headVariance z u v ≤ generalVariance z := by
    unfold headVariance
    split_ifs
    · apply min_le_left
    · exact le_rfl
  unfold baseValue baseWithVariance
  dsimp only
  linarith [div_le_div_of_nonneg_right h variance_denominator_pos.le]

structure Panel where
  lowerA : ℝ
  upperA : ℝ
  lowerD : ℝ
  upperD : ℝ

def panel (z u v : ℝ) (j : Fin 32) : Panel :=
  let peak := 3/4 * gate z
  let span := peak*u
  let start := 3/8 * (v-gate z*u)
  let l := (j.val : ℝ)/32
  let r := ((j.val : ℝ)+1)/32
  ⟨max 0 (max (l*span/4) (peak-4*(1-l)*span)),
   min peak (min (4*r*span) (peak-(1-r)*span/4)),
   posPart (start+l*span), posPart (start+r*span)⟩

def restrictPanel (z radius : ℝ) (j : Fin 32) (p : Panel) : Panel :=
  let peak := 3/4 * gate z
  {p with lowerA := max p.lowerA (peak*((j.val : ℝ)/32)-radius),
          upperA := min p.upperA (peak*(((j.val : ℝ)+1)/32)+radius)}

def Panel.excessRow (p : Panel) : ℝ := posPart (p.lowerA - p.upperD)

def Panel.excessCol (p : Panel) : ℝ := posPart (p.lowerD - p.upperA)

def sumNormal (panels : Fin 32 → Panel) : ℝ :=
  ∑ j : Fin 32, max (panels j).excessRow (panels j).excessCol

def sumLow (panels : Fin 32 → Panel) : ℝ :=
  ∑ j : Fin 32, min (3/4*(panels j).lowerD) (5/4*(panels j).excessRow)

def sumHigh (panels : Fin 32 → Panel) : ℝ :=
  ∑ j : Fin 32, min (3/4*(panels j).lowerA) (5/4*(panels j).excessCol)

theorem restrictPanel_sums (z u v radius : ℝ) :
    let p := panel z u v
    let q := fun j => restrictPanel z radius j (p j)
    sumNormal p ≤ sumNormal q ∧ sumLow p ≤ sumLow q ∧ sumHigh p ≤ sumHigh q := by
  intro p q
  have ha (j : Fin 32) : (p j).lowerA ≤ (q j).lowerA := le_max_left _ _
  have hb (j : Fin 32) : (q j).upperA ≤ (p j).upperA := min_le_left _ _
  have hr (j : Fin 32) : (p j).excessRow ≤ (q j).excessRow :=
    max_le_max_left 0 (sub_le_sub_right (ha j) _)
  have hc (j : Fin 32) : (p j).excessCol ≤ (q j).excessCol :=
    max_le_max_left 0 (sub_le_sub_left (hb j) _)
  refine ⟨Finset.sum_le_sum (fun j _ => max_le_max (hr j) (hc j)), ?_, ?_⟩
  · exact Finset.sum_le_sum (fun j _ =>
      min_le_min le_rfl (mul_le_mul_of_nonneg_left (hr j) (by norm_num)))
  · exact Finset.sum_le_sum (fun j _ =>
      min_le_min (mul_le_mul_of_nonneg_left (ha j) (by norm_num))
        (mul_le_mul_of_nonneg_left (hc j) (by norm_num)))

def fallbackGain (z u v : ℝ) : ℝ :=
  let p := panel z u v
  u/48 * ((1-weightFactor)*sumNormal p +
    weightFactor*lossFactor*min (sumLow p) (sumHigh p))

def varianceCap (u : ℝ) : ℝ := 2/3 * posPart (u-1/4) * posPart (4-u)

def binStart : ℕ → ℝ
  | 0 => 0
  | 1 => 1/256
  | 2 => 1/128
  | 3 => 1/64
  | 4 => 1/32
  | _ => 1/16

def binEnd (u : ℝ) (i : Fin 6) : ℝ :=
  if i.val = 5 then varianceCap u else min (varianceCap u) (binStart (i.val+1))

def activeBins (u : ℝ) : Finset (Fin 6) :=
  Finset.univ.filter fun i => binStart i.val ≤ varianceCap u

theorem activeBins_nonempty (u : ℝ) : (activeBins u).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change 0 ≤ 2/3 * max 0 (u-1/4) * max 0 (4-u)
  positivity

/-- A variance value at a shared endpoint may use the lower-indexed bin. -/
def containingBin (x : ℝ) : Fin 6 :=
  if x ≤ 1/256 then 0 else if x ≤ 1/128 then 1 else if x ≤ 1/64 then 2
  else if x ≤ 1/32 then 3 else if x ≤ 1/16 then 4 else 5

theorem containingBin_bounds {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ varianceCap u) :
    binStart (containingBin x).val ≤ x ∧ x ≤ binEnd u (containingBin x) := by
  unfold containingBin
  split_ifs <;> norm_num [binStart, binEnd, le_min_iff] <;> grind

theorem containingBin_active {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ varianceCap u) :
    containingBin x ∈ activeBins u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (containingBin_bounds hx hu).1.trans hu⟩

def signedPanelMass (z u v : ℝ) : ℝ :=
  let f := gate z
  let start := 3/8*(v-f*u)
  let span := 3/4*f*u
  |4/9*((start+span)^2-(posPart start)^2)/f - f*u/4|

def binGain (z u v : ℝ) (i : Fin 6) : ℝ :=
  let f := gate z
  let d := binStart i.val
  let e := binEnd u i
  let radius := 9/8*f/u*Real.sqrt (e/6)
  let p := fun j => restrictPanel z radius j (panel z u v j)
  let curvature := 3/4*f*(1/5 - ErrorLedger.B .long)
  let oldVar := headVariance z u v / (1 - 5*ErrorLedger.B .long)
  let credit := (posPart (Real.sqrt (curvature*d)-Real.sqrt oldVar))^2
  let signedLo := posPart (signedPanelMass z u v - f*Real.sqrt (e/32))
  (1-weightFactor)*max (u/48*sumNormal p) signedLo +
    weightFactor*lossFactor*(u/48)*min (sumLow p) (sumHigh p) + credit

def binnedGain (z u v : ℝ) : ℝ :=
  (activeBins u).inf' (activeBins_nonempty u) (binGain z u v)

theorem binnedGain_le {z u v : ℝ} {i : Fin 6} (hi : binStart i.val ≤ varianceCap u) :
    binnedGain z u v ≤ binGain z u v i := by
  have hmem : i ∈ activeBins u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact Finset.inf'_le (binGain z u v) hmem

/-- Restriction increases the cost credited in each panel. The mass and
    square-completion terms can only add to that saving. -/
theorem fallbackGain_le_binGain {z u v : ℝ} (hu : 0 ≤ u) (i : Fin 6) :
    fallbackGain z u v ≤ binGain z u v i := by
  let f := gate z
  let e := binEnd u i
  let radius := 9/8*f/u*Real.sqrt (e/6)
  let p := panel z u v
  let q := fun j => restrictPanel z radius j (p j)
  let signedLo := posPart (signedPanelMass z u v - f*Real.sqrt (e/32))
  have hs := restrictPanel_sums z u v radius
  have hn : u/48*sumNormal p ≤ max (u/48*sumNormal q) signedLo :=
    (mul_le_mul_of_nonneg_left hs.1 (by positivity)).trans (le_max_left _ _)
  have hh : min (sumLow p) (sumHigh p) ≤ min (sumLow q) (sumHigh q) :=
    min_le_min hs.2.1 hs.2.2
  have hmain := add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num :
      0 ≤ 1-(1122079/1123564 : ℝ)))
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ weightFactor*lossFactor*(u/48) from
      mul_nonneg (by norm_num [weightFactor, lossFactor]) (by positivity)))
  unfold binGain
  dsimp only
  apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
  apply le_trans _ hmain
  unfold fallbackGain
  dsimp only
  change u/48*((1-weightFactor)*sumNormal p +
    weightFactor*lossFactor*min (sumLow p) (sumHigh p)) ≤
    (1-weightFactor)*(u/48*sumNormal p) +
    weightFactor*lossFactor*(u/48)*min (sumLow p) (sumHigh p)
  apply le_of_eq
  ring

theorem fallbackGain_le_binnedGain {z u v : ℝ} (hu : 0 ≤ u) :
    fallbackGain z u v ≤ binnedGain z u v := by
  apply Finset.le_inf'
  intro i _
  exact fallbackGain_le_binGain hu i

/-- The upper envelope before subtracting the time ledger. Acceptance may use
    either rigorous saving. Taking the larger saving implements both choices. -/
def finalObjective (z u v : ℝ) : ℝ :=
  baseValue z u v - max (fallbackGain z u v) (binnedGain z u v)

theorem finalObjective_eq_binned {z u v : ℝ} (hu : 0 ≤ u) :
    finalObjective z u v = baseValue z u v - binnedGain z u v := by
  rw [finalObjective, max_eq_right (fallbackGain_le_binnedGain hu)]

theorem finalObjective_le_fallback (z u v : ℝ) :
    finalObjective z u v ≤ baseValue z u v - fallbackGain z u v :=
  sub_le_sub_left (le_max_left _ _) _

theorem finalObjective_le_binned (z u v : ℝ) :
    finalObjective z u v ≤ baseValue z u v - binnedGain z u v :=
  sub_le_sub_left (le_max_right _ _) _

theorem fallbackGain_nonneg {z u v : ℝ} (hu : 0 ≤ u) : 0 ≤ fallbackGain z u v := by
  have hn : 0 ≤ sumNormal (panel z u v) :=
    Finset.sum_nonneg fun j _ => le_trans (le_max_left 0 _) (le_max_left _ _)
  have hl : 0 ≤ sumLow (panel z u v) := by
    apply Finset.sum_nonneg
    intro j _
    apply le_min
    · exact mul_nonneg (by norm_num) (le_max_left 0 _)
    · exact mul_nonneg (by norm_num) (le_max_left 0 _)
  have hh : 0 ≤ sumHigh (panel z u v) := by
    apply Finset.sum_nonneg
    intro j _
    apply le_min
    · exact mul_nonneg (by norm_num) (le_max_left 0 _)
    · exact mul_nonneg (by norm_num) (le_max_left 0 _)
  unfold fallbackGain
  dsimp only
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num [weightFactor]) hn)
      (mul_nonneg (by norm_num [weightFactor, lossFactor]) (le_min hl hh)))

theorem finalObjective_le_base {z u v : ℝ} (hu : 0 ≤ u) :
    finalObjective z u v ≤ baseValue z u v :=
  (finalObjective_le_fallback _ _ _).trans (sub_le_self _ (fallbackGain_nonneg hu))

theorem trapezoid24_nonpositive {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    trapezoid24 a b = 0 := by
  have h (i : Fin 23) :
      posPart (((23 - (i.val : ℝ))/24)*a + (((i.val : ℝ)+1)/24)*b) = 0 := by
    apply max_eq_left
    have hi : (i.val : ℝ) ≤ 23 := by exact_mod_cast i.isLt.le
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb)
  simp [trapezoid24, h, show posPart a = 0 from max_eq_left ha,
    show posPart b = 0 from max_eq_left hb]

theorem trapezoid24_nonnegative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    trapezoid24 a b = (a+b)/16 := by
  have h (i : Fin 23) :
      posPart (((23 - (i.val : ℝ))/24)*a + (((i.val : ℝ)+1)/24)*b) =
        ((23 - (i.val : ℝ))/24)*a + (((i.val : ℝ)+1)/24)*b := by
    apply max_eq_right
    have hi : (i.val : ℝ) ≤ 23 := by exact_mod_cast i.isLt.le
    positivity
  have hsum : ∑ i : Fin 23, (i.val : ℝ) = 253 := by
    exact_mod_cast (show (∑ i : Fin 23, i.val) = 253 by decide)
  calc
    trapezoid24 a b = (a+b)/384 +
        ∑ i : Fin 23, ((23*a+b)/(24*192) + (i.val : ℝ)*((b-a)/(24*192))) := by
      unfold trapezoid24
      rw [show posPart a = a from max_eq_right ha, show posPart b = b from max_eq_right hb]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [h]
      ring
    _ = (a+b)/16 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

/-- On the lower part of the diagonal all telescoping differences vanish,
    the positive-part quadrature is zero, and the head gate equals one. -/
theorem diagonal_base (t ev : ℝ) (ht : t ≤ 7/8) :
    baseWithVariance t t t ev =
      (-1/80 + ErrorLedger.B .long)*t^2 + ErrorLedger.A .long*t +
      ev/(1-5*ErrorLedger.B .long) := by
  have ha : (t + 1*t - 2*1)/2 ≤ 0 := by linarith
  have hb : (t - 1*t)/2 ≤ 0 := by linarith
  have hc : t + 1*t - 2*1 ≤ 0 := by linarith
  have h0 : posPart 0 = 0 := by norm_num [posPart]
  simp only [baseWithVariance, headAndTail, gate_eq_one ht, trapezoid24_nonpositive ha hb,
    show posPart (t + 1*t - 2*1) = 0 from max_eq_left hc, tailBound, sub_self,
    h0, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, mul_zero]
  simp only [one_mul, sub_self, h0]
  ring

/-- An exact continuum of checks for the real objective, independent of the
    search tree and of the two gain calculations. -/
theorem lowDiagonal_bound {t : ℝ} (hl : 1/4 ≤ t) (hh : t ≤ 7/8) :
    finalObjective t t t ≤ -1/1000000 := by
  apply (finalObjective_le_base (by linarith : 0 ≤ t)).trans
  unfold baseValue
  rw [diagonal_base t _ hh]
  by_cases h : t ≤ 3/4
  · have hsmall : headVariance t t t ≤ 5/162*(t-1/4)^3 := by
      have hs : t ≤ 3/4 ∧ t+t ≤ 2 := ⟨h, by linarith⟩
      have ha : (t+t)/2 - 1/4 = t-1/4 := by ring
      simpa only [headVariance, if_pos hs, smallVariance, ha, posPart,
        max_eq_right (sub_nonneg.mpr hl)] using
        (min_le_right (generalVariance t) (smallVariance t t))
    have hr := div_le_div_of_nonneg_right hsmall variance_denominator_pos.le
    norm_num [ErrorLedger.B, ErrorLedger.A] at hr ⊢
    have hsq := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
    have hcu := mul_nonneg (sq_nonneg (t-1/4)) (sub_nonneg.mpr h)
    nlinarith [hsq, hcu]
  · have hgen : headVariance t t t ≤ 5/1536 := by
      have hn : ¬(t ≤ 3/4 ∧ t+t ≤ 2) := fun hp => h hp.1
      rw [headVariance, if_neg hn, generalVariance, gate_eq_one hh]
      have ha : 0 ≤ min (1/2 : ℝ) (4*posPart (t-3/4)) :=
        le_min (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))
      have hb := min_le_left (1/2 : ℝ) (4*posPart (t-3/4))
      nlinarith [mul_nonneg ha (by linarith :
        0 ≤ 2 - min (1/2 : ℝ) (4*posPart (t-3/4)))]
    have hr := div_le_div_of_nonneg_right hgen variance_denominator_pos.le
    norm_num [ErrorLedger.B, ErrorLedger.A] at hr ⊢
    nlinarith [sq_nonneg (t-3/4)]

end
end Feedback.Cube
