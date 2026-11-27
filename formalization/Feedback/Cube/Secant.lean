import Feedback.Cube.Cover
import Feedback.Cube.Interval
import Mathlib.Tactic

/-! Sound centered enclosures by *finite* coordinate differences. Extrema
can have kinks, including at box faces. No derivative at a kink is used. -/
namespace Feedback.Cube
open CubeCover (Point Axis Box AgreeOff)
open Feedback.Cube.Interval
noncomputable section

structure Jet where
  v : Interval
  d : Axis → Interval

def gridBox (b : CubeCover.Interval) : Interval := ⟨b.lo,b.hi⟩
def coverBounds (i : Interval) : CubeCover.Interval := ⟨i.lo,i.hi⟩

structure Sound (b : Box) (f : Point → ℝ) (x : Jet) : Prop where
  range : ∀ p, b.Contains p → x.v.Contains (f p)
  slope : ∀ i p q, b.Contains p → b.Contains q → AgreeOff i p q →
    ∃ d, (x.d i).Contains d ∧ f q - f p = d*(q.coord i-p.coord i)

theorem Sound.centered {b : Box} {f : Point → ℝ} {x : Jet} (hx : Sound b f x)
    {u : ℝ} (hu : f b.center ≤ u) (p : Point) (hp : b.Contains p) :
    f p ≤ u + CubeCover.centeredTerm (coverBounds (x.d .z)) b.z +
      CubeCover.centeredTerm (coverBounds (x.d .u)) b.u +
      CubeCover.centeredTerm (coverBounds (x.d .v)) b.v :=
  by
    apply CubeCover.centered_upper f b (fun i => coverBounds (x.d i)) _ u hu p hp
    intro i a b' ha hb hag
    obtain ⟨d,hd,eqn⟩ := hx.slope i a b' ha hb hag
    refine ⟨d,?_,eqn⟩
    change ((x.d i).lo : ℝ) / (1099511627776 : ℝ) ≤ d ∧ d ≤ ((x.d i).hi : ℝ) / (1099511627776 : ℝ)
    exact hd

namespace Jet
def constant (v : Interval) : Jet := ⟨v, fun _ => ⟨0,0⟩⟩
def coordinate (b : Box) (j : Axis) : Jet :=
  ⟨gridBox (b.coord j), fun i => if i = j then literal 1 1 else ⟨0,0⟩⟩
def add (x y : Jet) : Jet := ⟨x.v.add y.v, fun i => (x.d i).add (y.d i)⟩
def sub (x y : Jet) : Jet := ⟨x.v.sub y.v, fun i => (x.d i).sub (y.d i)⟩
def mul (x y : Jet) : Jet :=
  ⟨x.v.mul y.v, fun i => ((x.d i).mul y.v).add (x.v.mul (y.d i))⟩
def div (x y : Jet) : Jet :=
  let v := x.v.div y.v
  ⟨v, fun i => ((x.d i).sub (v.mul (y.d i))).div y.v⟩
def sq (x : Jet) : Jet :=
  ⟨x.v.square, fun i => ((literal 2 1).mul x.v).mul (x.d i)⟩
def minimum (x y : Jet) : Jet :=
  if x.v.hi ≤ y.v.lo then x else if y.v.hi ≤ x.v.lo then y else
    ⟨x.v.minimum y.v, fun i => (x.d i).hull (y.d i)⟩
def pos (x : Jet) : Jet :=
  if 0 ≤ x.v.lo then x else if x.v.hi ≤ 0 then constant ⟨0,0⟩ else
    ⟨x.v.positive, fun i => (⟨0,0⟩ : Interval).hull (x.d i)⟩
end Jet

private theorem zero_mem : (⟨0,0⟩ : Interval).Contains 0 := by
  norm_num [Contains,Interval.value]

theorem sound_const (b : Box) {v : Interval} {a : ℝ} (ha : v.Contains a) :
    Sound b (fun _ => a) (Jet.constant v) :=
  ⟨fun _ _ => ha, fun _ _ _ _ _ _ => ⟨0,zero_mem,by ring⟩⟩

theorem sound_coordinate (b : Box) (j : Axis) :
    Sound b (fun p => p.coord j) (Jet.coordinate b j) := by
  constructor
  · intro p hp
    cases j with
    | z => exact hp.1
    | u => exact hp.2.1
    | v => exact hp.2.2
  · intro i p q _ _ hag
    by_cases h : i = j
    · subst j
      refine ⟨1,?_,by ring⟩
      simpa [Jet.coordinate] using literal_sound 1 1 (by norm_num)
    · have he : p.coord j = q.coord j := by
        cases i <;> cases j <;> simp_all [AgreeOff, CubeCover.Point.coord]
      exact ⟨0,by simpa [Jet.coordinate,h] using zero_mem, by rw [he]; ring⟩

variable {b : Box} {f g : Point → ℝ} {x y : Jet}

theorem sound_add (hf : Sound b f x) (hg : Sound b g y) :
    Sound b (fun p => f p + g p) (x.add y) := by
  refine ⟨fun p hp => add_sound (hf.range p hp) (hg.range p hp), ?_⟩
  intro i p q hp hq hd
  obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hd
  obtain ⟨d,hd,hdg⟩ := hg.slope i p q hp hq hd
  exact ⟨c+d,add_sound hc hd,by linarith only [hcf,hdg]⟩

theorem sound_sub (hf : Sound b f x) (hg : Sound b g y) :
    Sound b (fun p => f p - g p) (x.sub y) := by
  refine ⟨fun p hp => sub_sound (hf.range p hp) (hg.range p hp), ?_⟩
  intro i p q hp hq hd
  obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hd
  obtain ⟨d,hd,hdg⟩ := hg.slope i p q hp hq hd
  exact ⟨c-d,sub_sound hc hd,by linarith only [hcf,hdg]⟩

theorem sound_mul (hf : Sound b f x) (hg : Sound b g y) :
    Sound b (fun p => f p * g p) (x.mul y) := by
  refine ⟨fun p hp => mul_sound (hf.range p hp) (hg.range p hp), ?_⟩
  intro i p q hp hq hag
  obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hag
  obtain ⟨d,hd,hdg⟩ := hg.slope i p q hp hq hag
  refine ⟨c*g q+f p*d,add_sound (mul_sound hc (hg.range q hq)) (mul_sound (hf.range p hp) hd),?_⟩
  linear_combination g q*hcf + f p*hdg

theorem sound_div (hf : Sound b f x) (hg : Sound b g y) (hy : 0 < y.v.lo) :
    Sound b (fun p => f p / g p) (x.div y) := by
  have hv p hp := div_sound hy (hf.range p hp) (hg.range p hp)
  refine ⟨hv,?_⟩
  intro i p q hp hq hag
  obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hag
  obtain ⟨d,hd,hdg⟩ := hg.slope i p q hp hq hag
  have hlow : 0 < value y.v.lo := by unfold value scale; positivity
  have hgp := (hlow.trans_le (hg.range p hp).1).ne'
  have hgq := (hlow.trans_le (hg.range q hq).1).ne'
  refine ⟨(c-(f p/g p)*d)/g q,div_sound hy (sub_sound hc (mul_sound (hv p hp) hd))
    (hg.range q hq),?_⟩
  field_simp
  linear_combination g p*hcf - f p*hdg

theorem sound_sq (hf : Sound b f x) : Sound b (fun p => (f p)^2) x.sq := by
  refine ⟨fun p hp => square_sound (hf.range p hp),?_⟩
  intro i p q hp hq hag
  obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hag
  have hmean : x.v.Contains ((f p+f q)/2) :=
    ⟨by linarith only [(hf.range p hp).1,(hf.range q hq).1],
     by linarith only [(hf.range p hp).2,(hf.range q hq).2]⟩
  have h2 : (literal 2 1).Contains 2 := by simpa using literal_sound 2 1 (by norm_num)
  exact ⟨2*((f p+f q)/2)*c,mul_sound (mul_sound h2 hmean) hc,by linear_combination (f p+f q)*hcf⟩

private theorem extrema_delta (a b c d : ℝ) :
    min (a-c) (b-d) ≤ min a b-min c d ∧ min a b-min c d ≤ max (a-c) (b-d) := by
  rcases le_total a b with h | h <;> rcases le_total c d with k | k <;>
    simp only [min_eq_left h, min_eq_right h, min_eq_left k, min_eq_right k] <;>
    constructor <;> first | exact min_le_left _ _ | exact min_le_right _ _ |
      exact le_max_left _ _ | exact le_max_right _ _ |
      linarith only [min_le_left (a-c) (b-d), min_le_right (a-c) (b-d),
        le_max_left (a-c) (b-d), le_max_right (a-c) (b-d),h,k]

private theorem enclosed_secant {lo hi c d D v : ℝ} (hc : lo ≤ c ∧ c ≤ hi)
    (hd : lo ≤ d ∧ d ≤ hi) (hv : min (c*D) (d*D) ≤ v ∧ v ≤ max (c*D) (d*D)) :
    ∃ e, (lo ≤ e ∧ e ≤ hi) ∧ v = e*D := by
  rcases lt_trichotomy D 0 with h | h | h
  · have hl : hi*D ≤ v := (le_min (mul_le_mul_of_nonpos_right hc.2 h.le)
        (mul_le_mul_of_nonpos_right hd.2 h.le)).trans hv.1
    have hu : v ≤ lo*D := hv.2.trans <| max_le (mul_le_mul_of_nonpos_right hc.1 h.le)
        (mul_le_mul_of_nonpos_right hd.1 h.le)
    exact ⟨v/D,⟨(le_div_iff_of_neg h).2 hu,(div_le_iff_of_neg h).2 hl⟩,
      (div_mul_cancel₀ v h.ne).symm⟩
  · subst D
    simp only [mul_zero,min_self,max_self] at hv
    exact ⟨c,hc,by simpa only [mul_zero] using le_antisymm hv.2 hv.1⟩
  · have hl : lo*D ≤ v := (le_min (mul_le_mul_of_nonneg_right hc.1 h.le)
        (mul_le_mul_of_nonneg_right hd.1 h.le)).trans hv.1
    have hu : v ≤ hi*D := hv.2.trans <| max_le (mul_le_mul_of_nonneg_right hc.2 h.le)
        (mul_le_mul_of_nonneg_right hd.2 h.le)
    exact ⟨v/D,⟨(le_div_iff₀ h).2 hl,(div_le_iff₀ h).2 hu⟩,
      (div_mul_cancel₀ v h.ne').symm⟩

theorem sound_minimum (hf : Sound b f x) (hg : Sound b g y) :
    Sound b (fun p => min (f p) (g p)) (x.minimum y) := by
  unfold Jet.minimum
  split_ifs with h k
  · have eqn p hp : min (f p) (g p) = f p := min_eq_left <|
      (hf.range p hp).2.trans ((value_mono h).trans (hg.range p hp).1)
    exact ⟨fun p hp => by rw [eqn p hp]; exact hf.range p hp,
      fun i p q hp hq hag => by simpa only [eqn q hq,eqn p hp] using hf.slope i p q hp hq hag⟩
  · have eqn p hp : min (f p) (g p) = g p := min_eq_right <|
      (hg.range p hp).2.trans ((value_mono k).trans (hf.range p hp).1)
    exact ⟨fun p hp => by rw [eqn p hp]; exact hg.range p hp,
      fun i p q hp hq hag => by simpa only [eqn q hq,eqn p hp] using hg.slope i p q hp hq hag⟩
  · refine ⟨fun p hp => minimum_sound (hf.range p hp) (hg.range p hp),?_⟩
    intro i p q hp hq hag
    obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hag
    obtain ⟨d,hd,hdg⟩ := hg.slope i p q hp hq hag
    have hdif := extrema_delta (f q) (g q) (f p) (g p)
    rw [hcf,hdg] at hdif
    exact enclosed_secant (hull_left _ hc) (hull_right _ hd) hdif

theorem sound_pos (hf : Sound b f x) :
    Sound b (fun p => max (f p) 0) x.pos := by
  unfold Jet.pos
  split_ifs with h k
  · have eqn p hp : max (f p) 0 = f p := max_eq_left <|
      (show 0 ≤ value x.v.lo by unfold value scale; positivity).trans (hf.range p hp).1
    exact ⟨fun p hp => by rw [eqn p hp]; exact hf.range p hp,
      fun i p q hp hq hag => by simpa only [eqn q hq,eqn p hp] using hf.slope i p q hp hq hag⟩
  · have eqn p hp : max (f p) 0 = 0 := max_eq_right <| (hf.range p hp).2.trans
      (by unfold value scale; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast k) (by norm_num))
    exact ⟨fun p hp => by rw [eqn p hp]; exact zero_mem,
      fun _ p q hp hq _ => ⟨0,zero_mem, by simp [eqn p hp,eqn q hq]⟩⟩
  · refine ⟨fun p hp => ?_,?_⟩
    · simpa only [max_comm] using positive_sound (hf.range p hp)
    intro i p q hp hq hag
    obtain ⟨c,hc,hcf⟩ := hf.slope i p q hp hq hag
    have hdiff : min 0 (f q-f p) ≤ max (f q) 0-max (f p) 0 ∧
        max (f q) 0-max (f p) 0 ≤ max 0 (f q-f p) := by
      rcases le_total (f p) 0 with h₁ | h₁ <;> rcases le_total (f q) 0 with h₂ | h₂ <;>
        simp only [max_eq_left h₁,max_eq_right h₁,max_eq_left h₂,max_eq_right h₂] <;>
        constructor <;> linarith only [min_le_left (0:ℝ) (f q-f p), min_le_right (0:ℝ) (f q-f p),
          le_max_left (0:ℝ) (f q-f p), le_max_right (0:ℝ) (f q-f p), h₁,h₂]
    rw [hcf] at hdiff
    apply enclosed_secant (hull_left (x.d i) zero_mem) (hull_right _ hc)
    simpa only [zero_mul] using hdiff

end
end Feedback.Cube
