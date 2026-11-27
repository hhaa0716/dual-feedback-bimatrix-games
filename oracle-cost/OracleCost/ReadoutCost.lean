import OracleCost.EncodedReadout
import Feedback.ApproximatePrimitives

/-! Charges for the four products and one addition in each step of
the signed rational dot product, evaluated on that step's actual operands. -/
namespace Feedback.EncodedReadout
open ApproximatePrimitives

def pushOps (e : Term) (r : ℤ × ℕ) : List Instruction :=
  [⟨.mul,r.1,e.den⟩,⟨.mul,r.2,e.weight⟩,⟨.mul,(r.2:ℤ)*e.weight,e.num⟩,
   ⟨.add,r.1*e.den,(r.2:ℤ)*e.weight*e.num⟩,⟨.mul,r.2,e.den⟩]

def metered : List Term → (ℤ × ℕ) × ℕ
  | [] => ((0,1),0)
  | e::es =>
    let r := metered es
    (push e r.1, r.2+traceCost (pushOps e r.1))

theorem metered_value (xs : List Term) : (metered xs).1 = read xs := by
  induction xs with
  | nil => rfl
  | cons e es ih => change push e (metered es).1 = push e (read es); rw [ih]

def width (n d w : ℕ) := n+1+w+d*(n+1)

private theorem bound_size (k d w : ℕ) :
    (k+1)*2^w*((2:ℕ)^d)^(k+1) ≤ 2^width k d w := by
  have hk : k+1 ≤ (2:ℕ)^(k+1) := (k+1).lt_two_pow_self.le
  calc
    _ ≤ 2^(k+1)*2^w*((2:ℕ)^d)^(k+1) := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; rfl

private theorem step_budget (es : List Term) (e : Term) (d w : ℕ)
    (h : ∀ x ∈ e::es, x.den ≤ 2^d ∧ x.num.natAbs ≤ 2^d ∧ x.weight.natAbs ≤ 2^w) :
    traceCost (pushOps e (read es)) ≤ 5*(width es.length d w+2)^2 := by
  let D := (2:ℕ)^d
  let W := (2:ℕ)^w
  let k := es.length
  have dpos : 0 < D := by dsimp [D]; positivity
  have wpos : 0 < W := by dsimp [W]; positivity
  have dpow : 0 < D^k := Nat.pow_pos dpos
  have hpow : 1 ≤ D^k := dpow
  obtain ⟨he,hn,hw⟩ := h e (.head _)
  obtain ⟨hd,ha⟩ := read_size es D W (fun x hx => h x (.tail _ hx))
  let M := (k+1)*W*(D^k*D)
  have hm : M ≤ 2^width k d w := by simpa [M,D,W,pow_succ] using bound_size k d w
  have bounds : D ≤ M ∧ W ≤ M ∧ D^k ≤ M ∧ k*W*D^k ≤ M ∧ D^k*W ≤ M ∧
      (k*W*D^k)*D ≤ M ∧ (D^k*W)*D ≤ M := by
    have hfac : 1 ≤ k+1 := Nat.succ_pos k
    have hW : 1 ≤ W := wpos
    have hD : 1 ≤ D := dpos
    dsimp only [M]
    constructor
    · calc D = 1*1*(1*D) := by ring
           _ ≤ _ := by gcongr
    constructor
    · calc W = 1*W*(1*1) := by ring
           _ ≤ _ := by gcongr
    constructor
    · calc D^k = 1*1*(D^k*1) := by ring
           _ ≤ _ := by gcongr
    constructor
    · calc k*W*D^k = k*W*(D^k*1) := by ring
           _ ≤ _ := by gcongr; omega
    constructor
    · calc D^k*W = 1*W*(D^k*1) := by ring
           _ ≤ _ := by gcongr
    constructor
    · calc k*W*D^k*D = k*W*(D^k*D) := by ring
           _ ≤ _ := by gcongr; omega
    · calc D^k*W*D = 1*W*(D^k*D) := by ring
           _ ≤ _ := by gcongr
  obtain ⟨bD,bW,bQ,bN,bWQ,bND,bWQD⟩ := bounds
  have hden := hd.trans (bQ.trans hm)
  have hnum := ha.trans (bN.trans hm)
  have hen := hn.trans (bD.trans hm)
  have hed := he.trans (bD.trans hm)
  have hew := hw.trans (bW.trans hm)
  have h1 := (Nat.mul_le_mul ha he).trans (bND.trans hm)
  have h2 := (Nat.mul_le_mul hd hw).trans (bWQ.trans hm)
  have h3 := (Nat.mul_le_mul (Nat.mul_le_mul hd hw) hn).trans (bWQD.trans hm)
  apply traceCostBound (pushOps e (read es)) (width k d w)
  intro i hi
  simp only [pushOps,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Int.natAbs_mul,Int.natAbs_natCast] <;> exact ⟨by assumption,by assumption⟩

theorem metered_cost (xs : List Term) (d w : ℕ)
    (h : ∀ e ∈ xs, e.den ≤ 2^d ∧ e.num.natAbs ≤ 2^d ∧ e.weight.natAbs ≤ 2^w) :
    (metered xs).2 ≤ 5*xs.length*(width xs.length d w+2)^2 := by
  induction xs with
  | nil => simp [metered]
  | cons e es ih =>
    have old := ih (fun x hx => h x (.tail _ hx))
    have step := step_budget es e d w h
    have mono : width es.length d w ≤ width (es.length+1) d w := by
      unfold width
      gcongr <;> omega
    have sq := Nat.pow_le_pow_left (Nat.add_le_add_right mono 2) 2
    change (metered es).2+traceCost (pushOps e (metered es).1) ≤ _
    rw [metered_value]
    calc
      _ ≤ 5*es.length*(width es.length d w+2)^2+5*(width es.length d w+2)^2 :=
        Nat.add_le_add old step
      _ = 5*(es.length+1)*(width es.length d w+2)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sq

end Feedback.EncodedReadout
