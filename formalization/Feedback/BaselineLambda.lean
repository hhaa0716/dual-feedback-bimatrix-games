import Feedback.PaperGate

/-! The baseline head and tail potentials in the paper's reduced functional. -/
open Set
open scoped NNReal
noncomputable section
namespace Feedback.BaselineLambda

def θ (z : ℝ) : ℝ := min (1/2) (4*max (z-3/4) 0)
def θf (z : ℝ) : ℝ := θ z * paperGateFactor z
def ψ (v : ℝ) : ℝ := 1/4-v/40

private def clip (x : ℝ) := min 1 (max x 0)
private def ramp₁ (z : ℝ) := clip (8*(z-7/8))
private def ramp₂ (z v : ℝ) := 1 + clip (4*(v-z))

def gateCorrection (z v : ℝ) := paperGateFactor z / 128 * ramp₁ z * ramp₂ z v
def Λ (z v : ℝ) :=
  let f := paperGateFactor z
  f/8 + (3*(v+f*z) + max (v+f*z-2*f) 0 + 4*max (v-f*z) 0)/32
    - max (v-z) 0/8 - f*z/5 + gateCorrection z v

theorem correction_eq (z v : ℝ) :
    gateCorrection z v = paperGateFactor z/128 * min 1 (8 * max (z-7/8) 0) *
      (1 + min 1 (4 * max (v-z) 0)) := by
  unfold gateCorrection ramp₁ ramp₂ clip
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),mul_zero,mul_zero]

theorem lambda_continuous : Continuous (fun p : ℝ × ℝ => Λ p.1 p.2) := by
  have hf := paperGateFactor_lipschitz.continuous
  unfold Λ gateCorrection ramp₁ ramp₂ clip
  fun_prop

theorem psi_continuous : Continuous ψ := by unfold ψ; fun_prop

private theorem factor_lip (x y : ℝ) : |paperGateFactor x-paperGateFactor y| ≤ |x-y| := by
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using paperGateFactor_lipschitz.dist_le_mul x y

private theorem max_lip (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  have h := abs_le.mp (le_refl |x-y|)
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [h.1,h.2,abs_nonneg (x-y)]

private theorem clip_lip (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  have h := abs_le.mp (max_lip x y)
  simp only [clip,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [h.1,h.2,abs_nonneg (x-y)]

private theorem clip_range (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min (by norm_num) (le_max_right _ _), min_le_left _ _⟩

theorem theta_range (x : ℝ) : θ x ∈ Icc 0 (1/2) :=
  ⟨le_min (by norm_num) (mul_nonneg (by norm_num) (le_max_right _ _)),min_le_left _ _⟩

theorem theta_continuous : Continuous θ := by unfold θ; fun_prop
theorem thetaFactor_continuous : Continuous θf :=
  theta_continuous.mul paperGateFactor_lipschitz.continuous

theorem thetaFactor_range (x : ℝ) : θf x ∈ Icc 0 1 := by
  have a := theta_range x
  have b := paperGateFactor_range x
  unfold θf
  exact ⟨mul_nonneg a.1 (by linarith [b.1]), (mul_le_mul a.2 b.2 (by linarith [b.1])
    (by norm_num)).trans (by norm_num)⟩

private theorem theta_lip (x y : ℝ) : |θ x-θ y| ≤ 4*|x-y| := by
  have h := abs_le.mp (max_lip (x-3/4) (y-3/4))
  rw [show (x-3/4)-(y-3/4)=x-y by ring] at h
  simp only [θ,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [h.1,h.2,abs_nonneg (x-y)]

private theorem low_factor {x : ℝ} (hx : x ≤ 7/8) : θf x = θ x := by
  have h₁ : x-7/8 ≤ 0 := by linarith
  have h₂ : x-11/10 ≤ 0 := by linarith
  norm_num [θf,paperGateFactor,max_eq_right h₁,max_eq_right h₂]

private theorem high_factor {x : ℝ} (hx : 7/8 ≤ x) : θf x = paperGateFactor x / 2 := by
  have h := le_max_left (x-3/4) 0
  have h' : 1/2 ≤ 4*max (x-3/4) 0 := by linarith
  rw [θf,θ,min_eq_left h']; ring

theorem thetaFactor_lip (x y : ℝ) : |θf x-θf y| ≤ 4*|x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (θf x),abs_sub_comm x] using this y x (le_of_not_ge hxy)
  by_cases hy : y ≤ 7/8
  · rw [low_factor (hxy.trans hy),low_factor hy]; exact theta_lip x y
  by_cases hx : 7/8 ≤ x
  · rw [high_factor hx,high_factor (hx.trans hxy),←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [factor_lip x y, abs_nonneg (x-y)]
  have hx' := le_of_not_ge hx
  have hy' := le_of_not_ge hy
  have h₁ := theta_lip x (7/8)
  have h₂ := factor_lip (7/8) y
  have e : θ (7/8) = paperGateFactor (7/8)/2 := (low_factor le_rfl).symm.trans (high_factor le_rfl)
  have b := abs_sub_le (θ x) (θ (7/8)) (paperGateFactor y/2)
  rw [e,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  rw [e,abs_of_nonpos (sub_nonpos.mpr hx')] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hy')] at h₂
  rw [low_factor hx',high_factor hy',abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [h₁,h₂,b,hy']

theorem psi_abs {t : ℝ} (ht : t ∈ Icc (1/4:ℝ) 4) : |ψ t| ≤ 1/4 := by
  unfold ψ; exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem psi_lip (x y : ℝ) : |ψ x-ψ y| ≤ (1/40)*|x-y| := by
  rw [show ψ x-ψ y= -(x-y)/40 by unfold ψ; ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<40)]
  linarith

private theorem prod_delta {a a' b b' A B : ℝ} (ha : |a| ≤ A) (hb : |b'| ≤ B) :
    |a*b-a'*b'| ≤ A*|b-b'|+B*|a-a'| := by
  rw [show a*b-a'*b'=a*(b-b')+(a-a')*b' by ring]
  calc
    _ ≤ |a*(b-b')| + |(a-a')*b'| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,mul_comm B]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

private theorem ramp₁_lip (x y : ℝ) : |ramp₁ x-ramp₁ y| ≤ 8*|x-y| := by
  apply (clip_lip ..).trans
  rw [show 8*(x-7/8)-8*(y-7/8)=8*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]

private theorem ramp₂_lip (z z' v v' : ℝ) :
    |ramp₂ z v-ramp₂ z' v'| ≤ 4*(|z-z'|+|v-v'|) := by
  simp only [ramp₂,add_sub_add_left_eq_sub]
  apply (clip_lip ..).trans
  rw [show 4*(v-z)-4*(v'-z')=4*((v-v')-(z-z')) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [abs_sub (v-v') (z-z')]

private theorem small_lip (z z' v v' : ℝ) :
    |gateCorrection z v-gateCorrection z' v'| ≤ (3/10)*|z-z'|+(11/200)*|v-v'| := by
  let f := paperGateFactor
  have ra (x : ℝ) : ramp₁ x ∈ Icc 0 1 := clip_range _
  have rb (x y : ℝ) : ramp₂ x y ∈ Icc 1 2 := by
    obtain ⟨h,k⟩ := clip_range (4*(y-x))
    exact ⟨by dsimp [ramp₂]; linarith,by dsimp [ramp₂]; linarith⟩
  have fmag (x : ℝ) : |f x| ≤ 43/25 := by
    have h := paperGateFactor_range x
    rw [abs_of_nonneg (show 0 ≤ f x by linarith [h.1])]; exact h.2
  have aa := prod_delta (a := f z) (a' := f z') (b := ramp₁ z) (b' := ramp₁ z')
    (fmag z) (abs_le.mpr ⟨by linarith [(ra z').1],(ra z').2⟩ : |ramp₁ z'| ≤ 1)
  have ab : |f z*ramp₁ z| ≤ 43/25 := by
    rw [abs_mul]; simpa using mul_le_mul (fmag z)
      (abs_le.mpr ⟨by linarith [(ra z).1],(ra z).2⟩ : |ramp₁ z| ≤ 1) (abs_nonneg _) (by norm_num)
  have ac := prod_delta (a := f z*ramp₁ z) (a' := f z'*ramp₁ z')
    (b := ramp₂ z v) (b' := ramp₂ z' v') ab
    (abs_le.mpr ⟨by linarith [(rb z' v').1],(rb z' v').2⟩ : |ramp₂ z' v'| ≤ 2)
  rw [show gateCorrection z v-gateCorrection z' v'=(f z*ramp₁ z*ramp₂ z v-f z'*ramp₁ z'*ramp₂ z' v')/128 by
    unfold gateCorrection; dsimp only [f]; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<128)]
  have hf : |f z-f z'| ≤ |z-z'| := factor_lip _ _
  linarith only [aa,ac,hf,ramp₁_lip z z',ramp₂_lip z z' v v',abs_nonneg (z-z'),abs_nonneg (v-v')]

theorem lambda_abs {z v : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) (hv : v ∈ Icc (1/4:ℝ) 4) :
    |Λ z v| ≤ 5 := by
  let f := paperGateFactor z
  have hf := paperGateFactor_range z
  change f ∈ Icc 1 (43/25) at hf
  have hp : 0 ≤ f*z := mul_nonneg (by linarith [hf.1]) (by linarith [hz.1])
  have hp' : f*z ≤ (43/25)*4 := mul_le_mul hf.2 hz.2 (by linarith [hz.1]) (by norm_num)
  have r₁ : ramp₁ z ∈ Icc 0 1 := clip_range _
  have r₂ := clip_range (4*(v-z))
  have r₂a : 0 ≤ ramp₂ z v := by unfold ramp₂; linarith [r₂.1]
  have r₂b : ramp₂ z v ≤ 2 := by unfold ramp₂; linarith [r₂.2]
  have g : 0 ≤ f/128*ramp₁ z := mul_nonneg (by linarith [hf.1]) r₁.1
  have g' : f/128*ramp₁ z ≤ (43/25)/128 := by
    simpa using mul_le_mul (div_le_div_of_nonneg_right hf.2 (by norm_num : (0:ℝ) ≤ 128)) r₁.2 r₁.1 (by norm_num)
  have l₀ : 0 ≤ gateCorrection z v := mul_nonneg g r₂a
  have l₁ : gateCorrection z v ≤ (43/25)/128*2 := mul_le_mul g' r₂b r₂a (by norm_num)
  change |f/8 + (3*(v+f*z)+max (v+f*z-2*f) 0+4*max (v-f*z) 0)/32 -
    max (v-z) 0/8 - f*z/5 + gateCorrection z v| ≤ 5
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hf.1,hf.2,hz.1,hz.2,hv.1,hv.2,hp,hp',l₀,l₁]

theorem lambda_lip_coordinates {z z' v v' : ℝ}
    (_hz : z ∈ Icc (1/4:ℝ) 4) (hz' : z' ∈ Icc (1/4:ℝ) 4)
    (_hv : v ∈ Icc (1/4:ℝ) 4) (_hv' : v' ∈ Icc (1/4:ℝ) 4) :
    |Λ z v-Λ z' v'| ≤ (5151/1600)*|z-z'|+(69/160)*|v-v'| := by
  let f := paperGateFactor z
  let F := paperGateFactor z'
  have hf : |f-F| ≤ |z-z'| := factor_lip _ _
  have hf' := paperGateFactor_range z
  have hm : |f| ≤ 43/25 := abs_le.mpr ⟨by linarith [hf'.1],hf'.2⟩
  have hzm : |z'| ≤ 4 := abs_le.mpr ⟨by linarith [hz'.1],hz'.2⟩
  have hprod : |f*z-F*z'| ≤ (43/25+4)*|z-z'| := by
    linarith only [prod_delta (a' := F) (b := z) hm hzm,hf]
  have A := abs_le.mp hf
  have B := abs_le.mp hprod
  have V := abs_le.mp (le_refl |v-v'|)
  have Z := abs_le.mp (le_refl |z-z'|)
  have lift (x y X : ℝ) (lo : -X ≤ x-y) (hi : x-y ≤ X) :=
    abs_le.mp ((max_lip x y).trans (abs_le.mpr ⟨lo,hi⟩))
  have C := lift (v+f*z-2*f) (v'+F*z'-2*F) (|v-v'|+(43/25+4+2)*|z-z'|)
    (by linarith only [A.2,B.1,V.1]) (by linarith only [A.1,B.2,V.2])
  have D := lift (v-f*z) (v'-F*z') (|v-v'|+(43/25+4)*|z-z'|)
    (by linarith only [B.2,V.1]) (by linarith only [B.1,V.2])
  have E := lift (v-z) (v'-z') (|v-v'|+|z-z'|)
    (by linarith only [Z.2,V.1]) (by linarith only [Z.1,V.2])
  have G := abs_le.mp (small_lip z z' v v')
  change |(f/8 + (3*(v+f*z)+max (v+f*z-2*f) 0+4*max (v-f*z) 0)/32 -
    max (v-z) 0/8 - f*z/5 + gateCorrection z v) -
    (F/8 + (3*(v'+F*z')+max (v'+F*z'-2*F) 0+4*max (v'-F*z') 0)/32 -
    max (v'-z') 0/8 - F*z'/5 + gateCorrection z' v')| ≤ _
  exact abs_le.mpr ⟨by linarith only [A.1,B.1,B.2,V.1,C.1,D.1,E.2,G.1,abs_nonneg (z-z'),abs_nonneg (v-v')],
    by linarith only [A.2,B.1,B.2,V.2,C.2,D.2,E.1,G.2,abs_nonneg (z-z'),abs_nonneg (v-v')]⟩

theorem lambda_lip {z z' v v' : ℝ}
    (hz : z ∈ Icc (1/4:ℝ) 4) (hz' : z' ∈ Icc (1/4:ℝ) 4)
    (hv : v ∈ Icc (1/4:ℝ) 4) (hv' : v' ∈ Icc (1/4:ℝ) 4) :
    |Λ z v-Λ z' v'| ≤ 4*(|z-z'|+|v-v'|) := by
  linarith only [lambda_lip_coordinates hz hz' hv hv',abs_nonneg (z-z'),abs_nonneg (v-v')]

end Feedback.BaselineLambda
