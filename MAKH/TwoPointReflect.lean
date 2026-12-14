module

public import MAKH.TwoPointOrder

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ


variable {A B : Matrix ι ι ℂ} {i : ι} {w K r p q t b l c : ℝ}

theorem reflection_cost (hK : 0 ≤ K) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hp' : p ≤ 1)
    (hl : 0 < l) (hb : 0 ≤ b) :
    cost K r p q t b l 1 (-2) 2 + cost K r p q t b l 0 0 0 + K*r*(r+0) ≤
      4*q+(2*K^2+7*K)*r := by
  unfold cost
  have h₁ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 4*K*r+2*K^2*r^2 by positivity)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p)
    (show t^2-4*t ≤ 0 by nlinarith)
  have h₃ : 0 ≤ (b/l)*p^2*t^2 := by positivity
  have h₄ := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith)
    (show 0 ≤ 2*K^2+3*K by positivity)
  linarith only [h₁,h₂,h₃,h₄]

theorem reflect (hK : 0 ≤ K) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hp' : p ≤ 1)
    (hl : 0 < l) (hb : 0 ≤ b) (hw : 0 < w) (hc : 1 ≤ c)
    (h : Contact i A B K r p q t b l c w) :
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(2*K^2+7*K)*r := by
  obtain ⟨H,G,U,V',_,_,hn,hx,hy,hd,hv⟩ := h
  have he := (radial_norm i).le
  have hj := (J_norm (radial i)).le.trans he
  have h₁ := hv (radial i) (-radial i) he ((norm_neg _).le.trans he)
  have h₂ := hv (J (radial i)) (J (radial i)) hj hj
  have h₃ := hd (radial i) (radial i) he he
  have hd₂ : ‖-radial i-radial i‖ = 2 := by
    rw [show -radial i-radial i = -(radial i+radial i) by abel,norm_neg,← two_smul ℝ,norm_smul,radial_norm]; norm_num
  rw [hn,PiLp.neg_apply,Complex.neg_re,radial_coord,Complex.one_re,hd₂,
    show -(1:ℝ)-1 = -2 by norm_num] at h₁
  rw [sub_self,sub_self,norm_zero,radial_J] at h₂
  rw [sub_self,norm_zero] at h₃
  rw [hy,hx,radial_norm]
  linarith only [h₁,h₂,h₃,reflection_cost (q:=q) hK hr hr' ht ht' hp' hl hb,
    mul_le_mul_of_nonneg_right hc hw.le]

def endpointCap (K : ℝ) := 2 + (1+K)^2 + 2*K

theorem endpoint (hK : 0 ≤ K) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 1/3 ≤ p) (hp' : p ≤ 1) (hq : p+q-p^2 ≤ 0) (hw : w ≤ 1)
    (h : Contact i A B K r p q t b l c w) (Y : V) (hY : ‖Y‖ = 1) :
    w*val B Y ≤ endpointCap K := by
  obtain ⟨H,G,U,V',h0,u0,_,_,hy,hd,hv⟩ := h
  have he (Z : V) (hz : ‖Z‖ = 1) : G Z ≤ (1+K)^2 + K := by
    have h₁ := hv 0 Z (by simp) hz.le
    simp only [h0,mul_zero,sub_zero,PiLp.zero_apply,Complex.zero_re,cost,hz,
      zero_mul,add_zero] at h₁
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (show q-p ≤ 0 by nlinarith)
      (sq_nonneg (Z i).re)
    have h₃ := mul_le_mul_of_nonneg_right hp' (sq_nonneg (1+K*r))
    have h₄ := mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) hK
    have h₅ := pow_le_pow_left₀ (show 0 ≤ 1+K*r by positivity)
      (show 1+K*r ≤ 1+K by nlinarith) 2
    linarith only [h₁,h₂,h₃,h₄,h₅]
  have hd' := hd 0 Y (by simp) hY.le
  rw [u0,mul_zero,sub_zero,sub_zero,hY] at hd'
  have hd'' : V' Y ≤ 2*K := hd'.trans (by
    linarith only [mul_le_mul_of_nonneg_left (show r*(r+1) ≤ 2 by nlinarith) hK])
  have heq := hy Y
  rw [hY] at heq
  unfold endpointCap
  linarith only [heq,hw,hd'',he Y hY,he (J Y) ((J_norm Y).trans hY),hK]

end MAKH.TwoPoint


