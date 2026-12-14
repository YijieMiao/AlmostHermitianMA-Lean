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

/-- A joint set of endpoint jets, retaining the sharper perpendicular
comparison for the reflected radial pair. The last bound uses only
the triangle inequality between two unit vectors. -/
def SharpContact (i : ι) (A B : M) (K r p q t b l c w : ℝ) : Prop :=
  ∃ H G U V' : V → ℝ,
    H 0 = 0 ∧ U 0 = 0 ∧ G (-radial i) = G (radial i) ∧
    (∀ X, 2*w*val A X = 2*w*‖X‖^2 + H X + H (J X) + U X) ∧
    (∀ Y, 2*w*val B Y = 2*w*‖Y‖^2 + G Y + G (J Y) + V' Y) ∧
    (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → V' Y - c*U X ≤ K*r*(r+‖Y-X‖)) ∧
    (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → G Y - c*H X ≤
      cost K r p q t b l (X i).re ((Y i).re - (X i).re) ‖Y-X‖) ∧
    (G (-radial i) - c*H (radial i) ≤ cost K r p q t b l 1 (-2) (2-K*r))

theorem SharpContact.basic (h : SharpContact i A B K r p q t b l c w) :
    Contact i A B K r p q t b l c w := by
  obtain ⟨H,G,U,V',h₀,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h
  exact ⟨H,G,U,V',h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩

private theorem reflection_exact_cost
    (ht : 0 ≤ t) (ht' : t < 1) (hp' : p ≤ 1)
    (hl : 0 < l) (hb : 0 ≤ b) :
    cost K r p q t b l 1 (-2) (2-K*r) + cost K r p q t b l 0 0 0 + K*r*(r+0) ≤
      4*q+(K^2+3*K)*r^2 := by
  unfold cost
  have h₁ := mul_le_mul_of_nonneg_right hp' (sq_nonneg (K*r))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p)
    (show t^2-4*t ≤ 0 by nlinarith)
  have h₃ : 0 ≤ (b/l)*p^2*t^2 := by positivity
  linarith only [h₁,h₂,h₃]

/-- MA (2.10), in units of r²/D. -/
theorem SharpContact.reflect
    (ht : 0 ≤ t) (ht' : t < 1) (hp' : p ≤ 1)
    (hl : 0 < l) (hb : 0 ≤ b) (hw : 0 < w) (hc : 1 ≤ c)
    (h : SharpContact i A B K r p q t b l c w) :
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 := by
  obtain ⟨H,G,U,V',_,_,hn,hx,hy,hd,hv,h₁⟩ := h
  have he := (radial_norm i).le
  have hj := (J_norm (radial i)).le.trans he
  have h₂ := hv (J (radial i)) (J (radial i)) hj hj
  have h₃ := hd (radial i) (radial i) he he
  rw [hn] at h₁
  rw [sub_self,sub_self,norm_zero,radial_J] at h₂
  rw [sub_self,norm_zero] at h₃
  rw [hy,hx,radial_norm]
  linarith only [h₁,h₂,h₃,reflection_exact_cost (q:=q) (r:=r) (K:=K) ht ht' hp' hl hb,
    mul_le_mul_of_nonneg_right hc hw.le]

end MAKH.TwoPoint
