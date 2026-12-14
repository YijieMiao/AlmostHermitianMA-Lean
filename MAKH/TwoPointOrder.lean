module

public import MAKH.TwoPointMatrix

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ

/-!
# The contraction and the reflected pair

Coordinates at both ends are unitary and the first vector on each side is
the radial direction. The real Hessians and the drift in these formulas
are multiplied by r²/D. We use the same (slightly worse) frame error K r
for the reflected pair as for general pairs. The final O(r) loss is
acceptable for BOTH barriers.
-/

variable {r l K t b p q c D : ℝ}

/-- Sufficient size of both weight parameters. -/
def threshold (K : ℝ) := 2*K^2+3*K+1

private theorem young (hK : 0 ≤ K) (r : ℝ) (hl : threshold K ≤ l)
    (hb : 9*(5*K)^2 ≤ b) (hp : 1/3 ≤ p) (s : ℝ) :
    (2*K^2+3*K-2*l)*r^2 + 5*K*r*t*s - (b/l)*p^2*t^2*s^2 ≤ 0 := by
  unfold threshold at hl
  have hl' : 0 < l := by nlinarith
  have hh : (5*K)^2 ≤ b*p^2 := by
    have h : 1 ≤ 9*p^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (5*K)),
      mul_le_mul_of_nonneg_right hb (sq_nonneg p)]
  have h : 5*K*r*t*s ≤ l*r^2 + (b/l)*p^2*t^2*s^2 := by
    rw [← sub_le_iff_le_add',div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ hl']
    nlinarith only [sq_nonneg (2*l*r-5*K*t*s),
      mul_le_mul_of_nonneg_right hh (sq_nonneg (t*s)),
      mul_nonneg (sq_nonneg (5*K)) (sq_nonneg (t*s))]
  linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg r),sq_nonneg r]

/-- Normalized second variation after substituting the first variation.
d is the difference of the radial components. -/
def cost (K r p q t b l : ℝ) (a d w : ℝ) :=
  p*(w+K*r)^2 + (q-p)*d^2 + 2*p^2*t*a*d + (1-b/l)*p^2*t^2*a^2 + K*r^2

/-- The two real second variations in the complex pair. -/
theorem cost_contraction (hK : 0 ≤ K) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : 1/3 ≤ p) (hp' : p ≤ 1) (hq : p+q-p^2 ≤ 0)
    (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    {x y s : ℝ} (hs : 0 ≤ s) (he : x^2+y^2=s^2) :
    cost K r p q t b l x (-t*x) (t*s) + cost K r p q t b l y (-t*y) (t*s)
    + K*r*(r+t*s) ≤ 2*l*r^2 := by
  have eq : cost K r p q t b l x (-t*x) (t*s) + cost K r p q t b l y (-t*y) (t*s) =
      2*p*(t*s+K*r)^2 + ((q-p)-2*p^2+(1-b/l)*p^2)*t^2*(x^2+y^2) + 2*K*r^2 := by
    unfold cost
    ring
  rw [eq,he]
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg (t*s))
  have h₂ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 4*K*r*t*s + 2*K^2*r^2 by positivity)
  linarith only [young (t:=t) hK r hl hb hp s,h₁,h₂]

/-- The only assumptions on the jets are the real projection identity,
local bounded geometry of the drift and the endpoint variational
inequality. No matrix order or determinant comparison is required. -/
def Contact (i : ι) (A B : M) (K r p q t b l c w : ℝ) : Prop :=
  ∃ H G U V' : V → ℝ,
    H 0 = 0 ∧ U 0 = 0 ∧ G (-radial i) = G (radial i) ∧
    (∀ X, 2*w*val A X = 2*w*‖X‖^2 + H X + H (J X) + U X) ∧
    (∀ Y, 2*w*val B Y = 2*w*‖Y‖^2 + G Y + G (J Y) + V' Y) ∧
    (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → V' Y - c*U X ≤ K*r*(r+‖Y-X‖)) ∧
    (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → G Y - c*H X ≤
      cost K r p q t b l (X i).re ((Y i).re - (X i).re) ‖Y-X‖)

variable {i : ι} {w : ℝ}

set_option maxHeartbeats 800000 in
theorem contact_order {A B : Matrix ι ι ℂ} (hK : 0 ≤ K) (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 1/3 ≤ p) (hp' : p ≤ 1) (hq : p+q-p^2 ≤ 0)
    (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b) (hw : 0 < w)
    (hc : (c-1)*w=l*r^2) (h : Contact i A B K r p q t b l c w) :
    ∀ X : V, ‖X‖ = 1 → val B (T i t X) ≤ c * val A X := by
  obtain ⟨H,G,U,V',_,_,_,hx,hy,hd,hv⟩ := h
  intro X hX
  have hY := (T_le i ht ht' X).trans_eq hX
  have h₁ := hv X (T i t X) hX.le hY
  have h₂ := hv (J X) (T i t (J X)) (by simp [J_norm,hX])
    (by rw [← J_T,J_norm]; exact hY)
  have h₃ := hd X (T i t X) hX.le hY
  rw [T_coord,T_shift i ht] at h₁ h₂
  rw [← J_T] at h₂
  have je : ‖J X i‖ = ‖X i‖ := by simp [J]
  rw [je] at h₂
  rw [T_shift i ht] at h₃
  have h₄ := cost_contraction hK hr.le ht hp hp' hq hl hb (norm_nonneg _) (J_sq X i)
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*w by positivity)
  have xeq := hx X
  rw [hX] at xeq
  have hY₂ : ‖T i t X‖^2 ≤ 1 := by nlinarith [norm_nonneg (T i t X)]
  linarith only [hy (T i t X),congrArg (fun a => c*a) xeq,h₁,h₂,h₃,h₄,hc,mul_le_mul_of_nonneg_left hY₂ hw.le]

end MAKH.TwoPoint






