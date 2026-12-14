module

public import MAKH.OrbitTransportError

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace MAKH.Orbit
open Profile MAKH.Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1800000

theorem drift_scalar_error {A D : E →L[ℝ] E →L[ℝ] ℝ} {H C K a s r d : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d)
    {X W F : E} (hX : ‖X‖ = 1) (hW : ‖W‖ ≤ 2)
    (hw : ‖W-X‖ ≤ a*r*(1+d)) (hf : ‖W-(X+F)‖ ≤ a*r^2*(1+d))
    (hA : ‖A‖ ≤ H) (hD : ‖D‖ ≤ H) (hc : ‖D-A‖ ≤ C*r)
    (hk : ‖D X X - A X X - s‖ ≤ K*r^2) :
    ‖D W W - A X X‖ ≤ (C+3*H*a)*r*(1+d) ∧
    ‖D W W - A X X - (s+A F X+A X F)‖ ≤
      (K+4*C*a+4*H*a+2*H*a^2)*r^2*(1+d^2) := by
  have bound {B : E →L[ℝ] E →L[ℝ] ℝ} {L p q : ℝ} {U V : E}
      (h : ‖B‖ ≤ L) (hu : ‖U‖ ≤ p) (hv : ‖V‖ ≤ q) :
      ‖B U V‖ ≤ L * p * q := by
    have hL := (norm_nonneg B).trans h
    have hp := (norm_nonneg U).trans hu
    exact (B.le_opNorm₂ U V).trans (by gcongr)
  constructor
  · have he : D W W - A X X =
        (D-A) X X + D (W-X) W + D X (W-X) := by
      simp only [map_sub,_root_.sub_apply]
      ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (bound hc hX.le hX.le) (bound hD hw hW)))
      (bound hD hX.le hw) |>.trans ?_)
    linarith only [mul_nonneg (mul_nonneg hC hr) hd]
  have he : D W W - A X X - (s+A F X+A X F) =
      (D X X - A X X - s) +
      ((D-A) (W-X) X + (D-A) X (W-X)) +
      (A (W-(X+F)) X + A X (W-(X+F))) + D (W-X) (W-X) := by
    simp only [map_sub,map_add,_root_.sub_apply,_root_.add_apply]
    ring
  rw [he]
  have h₁ := (norm_add_le _ _).trans (add_le_add (bound hc hw hX.le) (bound hc hX.le hw))
  have h₂ := (norm_add_le _ _).trans (add_le_add (bound hA hf hX.le) (bound hA hX.le hf))
  have h₃ := (norm_add_le _ _).trans (add_le_add hk h₁)
  have h₄ := (norm_add_le _ _).trans (add_le_add h₃ h₂)
  refine ((norm_add_le _ _).trans (add_le_add h₄ (bound hD hw hw))).trans ?_
  have h₅ : 1+d ≤ 2*(1+d^2) := by nlinarith [sq_nonneg (d-1)]
  have h₆ : (1+d)^2 ≤ 2*(1+d^2) := by nlinarith [sq_nonneg (d-1)]
  linarith only [mul_nonneg (mul_nonneg hK (sq_nonneg r)) (sq_nonneg d),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C*a*r^2 by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ H*a*r^2 by positivity),
    mul_le_mul_of_nonneg_left h₆ (show 0 ≤ H*a^2*r^2 by positivity)]

theorem drift_velocity {J : E →L[ℝ] E} (ho : ∀ X, ‖J X‖ = ‖X‖)
    (D : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) {U : E →L[ℝ] E}
    {v X : E} (hX : ‖X‖ = 1) (hu : ∀ X, ‖U X‖ = ‖X‖)
    (h₁ : ‖U - ContinuousLinearMap.id ℝ E‖ ≤ B * ‖v‖)
    (h₂ : ‖U - (ContinuousLinearMap.id ℝ E + R J D v)‖ ≤ K * ‖v‖^2) :
    let d := |ξ X| + |ξ (J X)|
    let a := 1+B+K
    let W := T J ξ p v U X
    d*‖v‖ ≤ 1 → ‖W‖ ≤ 2 ∧ ‖W-X‖ ≤ a*‖v‖*(1+d) ∧
      ‖W-(X+H J D ξ p v X)‖ ≤ a*‖v‖^2*(1+d) := by
  intro d a W hs
  have hd : 0 ≤ d := by unfold d;positivity
  have hv := V_bound ho ξ hp v X
  change ‖V J ξ p v X‖ ≤ d*‖v‖ at hv
  refine ⟨?_,?_,?_⟩
  · change ‖U (X + V J ξ p v X)‖ ≤ _
    rw [hu]
    refine (norm_add_le _ _).trans ?_
    linarith only [hX,hv,hs]
  · have he : W-X = U (V J ξ p v X) + (U - ContinuousLinearMap.id ℝ E) X := by
      change U (X + V J ξ p v X) - X = U _ + (U X - X)
      rw [map_add]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [hu]
    refine (add_le_add hv (((U - ContinuousLinearMap.id ℝ E).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))).trans ?_
    rw [hX]
    unfold a
    linarith only [show 0 ≤ ‖v‖*(1+K+B*d+K*d) by positivity]
  · have he := velocity_remainder ho D ξ hp v X h₁ h₂
    refine he.trans ?_
    rw [hX]
    unfold a
    change K*‖v‖^2*1+B*‖v‖*(d*‖v‖) ≤ _
    linarith only [show 0 ≤ ‖v‖^2*(1+B+d+K*d) by positivity]

end MAKH.Orbit

