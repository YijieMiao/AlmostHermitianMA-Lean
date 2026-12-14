module

public import MAKH.OrbitTransportFields

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace MAKH.Orbit
open Profile Paired MAKH.Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {d : E →L[ℝ] E →L[ℝ] E} {ξ : E →L[ℝ] ℝ} {p : ℝ}
  {h : ℝ → E} {U : ℝ → E →L[ℝ] E}
set_option maxHeartbeats 1200000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The correction times the dilation has to be estimated using d_X, not
a bound on the weight. This retains the coefficient needed for absorption. -/
theorem vector_error (ho : ∀ X, ‖J X‖ = ‖X‖) (ξ : E →L[ℝ] ℝ) (hp : 1 ≤ p)
    {A B K C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hd : ∀ v, ‖d v‖ ≤ A * ‖v‖) {v X : E} (hX : ‖X‖ = 1) (hv : ‖v‖ ≤ 1)
    {U : E →L[ℝ] E} (hu : ∀ X, ‖U X‖ = ‖X‖)
    (h₁ : ‖U - ContinuousLinearMap.id ℝ E‖ ≤ B * ‖v‖)
    (h₂ : ‖U - (ContinuousLinearMap.id ℝ E + R J d v)‖ ≤ K * ‖v‖^2)
    {P : E →ₗ[ℝ] F} (hP : ∀ Z, ‖P Z‖ = ‖Z‖) {Y : F}
    (hY : ‖Y - P (X + H J d ξ p v X)‖ ≤ C * ‖v‖^2 * (‖X‖ + ‖H J d ξ p v X‖)) :
    let a := |ξ X|+|ξ (J X)|
    ‖H J d ξ p v X‖ ≤ (a + A/2) * ‖v‖ ∧
    ‖P (T J ξ p v U X)‖ ≤ 1 + a * ‖v‖ ∧
    ‖Y - P (T J ξ p v U X)‖ ≤ (C*(1+A/2)+K+B)*‖v‖^2*(1+a) := by
  intro a
  have ha : 0 ≤ a := by unfold a; positivity
  have hh : ‖H J d ξ p v X‖ ≤ (a+A/2) * ‖v‖ := by
    change ‖V J ξ p v X + generator J (d v) X‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (V_bound ho ξ hp _ _) (((generator J (d v)).le_opNorm X).trans ?_)
    rw [hX,mul_one]
    exact (generator_norm ho).trans ((div_le_div_of_nonneg_right (hd v) zero_le_two).trans_eq
      (by ring))
  refine ⟨hh,?_,?_⟩
  · change ‖P (U (X + V J ξ p v X))‖ ≤ _
    rw [hP,hu]
    exact (norm_add_le _ _).trans (add_le_add hX.le (V_bound ho ξ hp _ _))
  have hh' : ‖X‖ + ‖H J d ξ p v X‖ ≤ (1+A/2)*(1+a) := by
    rw [hX]
    have := hh.trans (mul_le_of_le_one_right (by positivity) hv)
    nlinarith only [this,mul_nonneg ha hA]
  refine (norm_sub_le_norm_sub_add_norm_sub Y (P (X+H J d ξ p v X)) _).trans ?_
  rw [← map_sub,hP,norm_sub_rev (X + H J d ξ p v X)]
  have he := velocity_remainder ho d ξ hp v X h₁ h₂
  rw [hX,mul_one] at he
  refine (add_le_add (hY.trans (mul_le_mul_of_nonneg_left hh' (by positivity))) he).trans ?_
  change C * ‖v‖ ^ 2 * ((1+A/2)*(1+a)) + (K*‖v‖^2+B*‖v‖*(a*‖v‖)) ≤ _
  nlinarith only [mul_nonneg (mul_nonneg hK (sq_nonneg ‖v‖)) ha,
    mul_nonneg hB (sq_nonneg ‖v‖)]

end MAKH.Orbit
