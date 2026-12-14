module

public import MAKH.PairedBounds

@[expose] public section

/-!
# Hilbert–Schmidt variance from a maximizing profile

MA §3.3, including the choice of the centered test. No auxiliary quadratic
form or bounds on a mixed cost are assumed. The comparison input is only
the sum in the two horizontal directions. The coordinate discrepancy input
is for (X,-X), which is independent of the profile variation H.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h H Z : ℝ → V} {ρ B m p q r L M A C a c T ε : ℝ} {u w : V → ℝ}
  {U : V × V → ℝ} {ψ : ℝ → ℝ} {S : ℝ → V →L[ℝ] V}

/-- The error of the endpoint mixed term after the replacement by
the fiber Hessian. The comparison direction is exactly (X,-X). -/
theorem mixed_endpoint_le {z : ℝ} (hz : z ∈ segment) (hS : Represents S U h)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hop : ‖S z‖ ≤ C*L) (hb : ‖H z‖ ≤ M*r) (X : V)
    (he : ∀ Y : V, |fderiv ℝ (fderiv ℝ U) (0,h z) (X,-X) (0,Y)| ≤ T*L*r*‖Y‖) :
    |mixedEndpoint U h X H Z z - ⟪S z X,Z z⟫| ≤ (T+C*M)*L*r*‖Z z‖ := by
  have hv : (X,H z) = (X,-X) + ((0:V),X) + ((0:V),H z) := by simp
  have heq : mixedEndpoint U h X H Z z - ⟪S z X,Z z⟫ =
      fderiv ℝ (fderiv ℝ U) (0,h z) (X,-X) (0,Z z) + ⟪S z (H z),Z z⟫ := by
    unfold mixedEndpoint
    rw [hv,hS z hz,hS z hz,map_add,map_add,add_apply,add_apply]
    ring
  have hk : ‖S z (H z)‖ ≤ C*L*(M*r) :=
    ((S z).le_opNorm _).trans (mul_le_mul hop hb (norm_nonneg _) (by positivity))
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (he (Z z))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))).trans ?_)
  exact le_of_eq (by ring)

/-- Constant multiplying Lε. The dimension factor is the square root
of the number of real directions in the basis. -/
def varianceConstant (n : ℕ) (A B C M a c T : ℝ) :=
  let b := √(1+B)*M
  √(n:ℝ) * (√A * √(2*(1+B)+C) + (2*a+2*b+c*b)*√(1+B) + (T+C*M))

variable [CompleteSpace V]

/-- The mixed variation argument, with a conditional horizontal comparison
and endpoint coordinate estimate. B, C, M, a, c, T are the bounds for
the penalty coefficient, fiber Hessian divided by L, horizontal field
divided by r, log-weight gradient, radial coefficient and coordinate error.
The bound A is for the paired horizontal comparison divided by Lε². -/
theorem variance_of_paired {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h)
    (hS : Represents S U h) (hcont : ContinuousOn S segment)
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0) (hL : 0 ≤ L) (hε : r ≤ ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hT : 0 ≤ T) (hop : ∀ z ∈ segment, ‖S z‖ ≤ C*L)
    (hw : ‖fderiv ℝ w 0‖ ≤ a) (hβ : |q+p^2-2*p| ≤ c)
    (J : V →L[ℝ] V) (ho : ∀ X, ‖J X‖ = ‖X‖) (Y : V → ℝ → V)
    (hY : ∀ X : V, ‖X‖ = 1 → ContinuousOn (Y X) segment ∧
      (∫ z, Y X z ∂intervalLaw) = 0 ∧ ∀ z ∈ segment, ‖Y X z‖ ≤ M*r)
    (hcmp : ∀ X : V, ‖X‖ = 1 →
      Q B r p q L u w U h X (Y X) + Q B r p q L u w U h (J X) (Y (J X)) ≤ A*L*ε^2)
    (he : ∀ z ∈ segment, ∀ X : V, ‖X‖ = 1 → ∀ W : V,
      |fderiv ℝ (fderiv ℝ U) (0,h z) (X,-X) (0,W)| ≤ T*L*r*‖W‖) :
    √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂intervalLaw) (e i)‖^2 ∂intervalLaw) ≤
      varianceConstant (Fintype.card ι) A B C M a c T * L * ε := by
  have hh := hd.2.1
  have hr := hd.2.2.2.2.1
  have hs := hd.2.2.2.2.2.1
  let b := √(1+B)*M
  have hb : 0 ≤ b := by unfold b; positivity
  refine hs_variance_le_of_variations e (law_mem hcont) hp hp' hq hL hr hε hA hB hC
    (by positivity : 0 ≤ (2*a+2*b+c*b)*√(1+B)) (by positivity : 0 ≤ T+C*M)
    (ae_segment.mono hop) {f | ContinuousOn f segment} ?_ ?_
  · intro X _
    exact (hcont.sub continuousOn_const).clm_apply continuousOn_const
  intro X hX Z hZ _ hZm
  change ContinuousOn Z segment at hZ
  obtain ⟨hH,hHm,hHb⟩ := hY X hX
  obtain ⟨hJ,hJm,_⟩ := hY (J X) (by rwa [ho])
  refine ⟨Q B r p q L u w U h X (Y X),cost intervalLaw id B Z,speed B r h Z,
    L*r^2*mixedForm B r p q (fderiv ℝ w 0 X) h (Y X) Z,
    mixedEndpoint U h X (Y X) Z,?_,?_,(cost_upper hZ hB).1,(cost_upper hZ hB).2,?_,?_,?_⟩
  · intro s
    rw [← Q_shift hd hS X hH hZ s]
    exact Q_nonneg hd hmax X (cont_shift hH hZ s) (mean_shift hH hZ hHm hZm s)
  · exact (le_add_of_nonneg_right (Q_nonneg hd hmax _ hJ hJm)).trans (hcmp X hX)
  · have hx : |fderiv ℝ w 0 X| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ w 0).le_opNorm X).trans (by rwa [hX,mul_one])
    have hP : cost intervalLaw id B (Y X) ≤ (b*r)^2 := by
      unfold b
      rw [mul_assoc]
      exact cost_of_sup hH hB hHb
    exact mixed_cost_le hh hH hZ hB hL hr hs hb hP (by rwa [abs_of_nonneg hp]) hx hβ
  · exact law_int (endpoint_cont hh hd.endpoint X 0 hH hZ)
  · exact ae_segment.mono fun z hz =>
      mixed_endpoint_le hz hS hL hC (hop z hz) (hHb z hz) X (he z hz X hX)

end MAKH.Paired
