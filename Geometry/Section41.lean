module

public import DiniEndpoint.ABLLErrors

/-!
# Section 4.1 of the eight-section manuscript

These identities use the scalar and vector germs, curvature convention and
Levi-Civita connection of the endpoint proof. We group the four terms that
contain the Hessian in the order used in the manuscript. The last theorem
chooses the curvature constants on the compact background before the point,
the potential and the directions.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Section41
open MAKH.GeoPath MAKH.AB.Cov

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

section Identities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}

/-- Section 4.1, Step 3. The two Hessian contractions each occur twice.
The two derivatives of curvature are paired with the differential together. -/
theorem fourth_difference (f : Scalar I x) (V X : Field I x) :
    fourth f V V X X - fourth f X X V V =
      -2 * (hess f V (curvature V X X)).val x -
       2 * (hess f X (curvature V X V)).val x -
       mvfderiv I f.val x (nablaR V V X X + nablaR X V X V) := by
  rw [fourth_exchange f V X, hess_comm f (curvature V X X) V, map_add]
  ring

/-- Section 4.1, Steps 2 and 3. The second derivative of df(Z), including
the derivative of each factor and the curvature term from the slot exchange.
Here Z is arbitrary, so the identity applies to a moving drift field. -/
theorem drift_second_difference (f : Scalar I x) (V Z : Field I x) :
    (hess (diff Z f) V V).val x - (third f Z V V).val x =
      2 * (hess f V (cov V Z)).val x + mvfderiv I f.val x (second V V Z) -
      mvfderiv I f.val x ((curvature V Z V).val x) := by
  rw [second_drift, add_sub_cancel_left]
  rfl

/-- The operator norm of the real Hessian, using the metric to raise one index. -/
def hessianNorm (f : Scalar I x) : ℝ :=
  ‖leviCivitaConnection I M (mgradient I f.val) x‖

theorem hessian_le (f : Scalar I x) (V X : Field I x) :
    |(hess f V X).val x| ≤ hessianNorm f * ‖V.val x‖ * ‖X.val x‖ := by
  change |hessian I f.val x (V.val x) (X.val x)| ≤ _
  rw [hessian_def]
  let T := leviCivitaConnection I M (mgradient I f.val) x
  exact (abs_real_inner_le_norm (T (V.val x)) (X.val x)).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))

/-- The pointwise error with no restrictions on the extensions of the
directions. The derivative of curvature is evaluated in just the two slots
which occur in the exchange. -/
theorem fourth_pointwise (f : Scalar I x) (V X : Field I x)
    (hv : ‖V.val x‖ ≤ 1) (hx : ‖X.val x‖ ≤ 1) :
    |fourth f V V X X - fourth f X X V V| ≤
      2 * hessianNorm f * (‖(curvature V X X).val x‖ + ‖(curvature V X V).val x‖) +
      ‖mvfderiv I f.val x‖ * (‖nablaR V V X X‖ + ‖nablaR X V X V‖) := by
  have hn : 0 ≤ hessianNorm f :=
    norm_nonneg (leviCivitaConnection I M (mgradient I f.val) x)
  have h₁ := (hessian_le f V (curvature V X X)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn hv) (norm_nonneg _))
  have h₂ := (hessian_le f X (curvature V X V)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn hx) (norm_nonneg _))
  have h₃ : |mvfderiv I f.val x (nablaR V V X X + nablaR X V X V)| ≤
      ‖mvfderiv I f.val x‖ * (‖nablaR V V X X‖ + ‖nablaR X V X V‖) := by
    rw [← Real.norm_eq_abs]
    exact ((mvfderiv I f.val x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  rw [fourth_difference, abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃]

end Identities

section Compact

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Uniform bound for all unit directions, evaluated on normal extensions.
Both constants are obtained from compactness and smoothness of the metric.
The coefficient 5 C² bounds each of the two curvature derivatives. -/
theorem fourth_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : M, ∃ N : Largest.Normal (I:=I₀) x,
    ∀ (f : Scalar I₀ x) (v w : TangentSpace I₀ x), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      let V := normalField N v
      let X := normalField N w
      |fourth f V V X X - fourth f X X V V| ≤
        4*C*hessianNorm f + 2*(5*C ^ 2)*‖mvfderiv I₀ f.val x‖ := by
  obtain ⟨k, _, hk⟩ := curvature_bound (I:=I₀) (M:=M)
  obtain ⟨s, _, hs⟩ := curvature_slope (E:=E) (M:=M)
  let C := max 1 (max k s)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : 0 ≤ C := zero_le_one.trans hC
  have h₁ : k ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : s ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hR : CurvatureBound I₀ M C := by
    intro x X Y Z
    exact (hk x X Y Z).trans (by gcongr)
  have hR' := hs.mono h₂
  refine ⟨C,hC,?_⟩
  intro x
  obtain ⟨N⟩ := Largest.normal_exists (I:=I₀) x
  refine ⟨N,?_⟩
  intro f v w hv hw V X
  have hV : ‖V.val x‖ ≤ 1 := by rw [normal_center]; exact hv
  have hX : ‖X.val x‖ ≤ 1 := by rw [normal_center]; exact hw
  have h0 (Y : Field I₀ x) : ‖(cov Y V).val x‖ ≤ C :=
    by rw [normal_parallel,norm_zero]; exact hc
  have h1 (Y : Field I₀ x) : ‖(cov Y X).val x‖ ≤ C :=
    by rw [normal_parallel,norm_zero]; exact hc
  have ha := nablaR_le hC hR V V X X hV hX hX (h0 V) (h1 V) (h1 V)
    (hR' x V V X hV hV hX C hc (h0 V) (h1 V))
  have hb : ‖(cov X (curvature V X V)).val x‖ ≤ C*(1+C) := by
    rw [cov_curvature_swap X X V V,norm_neg]
    exact hR' x X X V hX hX hV C hc (h1 X) (h0 X)
  have hd := nablaR_le hC hR X V X V hV hX hV (h0 X) (h1 X) (h0 X) hb
  have hn : 0 ≤ hessianNorm f :=
    norm_nonneg (leviCivitaConnection I₀ M (mgradient I₀ f.val) x)
  apply (fourth_pointwise f V X hV hX).trans
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (curvature_unit hC hR V X X hV hX hX)
      (curvature_unit hC hR V X V hV hX hV)) (show 0 ≤ 2 * hessianNorm f by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add ha hd) (norm_nonneg (mvfderiv I₀ f.val x)))).trans_eq
      (by ring)

end Compact
end MAKH.AB.Section41
