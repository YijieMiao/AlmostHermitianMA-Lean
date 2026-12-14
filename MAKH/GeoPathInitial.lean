module

public import MAKH.GeoPathIndex
public import MAKH.GeoPathPairing

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}

variable {γ : ℝ → M} {x : M}
  {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (γ t)}
  {V : ∀ t, TangentSpace I (γ t)} {S : Set ℝ}

omit [IsRiemannianManifold I M] [I.Boundaryless] in
/-- The initial value estimate for a genuine Jacobi field. The endpoint
error is quadratic in the speed of the reference geodesic. -/
theorem initial_error (hP : Transport (I:=I) (x:=x) γ P)
    (hS : IsOpen S) (hsub : Icc (0:ℝ) 1 ⊆ S) (hV : IsJacobiFieldOn I γ V S)
    {K d : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K) (hs : K*d^2 ≤ 1/4)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, ‖curveVelocity I γ t‖ = d)
    {X Y : TangentSpace I x} (hX : V 0 = P 0 X)
    (hY : alongCurve (leviCivitaConnection I M) γ V 0 = P 0 Y) :
    ‖V 1 - P 1 (X + Y)‖ ≤ 8*K*d^2*(‖X‖ + ‖Y‖) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hm := field_bound hP hS hsub hV hc hK (by linarith) hvel
  rw [hX,hP.norm h₀] at hm
  obtain ⟨U,hU⟩ := (hP 1 h₁).1
  let Q := U.symm (V 1)
  have hQ : P 1 Q = V 1 := (hU _).trans (U.apply_symm_apply _)
  let Z := Q - (X + Y)
  have hZ : P 1 Z = V 1 - P 1 (X + Y) := by rw [show Z = Q - (X + Y) from rfl,map_sub,hQ]
  have h := (projection_slope hP hS hsub hV hc hK (by positivity) hvel hm Z h₀).1
  dsimp only at h
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hS.mem_nhds (hsub h₀)),hY,hX,← hQ,
    hP.inner h₀,hP.inner h₀,hP.inner h₁,hP.norm h₁] at h
  have he : inner ℝ Y Z - (inner ℝ Q Z - inner ℝ X Z) = -‖Z‖^2 := by
    rw [← real_inner_self_eq_norm_sq Z]
    conv_rhs => arg 1; lhs; change Q - (X+Y)
    rw [inner_sub_left,inner_add_left]; ring
  rw [he,abs_neg,abs_of_nonneg (sq_nonneg _)] at h
  rw [← hZ,hP.norm h₁]
  by_cases hz : ‖Z‖ = 0
  · rw [hz]; positivity
  rw [sq] at h
  have hd : ‖Z‖ ≤ K * d^2 * (2 * (‖X‖ + ‖Q‖)) :=
    le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hq : ‖Q‖ ≤ ‖Z‖ + (‖X‖ + ‖Y‖) := by
    simpa only [show Z + (X + Y) = Q from sub_add_cancel _ _] using
      (norm_add_le Z (X+Y)).trans (add_le_add le_rfl (norm_add_le X Y))
  linarith only [hd, mul_le_mul_of_nonneg_left hq (show 0 ≤ K*d^2 by positivity),
    mul_le_mul_of_nonneg_right hs (norm_nonneg Z),
    show 0 ≤ K*d^2*‖Y‖ by positivity]
end MAKH.GeoPath
