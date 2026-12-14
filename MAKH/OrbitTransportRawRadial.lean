module

public import MAKH.OrbitTransportRaw

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}


theorem raw_radial {J : EndField E M} (hJ : IsComplexField J) :
    ∃ H C K : ℝ, 0 ≤ H ∧ 0 < C ∧ 0 < K ∧ ∀ {x : M} {v : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)},
    Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P →
    (∀ Z, P 0 Z = Z) →
    (∀ t ∈ Icc (0:ℝ) 1, P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t) →
    ∀ X Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Z‖ = 1 →
    let y := maximalGeodesic I₀ M x v 1
    let A := pairedRaw J x (LinearMap.id (R:=ℝ)) Z
    let D := pairedRaw J y (P 1) Z
    let f := fun (x : M) (X Y : TangentSpace I₀ x) => ⟪TwoPoint.raw J x X X,Y⟫
    ‖A‖ ≤ H ∧ ‖D‖ ≤ H ∧ ‖D-A‖ ≤ C * ‖v‖ ∧
    ‖D X X - A X X - pairSlope f x x X Z v‖ ≤ K * ‖v‖^2 := by
  obtain ⟨H,hH,hb⟩ := uniform_raw J hJ
  obtain ⟨C,hC,hc⟩ := triple_radial_change (smoothTriple_raw J hJ)
  obtain ⟨K,hK,hk⟩ := radial_taylor (raw_pair_smooth J hJ)
  refine ⟨H,C,K,hH,hC,hK,?_⟩
  intro x v P hP h0 hv X Z hX hZ y A D f
  have hle (q : M) (U V W : TangentSpace I₀ q)
      (hu : ‖U‖ = 1) (hw : ‖V‖ = 1) (hz : ‖W‖ = 1) :
      ‖⟪rawMap J q U V,W⟫‖ ≤ H := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hz,mul_one]
    simpa only [hu,hw,mul_one] using! hb q U V
  have ht : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hH
    intro U hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hH
    intro V hw
    unfold A
    rw [pairedRaw_apply]
    exact hle x U V Z hu hw hZ
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hH
    intro U hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hH
    intro V hw
    unfold D
    rw [pairedRaw_apply]
    exact hle _ _ _ _ ((hP.norm ht U).trans hu) ((hP.norm ht V).trans hw)
      ((hP.norm ht Z).trans hZ)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro U hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro V hw
    simp only [D,A,_root_.sub_apply,pairedRaw_apply]
    exact hc hP h0 hv U V Z hu.le hw.le hZ.le 1 ht
  · simp only [D,A,pairedRaw_apply]
    exact hk hP h0 hv X Z hX.le hZ.le

end MAKH.Orbit

