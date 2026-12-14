module

public import MAKH.OrbitTransportRawRadial
public import MAKH.OrbitTransportDriftAlgebra
public import MAKH.OrbitTransportDual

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
set_option maxHeartbeats 3900000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

open MeasureTheory Profile

/-- The complete drift comparison with constants independent of the
weight and of the chosen admissible direction. The linear term in the
displacement cancels in mean; its norm is not discarded before integration. -/
theorem raw_control {J : EndField E M} (hJ : IsComplexField J)
    (ho : ∀ x (X : TangentSpace I₀ x), ‖J x X‖ = ‖X‖)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : M} {h : ℝ → TangentSpace I₀ x} {R : ℝ},
    ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
    (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
    ∀ {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)}
      {U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x},
    (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) →
    (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
      P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) →
    (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖) →
    (∀ z ∈ Paired.segment, ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
      ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
        K * ‖h z‖^2) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
    let d := |ξ X| + |ξ (J x X)|
    d*R ≤ 1 →
    ∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment →
    (∀ z ∈ Paired.segment,
      let T := MAKH.Transport.T (J x) ξ p (h z) (U z)
      P z 1 (W z) = TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T X)) (P z 1 (T X))) →
    (∀ z ∈ Paired.segment, ‖W z - TwoPoint.raw J x X X‖ ≤ C * R * (1+d)) ∧
    ‖∫ z, W z - TwoPoint.raw J x X X ∂intervalLaw‖ ≤ C * R^2 * (1+d^2) := by
  obtain ⟨H,C,K',hH,hC,hK',hb⟩ := raw_radial hJ
  let a := 1+B+K
  have ha : 0 < a := by unfold a;positivity
  let C₀ := C+3*H*a
  let C₁ := K'+4*C*a+4*H*a+2*H*a^2
  have hC₀ : 0 < C₀ := by unfold C₀;positivity
  have hC₁ : 0 < C₁ := by unfold C₁;positivity
  refine ⟨max C₀ C₁,lt_max_of_lt_left hC₀,?_⟩
  intro x h R hh hm hr P U hP h0 hv hu hU ξ p hp X hX d hd W hW he
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr 0 (by unfold Paired.segment; simp))
  have hd' : 0 ≤ d := by unfold d;positivity
  apply dual_cancellation (g:=fun z => W z - TwoPoint.raw J x X X)
    (by positivity) (by positivity) (hW.sub continuousOn_const) hh hm
  intro Z hZ
  let A := pairedRaw J x (LinearMap.id (R:=ℝ)) Z
  let F := (MAKH.Transport.H (J x) (nablaJ J x) ξ p).flip X
  let f := fun (y : M) (V Y : TangentSpace I₀ y) => ⟪TwoPoint.raw J y V V,Y⟫
  let L := pairSlope f x x X Z + (A.flip X).comp F + (A X).comp F
  refine ⟨L,?_⟩
  intro z hz
  let v := h z
  let y := maximalGeodesic I₀ M x v 1
  let D := pairedRaw J y (P z 1) Z
  let Q := MAKH.Transport.T (J x) ξ p v (U z) X
  obtain ⟨hA,hD,hc,hk⟩ := hb (hP z hz) (h0 z hz) (hv z hz) X Z hX hZ
  have hdz : d*‖v‖ ≤ 1 := (mul_le_mul_of_nonneg_left (hr z hz) hd').trans hd
  obtain ⟨hq,hq',hf⟩ := drift_velocity (ho x) (nablaJ J x) ξ hp hB hK hX
    (hu z hz) (hU z hz).1 (hU z hz).2 hdz
  have ha' := drift_scalar_error hH hC.le hK'.le ha.le (norm_nonneg v) hd'
    (A:=A) (D:=D) (W:=Q) (F:=F v) (s:=pairSlope f x x X Z v)
    hX hq hq' hf hA hD hc hk
  have hval : ⟪Z,W z - TwoPoint.raw J x X X⟫ = D Q Q - A X X := by
    rw [inner_sub_right,real_inner_comm (W z) Z,real_inner_comm (TwoPoint.raw J x X X) Z]
    unfold D A
    rw [pairedRaw_apply,pairedRaw_apply]
    have he' : P z 1 (W z) = rawMap J y (P z 1 Q) (P z 1 Q) := by
      have h' := he z hz
      dsimp only at h'
      rw [riemannianExp_def] at h'
      exact h'
    obtain ⟨I,hI⟩ := (hP z hz 1 (right_mem_Icc.mpr zero_le_one)).1
    rw [← he',hI (W z),hI Z,I.inner_map_map]
    rfl
  rw [hval]
  constructor
  · exact ha'.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left C₀ C₁) (hr z hz) (norm_nonneg _) (hC₀.le.trans (le_max_left _ _)))
      (by positivity))
  · exact ha'.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right C₀ C₁) (pow_le_pow_left₀ (norm_nonneg _) (hr z hz) 2)
        (sq_nonneg _) (hC₁.le.trans (le_max_right _ _))) (by positivity))

end MAKH.Orbit


