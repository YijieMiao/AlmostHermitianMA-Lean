module

public import MAKH.OrbitTransportControl
public import MAKH.OrbitRawContinuous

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
set_option maxHeartbeats 3200000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

open MeasureTheory Profile

/-- Construct the continuous pullback of the drift and estimate it for the
actual corrected vectors in the same radial family as the form comparison. -/
theorem raw_family {J : EndField E M} {ωg : TwoField E M}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {x : M} {h : ℝ → TangentSpace I₀ x} {R : ℝ},
    ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
    (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
    ∀ {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)}
      {U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x},
    (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) →
    (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
      P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) →
    (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X Paired.segment →
      ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
    ContinuousOn U Paired.segment →
    (∀ z ∈ Paired.segment,
      (∀ X, ‖U z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) =
        P z 1 (U z (J x X))) ∧
      ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
      ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
        K * ‖h z‖^2) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
    let d := |ξ X| + |ξ (J x X)|
    d*R ≤ 1 →
    ∃ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment ∧
    (∀ z ∈ Paired.segment,
      let T := MAKH.Transport.T (J x) ξ p (h z) (U z)
      P z 1 (W z) = TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T X)) (P z 1 (T X))) ∧
    (∀ z ∈ Paired.segment, ‖W z - TwoPoint.raw J x X X‖ ≤ D * R * (1+d)) ∧
    ‖∫ z, W z - TwoPoint.raw J x X X ∂intervalLaw‖ ≤ D * R^2 * (1+d^2) := by
  have ho (x : M) (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,
      map_neg,hw.2.1,neg_neg]
  obtain ⟨D,hD,hraw⟩ := raw_control hj ho hB hK
  refine ⟨D,hD,?_⟩
  intro x h R hh hm hb P U hP h0 hv hc hu hi ξ p hp X hX d hd
  have hui z hz X := ((hi z hz).1 X).1
  have hcT := (fields (ho x) (nablaJ J x) ξ hp hh hm hu hui hb).2.2.1
  obtain ⟨W,hW,he⟩ := raw_pullback_cont hj hP hc hcT X
  exact ⟨W,hW,he,hraw hh hm hb hP h0 hv hui (fun z hz => (hi z hz).2) ξ hp X hX hd W hW he⟩

end MAKH.Orbit

