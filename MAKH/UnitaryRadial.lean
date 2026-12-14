module

public import MAKH.UnitaryPaths
public import MAKH.IntrinsicVariation

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- On every sufficiently short geodesic, parallel transport for the corrected
connection is given by P(t) U(t). Its moving-frame ODE has coefficient
−(∇_v J)J/2 up to a uniform quadratic error, and U(t) has the claimed expansion. -/
theorem uniform_radial [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ (x : M) (v : TangentSpace I₀ x), ‖v‖ < ρ →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t))
        (A D U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P ∧ (∀ X, P 0 X = X) ∧
        A 0 = J x ∧ D 0 = nablaJ J x v ∧ U 0 = ContinuousLinearMap.id ℝ _ ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t ∧
          (∀ X, P t (A t X) = J (maximalGeodesic I₀ M x v t) (P t X)) ∧
          (∀ X, P t (D t X) = nablaJ J (maximalGeodesic I₀ M x v t) (P t v) (P t X)) ∧
          HasDerivWithinAt A (D t) (Icc 0 1) t ∧
          HasDerivWithinAt U ((MAKH.Transport.generator (A t) (D t)).comp (U t)) (Icc 0 1) t ∧
          (∀ X, ‖U t X‖ = ‖X‖ ∧ J (maximalGeodesic I₀ M x v t) (P t (U t X)) =
            P t (U t (J x X))) ∧
          ‖MAKH.Transport.generator (A t) (D t) - MAKH.Transport.R (J x) (nablaJ J x) v‖ ≤
            (K+B^2)/2 * ‖v‖^2 ∧
          ‖U t - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖v‖ / 2 ∧
          ‖U t - (ContinuousLinearMap.id ℝ _ + t • MAKH.Transport.R (J x) (nablaJ J x) v)‖ ≤
            (K/2 + 3*B^2/4) * ‖v‖^2 := by
  obtain ⟨B,K,ρ,hB,hK,hρ,h⟩ := uniform_J_paths hJ hw hm
  refine ⟨B,K,min ρ (1/B),hB,hK,by positivity,?_⟩
  intro x v hv
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv
  have hs : B * ‖v‖ ≤ 1 := by rw [mul_comm]; exact (lt_div_iff₀ hB).mp hv₂ |>.le
  obtain ⟨P,A,D,hP,h0,ha0,hd0,hc,hAD⟩ := h x v hv₁
  have hj t ht := (hAD t ht).2.2.2.1
  have ho t ht := (hAD t ht).2.2.2.2.1
  have ha t ht := (hAD t ht).2.2.2.2.2.1
  have hb t ht := (hAD t ht).2.2.2.2.2.2.1
  have hk t ht := (hAD t ht).2.2.2.2.2.2.2
  obtain ⟨U,hu0,hu⟩ := MAKH.Transport.exists_unitary_transport ha hj ho hb hk hc hs
  refine ⟨P,A,D,U,hP,h0,ha0,hd0,hu0,?_⟩
  intro t ht
  obtain ⟨hv',hA,hD,_⟩ := hAD t ht
  obtain ⟨hder,hcomp,h₁,h₂⟩ := hu t ht
  have he := MAKH.Transport.generator_error ha ho hb hk t ht
  rw [ha0,hd0] at he h₂
  refine ⟨hv',hA,hD,ha t ht,hder,?_,?_,h₁,?_⟩
  · intro X
    obtain ⟨hi,hj'⟩ := hcomp X
    refine ⟨hi,?_⟩
    rw [ha0] at hj'
    rw [← hA,hj']
  · rw [MAKH.Transport.R_apply]
    exact he.trans_eq (by ring)
  · rw [MAKH.Transport.R_apply]
    exact h₂.trans_eq (by ring)

end MAKH.GeoPath
