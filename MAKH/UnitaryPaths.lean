module

public import MAKH.UnitaryPull
public import MAKH.UnitaryBound
public import MAKH.UnitaryLipschitz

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


/-- Uniform first-order control of the actual radial pullback of J. The constant-speed
geodesic starts at any point with any sufficiently short initial velocity, including zero. -/
theorem uniform_J_paths [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ (x : M) (v : TangentSpace I₀ x), ‖v‖ < ρ →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t))
        (A D : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P ∧ (∀ X, P 0 X = X) ∧
        A 0 = J x ∧ D 0 = nablaJ J x v ∧ ContinuousOn D (Icc 0 1) ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t ∧
          (∀ X, P t (A t X) = J (maximalGeodesic I₀ M x v t) (P t X)) ∧
          (∀ X, P t (D t X) = nablaJ J (maximalGeodesic I₀ M x v t) (P t v) (P t X)) ∧
          (∀ X, A t (A t X) = -X) ∧ (∀ X, ‖A t X‖ = ‖X‖) ∧
          HasDerivWithinAt A (D t) (Icc 0 1) t ∧
          ‖D t‖ ≤ B * ‖v‖ ∧ ‖D t - D 0‖ ≤ K * ‖v‖ ^ 2 := by
  have ho (p : M) (X : TangentSpace I₀ p) : ‖J p X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,map_neg,hw.2.1,neg_neg]
  obtain ⟨r,hr,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  obtain ⟨B,hB,hb⟩ := first_nabla_bound J hJ
  obtain ⟨K,hK,hk⟩ := nablaJ_lipschitz J hJ
  refine ⟨B,K,r,hB,hK,hr,?_⟩
  intro x v hv
  let y := riemannianExp I₀ M x v
  have hv' : v ∈ ball 0 r := mem_ball_zero_iff.mpr hv
  have hxy : dist x y < r := ((hn x).dist_riemannianExp_eq_of_mem_ball subset_rfl hv').trans_lt hv
  have hlog : riemannianLog I₀ M x (ball 0 r) y = v := (hn x).riemannianLog_riemannianExp hv'
  rw [← hlog]
  let u := riemannianLog I₀ M x (ball 0 r) y
  obtain ⟨P,hP,h0,hv0⟩ := segment_transport hn hxy
  obtain ⟨A,D,ha0,hd0,hAD⟩ := pull_complex hP h0 (starts_ends hn hxy).1 J hJ ho u
  have hu : ‖u‖ = dist x y := log_dist hn hxy
  obtain ⟨hc,hinc⟩ := hk hxy hn hP D u hu (fun t ht => (hAD t ht).2.2.2.1)
  have hder := hb hxy hn hP A D (fun t ht => (hAD t ht).2.2.1)
    (fun t ht => by rw [← hv0 t ht]; exact (hAD t ht).2.2.2.1)
  refine ⟨P,A,D,hP,h0,ha0,hd0,hc,?_⟩
  intro t ht
  obtain ⟨hA,hD,_,_,hj,hO⟩ := hAD t ht
  obtain ⟨hd,hb'⟩ := hder t ht
  refine ⟨hv0 t ht,hA,hD,hj,hO,hd,?_,?_⟩
  · exact hb'.trans_eq (by rw [← hu])
  · exact (hinc t ht).trans_eq (by rw [← hu])

end MAKH.GeoPath
