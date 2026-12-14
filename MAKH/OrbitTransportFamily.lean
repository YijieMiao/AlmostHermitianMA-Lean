module

public import MAKH.OrbitTransportBundle

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- The actual Levi-Civita parallel frame and corrected unitary endpoint,
simultaneously on an arbitrary compact parameter set. The constants are
fixed before choosing the centre and the continuous orbit. -/
theorem radial_family_full [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ {s : Set ℝ}, IsCompact s → ∀ (x : M) (h : ℝ → TangentSpace I₀ x),
      ContinuousOn h s → (∀ z ∈ s, ‖h z‖ < ρ) →
      ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ s, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ s, ∀ X, P z 0 X = X) ∧
        (∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
          P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) ∧
        (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X s →
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
            TangentBundle I₀ M)) s) ∧
        ContinuousOn U s ∧
        ∀ z ∈ s,
          (∀ X, ‖U z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) =
            P z 1 (U z (J x X))) ∧
          ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
          ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
            K * ‖h z‖^2 := by
  obtain ⟨B,K,ρ,hB,hK,hρ,h⟩ := uniform_radial hJ hw hm
  obtain ⟨δ,hδ,hc⟩ := family_chart (M:=M) (E:=E)
  refine ⟨B/2,K/2+3*B^2/4,min ρ δ,by positivity,by positivity,by positivity,?_⟩
  intro s hs x v hv hsmall
  obtain ⟨p,hp⟩ := hc x
  have hc' z (hz : z ∈ s) := hp (v z) (lt_min_iff.mp (hsmall z hz)).2
  choose! P A D U hh using fun z (hz : z ∈ s) => h x (v z) (lt_min_iff.mp (hsmall z hz)).1
  have hP z hz := (hh z hz).1
  have h0 z hz := (hh z hz).2.1
  have hd z hz := (hh z hz).2.2.2.2.2
  have ht : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨ha,hD⟩ := coefficient_cont hs hv p hc' hP h0 hJ (A:=A) (D:=D)
    (fun z hz t ht => (hd z hz t ht).2.1)
    (fun z hz t ht => (hd z hz t ht).2.2.1)
  have hU := unitary_cont hs ha hD (U:=U)
    (fun z hz t ht => (hd z hz t ht).2.2.2.2.1)
    (fun z hz => (hh z hz).2.2.2.2.1)
  refine ⟨P,fun z => U z 1,hP,h0,fun z hz t ht => (hd z hz t ht).1,parallel_cont hs hv p hc' hP h0,?_,?_⟩
  · exact hU.comp (f:=fun z => (z,(1:ℝ))) (by fun_prop) (fun _ hz => ⟨hz,ht⟩)
  · intro z hz
    obtain ⟨_,_,_,_,_,hi,_,h1,h2⟩ := hd z hz 1 ht
    rw [one_smul] at h2
    refine ⟨?_,h1.trans_eq (by ring),h2⟩
    intro X
    rw [riemannianExp_def]
    exact hi X


theorem radial_family [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ {s : Set ℝ}, IsCompact s → ∀ (x : M) (h : ℝ → TangentSpace I₀ x),
      ContinuousOn h s → (∀ z ∈ s, ‖h z‖ < ρ) →
      ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ s, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ s, ∀ X, P z 0 X = X) ∧
        (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X s →
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
            TangentBundle I₀ M)) s) ∧
        ContinuousOn U s ∧
        ∀ z ∈ s,
          (∀ X, ‖U z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) =
            P z 1 (U z (J x X))) ∧
          ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
          ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
            K * ‖h z‖^2 := by
  obtain ⟨B,K,ρ,hB,hK,hρ,h⟩ := radial_family_full hJ hw hm
  refine ⟨B,K,ρ,hB,hK,hρ,?_⟩
  intro s hs x v hv hsmall
  obtain ⟨P,U,hP,h0,_,hc⟩ := h hs x v hv hsmall
  exact ⟨P,U,hP,h0,hc⟩

end MAKH.Orbit

