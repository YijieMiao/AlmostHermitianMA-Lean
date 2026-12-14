module

public import MAKH.OrbitTransportError
public import MAKH.OrbitTransportFamily
public import MAKH.OrbitTransportBlocks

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
set_option maxHeartbeats 3800000

open MeasureTheory Profile

/-- The orbit fields for the actual smooth background on a compact almost
Hermitian manifold. One choice of P and U is valid for all directions,
weights and scales. At no point does the velocity constant use the weight. -/
theorem comparison_fields [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ A C ρ : ℝ, 0 < A ∧ 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {R : ℝ}, R < ρ →
      ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
      (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) ∧ ContinuousOn U Paired.segment ∧
        (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
          J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) ∧
        ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
        let V := fun z => MAKH.Transport.V (J x) ξ p (h z)
        let T := fun z => MAKH.Transport.T (J x) ξ p (h z) (U z)
        let H := Paired.chosen (J x) (nablaJ J x) ξ p h
        ContinuousOn V Paired.segment ∧ (∫ z, V z ∂intervalLaw) = 0 ∧
        ContinuousOn T Paired.segment ∧
        ∀ X : TangentSpace I₀ x,
          let d := |ξ X|+|ξ (J x X)|
          ContinuousOn (H X) Paired.segment ∧ (∫ z, H X z ∂intervalLaw) = 0 ∧
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (T z X)⟩ :
            TangentBundle I₀ M)) Paired.segment ∧
          (∀ z ∈ Paired.segment, J (riemannianExp I₀ M x (h z)) (P z 1 (T z X)) =
             P z 1 (T z (J x X))) ∧
          ((∫ z, ‖T z X‖^2 ∂intervalLaw) - ‖X‖^2 = ∫ z, ‖V z X‖^2 ∂intervalLaw) ∧
          (∫ z, ‖V z X‖^2 ∂intervalLaw) ≤ (d*R)^2 ∧
          (‖X‖ = 1 → ∀ {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ]
            TangentSpace I₀ (maximalGeodesic I₀ M x X t)}, Accel.Radial (x:=x) X F →
            ∀ z ∈ Paired.segment,
              let y := maximalGeodesic I₀ M x (h z) 1
              let Y : TangentSpace I₀ y := curveVelocity I₀
                (fun s => riemannianExp I₀ M (maximalGeodesic I₀ M x X s)
                  (F s (h z + s • H X z))) 0
              ‖H X z‖ ≤ (d+A)*‖h z‖ ∧ ‖P z 1 (T z X)‖ ≤ 1+d*‖h z‖ ∧
              ‖Y-P z 1 (T z X)‖ ≤ C * ‖h z‖^2 * (1+d)) := by
  obtain ⟨B,K,ρ,hB,hK,hρ,hfam⟩ := radial_family hJ hw hm
  obtain ⟨A,hA,ha⟩ := corrected_metric hJ hw hm
  obtain ⟨C,r,hC,hr,hblocks⟩ := affine_blocks (E:=E) (M:=M)
  refine ⟨A/2,C*(1+A/2)+K+B,min ρ (min r 1),by positivity,by positivity,by positivity,?_⟩
  intro x h R hR hh hmean hsize
  obtain ⟨hR₁,hR₂⟩ := lt_min_iff.mp hR
  obtain ⟨hr',hr''⟩ := lt_min_iff.mp hR₂
  obtain ⟨P,U,hP,h0,hpc,huc,hb⟩ := hfam (s:=Paired.segment) isCompact_Icc x h hh
    (fun z hz => (hsize z hz).trans_lt hR₁)
  have ho (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,
      map_neg,hw.2.1,neg_neg]
  refine ⟨P,U,hP,h0,huc,fun z hz => (hb z hz).1,?_⟩
  intro ξ p hp V T H
  obtain ⟨hcV,hmV,hcT,hX⟩ := fields ho (nablaJ J x) ξ hp hh hmean huc
    (fun z hz X => ((hb z hz).1 X).1) hsize
  refine ⟨hcV,hmV,hcT,?_⟩
  intro X d
  obtain ⟨hcH,hmH,hg,hg'⟩ := hX X
  refine ⟨hcH,hmH,hpc _ (hcT.clm_apply continuousOn_const),?_,hg,hg',?_⟩
  · intro z hz
    change J (riemannianExp I₀ M x (h z)) (P z 1 (U z (X + V z X))) = P z 1 (U z (J x X + V z (J x X)))
    rw [((hb z hz).1 _).2,map_add (J x)]
    have he : J x (V z X) = V z (J x X) :=
      MAKH.Transport.V_complex (hJ.2 x) ξ p (h z) X
    rw [he]
  · intro hu F hF z hz y Y
    have hY := hblocks hF (h z) (H X z) ((hsize z hz).trans_lt hr') (hP z hz) (h0 z hz)
    rw [riemannianExp_def x (h z)] at hY
    obtain ⟨hi,h₁,h₂⟩ := hb z hz
    exact vector_error ho ξ hp hA.le hB.le hK.le hC.le (ha x).1 hu ((hsize z hz).trans hr''.le)
      (fun Z => (hi Z).1) h₁ h₂ (P:=P z 1) ((hP z hz).norm (right_mem_Icc.mpr zero_le_one))
      (Y:=Y) hY

end MAKH.Orbit

