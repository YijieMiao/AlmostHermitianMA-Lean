module
public import MAKH.AccelIntegrated
public import MAKH.GeoPathBlocks
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

open MeasureTheory MAKH.Profile
open MAKH.Paired (law_int ae_segment endpointB endpoint_cont)
local notation "S₀" => MAKH.Paired.segment
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- The averaged endpoint estimate, with the transverse parallel family constructed. -/
theorem radial_hessian {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ L : ℝ, 0 ≤ L →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ L*‖U‖*‖W‖) →
      let y := fun z => endpoint x X P (V z) (H z)
      let R := fun z => deriv (deriv (φ ∘ y z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (V z) 1)
        (curveVelocity I₀ (y z) 0) (curveVelocity I₀ (y z) 0)
      ContinuousOn R S₀ ∧ ContinuousOn T S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,T z ∂intervalLaw| ≤
        ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + L*a*(K*a) := by

  obtain ⟨ρ,K,hρ,hK,hi⟩ := integrated (E:=E) (M:=M) hB
  obtain ⟨r,hr,hc⟩ := Orbit.family_chart (E:=E) (M:=M)
  obtain ⟨δ,hδ,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  refine ⟨min ρ (min r δ),K,lt_min hρ (lt_min hr hδ),hK,?_⟩
  intro x X hX V H hv hH hm a b ha ha' hb hb' hva hhb P hp
  obtain ⟨p,hp'⟩ := hc x
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  choose! S hS h0 using fun z (hz : z ∈ S₀) => radial_transport hn (V z) ((hva z hz).trans_lt h₄)
  refine hi x X hX V H hv hH hm a b ha h₁ hb hb' hva hhb P hp S hS h0 ?_
  intro W
  have h : ContinuousOn (fun z => (⟨riemannianExp I₀ M x (V z),S z 1 W⟩ : TangentBundle I₀ M)) S₀ :=
    Orbit.parallel_cont (x:=x) isCompact_Icc hv p
      (fun z hz => hp' (V z) ((hva z hz).trans_lt h₃)) hS h0 (fun _ => W) continuousOn_const
  refine h.congr fun z _ => ?_
  dsimp only
  rw [riemannianExp_def]

end MAKH.Accel
