module
public import MAKH.AccelExpansion
public import MAKH.AccelFamily
public import MAKH.PairedDrift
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
open MAKH.Paired (law_int ae_segment averaged_vector_error)
local notation "S₀" => MAKH.Paired.segment

set_option maxHeartbeats 2000000 in
/-- MA L1260–1294. The upper bounds a and b are the sizes of the
displacement and of the variation, respectively. The last inequality
uses only the variation of a test covector in the parallel gauge. -/
theorem averaged [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∃ D : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ‖D‖ ≤ K ∧
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ S : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (V z) t),
      (∀ z ∈ S₀, Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x (V z)) (S z)) →
      (∀ z ∈ S₀, ∀ W, S z 0 W = W) →
      (∀ W, ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,S z 1 W⟩ :
        TangentBundle I₀ M)) S₀) →
      ∃ Z : ℝ → TangentSpace I₀ x, ContinuousOn Z S₀ ∧
        (∀ z ∈ S₀, S z 1 (Z z) =
          acceleration (leviCivitaConnection I₀ M) (endpoint x X P (V z) (H z)) 0 ∧
          ‖Z z‖ ≤ K*a ∧ ‖Z z - D (V z)‖ ≤ K*(a+b)*a) ∧
        ‖∫ z, Z z ∂intervalLaw‖ ≤ K*(a+b)*a ∧
        ∀ (g : ℝ → TangentSpace I₀ x →L[ℝ] ℝ) (l : TangentSpace I₀ x →L[ℝ] ℝ) (δ : ℝ),
          ContinuousOn g S₀ → 0 ≤ δ → (∀ z ∈ S₀, ‖g z - l‖ ≤ δ) →
          |∫ z, g z (Z z) ∂intervalLaw| ≤ ‖l‖*(K*(a+b)*a) + δ*(K*a) := by
  obtain ⟨ρ,K,hρ,hK,he⟩ := expansion_uniform (E:=E) (M:=M) hB
  obtain ⟨r,hr,hc⟩ := Orbit.family_chart (E:=E) (M:=M)
  refine ⟨min ρ r,K,lt_min hρ hr,hK,?_⟩
  intro x X hX
  obtain ⟨D,hD,hd⟩ := he x X hX
  refine ⟨D,hD,?_⟩
  intro V H hv hh hm a b ha hρ' hb hB' hva hhb P hp S hS h0 hS'
  obtain ⟨p,hp'⟩ := hc x
  have hx : x ∈ (extChartAt I₀ p).source := by
    have ht := hp' 0 (by simpa) 0 (left_mem_Icc.mpr zero_le_one)
    rwa [maximalGeodesic_zero] at ht
  have ht : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hy z (hz : z ∈ S₀) : riemannianExp I₀ M x (V z) ∈ (extChartAt I₀ p).source := by
    rw [riemannianExp_def]
    exact hp' _ ((hva _ hz).trans_lt (lt_min_iff.mp hρ').2) _ ht
  have hw := field_cont p hx hp hv hh hy
  obtain ⟨Z,hZ,hz⟩ := Orbit.continuous_inverse (x:=x)
    (P:=fun z => S z 1) (fun z h => (hS z h 1 ht).1) hS' hw
  have hu z (h : z ∈ S₀) : ‖Z z‖ ≤ K*a ∧ ‖Z z - D (V z)‖ ≤ K*(a+b)*a := by
    obtain ⟨h1,h2⟩ := hd (V z) (H z) ((hva _ h).trans (lt_min_iff.mp hρ').1.le)
      ((hhb _ h).trans hB') P hp (S z) (hS z h) (h0 z h) (Z z) (hz z h).1
    exact ⟨h1.trans (by gcongr;exact hva _ h),
      h2.trans (by gcongr <;> first | exact hva _ h | exact hhb _ h)⟩
  refine ⟨Z,hZ,fun z h => ⟨(hz z h).1,hu z h⟩,?_,?_⟩
  · have hi := norm_integral_le_of_norm_le_const (μ:=intervalLaw)
      (ae_segment.mono fun z h => (hu z h).2)
    have hi' : Integrable (fun z => D (V z)) intervalLaw :=
      law_int (D.continuous.comp_continuousOn hv)
    rw [integral_sub (law_int hZ) hi',D.integral_comp_comm (law_int hv),hm,map_zero,sub_zero] at hi
    simpa using hi
  · intro g l δ hg hδ hd'
    exact averaged_vector_error hv hm hZ hg D l hδ (fun _ h => (hu _ h).2)
      (fun _ h => (hu _ h).1) hd'

end MAKH.Accel
