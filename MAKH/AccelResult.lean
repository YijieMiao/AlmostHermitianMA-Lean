module
public import MAKH.AccelRadial
public import MAKH.OrbitCenterCov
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
open MAKH.Paired (Data Maximizes Q weightForm)
open MAKH.OrbitCenter (SmoothFrame Frame)
local notation "S₀" => MAKH.Paired.segment
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

set_option maxHeartbeats 2300000 in
/-- MA §3, acceleration contribution to the second variation. Both
parallel developments and the fixed smooth isometric frame are supplied
by the geometry. The constants precede the profile, weight and solution.
The first derivative of the frame changes the chosen test field. -/
theorem radial_comparison {B : ℝ} (hB : 1 ≤ B) :
    ∃ δ R C K : ℝ, 0 < δ ∧ 0 < R ∧ 0 < C ∧ 0 < K ∧
      ∀ x : M, ∃ F : Frame (I:=I₀) x, SmoothFrame δ F ∧
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
        (A : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x), Radial (x:=x) X P ∧
        A = deriv (gauge x F X P) 0 ∧ ‖A‖ ≤ C ∧
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ (h H : ℝ → TangentSpace I₀ x) (w : TangentSpace I₀ x → ℝ) (ψ : ℝ → ℝ)
        (m ρ B₀ r p q L : ℝ),
      Data m ρ B₀ r p q L (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h →
      Maximizes m ρ B₀ (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h →
      ContinuousOn H S₀ → (∫ z,H z ∂intervalLaw) = 0 →
      ∀ a b N : ℝ, 0 ≤ a → a < R → 0 ≤ b → b ≤ B → 0 ≤ N →
      (∀ z ∈ S₀, ‖h z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ N*‖U‖*‖W‖) →
      let Y := fun z => H z + A (h z)
      let u := OrbitCenter.base (I:=I₀) φ x
      let U := OrbitCenter.endpoint φ F
      let v := fun z => curveVelocity I₀ (endpoint x X P (h z) (H z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) (v z) (v z)
      ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧
      (∀ z ∈ S₀, ‖Y z‖ ≤ b + C*a) ∧ ContinuousOn T S₀ ∧
      0 ≤ Q B₀ r p q L u w U h X Y ∧
      |Q B₀ r p q L u w U h X Y -
        (L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B₀ r p q (fderiv ℝ w 0 X) h H) +
        fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z,T z ∂intervalLaw)| ≤
          ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + N*a*(K*a) := by
  obtain ⟨δ,C,hδ,hC,hF⟩ := OrbitCenter.uniform_cov_frames (I:=I₀) (M:=M)
  obtain ⟨R,K,hR,hK,hh⟩ := radial_hessian (E:=E) (M:=M) (zero_lt_one.trans_le hB)
  refine ⟨δ,R,C,K,hδ,hR,hC,hK,?_⟩
  intro x
  obtain ⟨F,hf,hb,_⟩ := hF x
  refine ⟨F,hf,?_⟩
  intro X hX
  obtain ⟨P,hp⟩ := radial_exists X
  let A := deriv (gauge x F X P) 0
  have hA : ‖A‖ ≤ C := gauge_slope x hf hδ hp hC.le (fun Z => hb X Z hX)
  refine ⟨P,A,hp,rfl,hA,?_⟩
  intro φ hφ h H w ψ m ρ B₀ r p q L hd hm hH hH₀ a b N ha ha' h₁ h₂ hN ha₀ hb₀ hk Y u U v T
  obtain ⟨hY,hY₀,_,hpos,he⟩ := radial_Q x hf hδ hp hφ hd hm hH hH₀
  obtain ⟨_,ht,hi⟩ := hh x X (hX.trans_le hB) h H hd.2.1 hH hd.2.2.2.1
    a b ha ha' h₁ h₂ ha₀ hb₀ P hp φ hφ N hN hk
  refine ⟨hY,hY₀,?_,ht,hpos,?_⟩
  · intro z hz
    exact (norm_add_le _ _).trans (add_le_add (hb₀ z hz) ((A.le_opNorm _).trans
      (mul_le_mul hA (ha₀ z hz) (norm_nonneg _) hC.le)))
  · rw [he,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hi

end MAKH.Accel
