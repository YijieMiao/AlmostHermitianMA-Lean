module
public import MAKH.MaxBaseIntrinsic

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

variable {φ W : M → ℝ} {θ : ℝ → ℝ} {K B ρ C R L : ℝ}

set_option maxHeartbeats 1500000 in
/-- MA §3.1, attainment and comparison for the intrinsic family of all
tangent spaces, assuming the two normal-coordinate derivative bounds. -/
theorem riemannian_max (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 8*C+4 < B)
    (hl : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖fderiv ℝ (tangentPotential I φ W x) v‖ ≤ L)
    (hc : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I φ W x) v‖ ≤ C*K)
    (hpeak : IsGreatest (tangentPeaks (I:=I) φ W) K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hgain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) :
    let m := sSup (tangentTrials (I:=I) φ W (penalty θ) B ρ)
    K/2 < m ∧ m ≤ 2*C*K ∧
    (∀ x (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) ≤
        m * penalty θ (cost intervalLaw id B u)) ∧
    ∃ (x : M) (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw ∧
      (∫ t, u t ∂intervalLaw) = 0 ∧ (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) ∧
      0 < cost intervalLaw id B u ∧
      (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) =
        m * penalty θ (cost intervalLaw id B u) := by
  obtain ⟨S,hS,hs,e,h,h0,hjU,_,hj⟩ := compact_frame_coordinates hφ hW hw
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let U := fun z : S => tangentPotential I φ W z.1.2 ∘ e z
  have hf := tangent_smooth hφ hW hw
  have hl' (z : S) (v : FrameSpace E) (hv : ‖v‖ ≤ ρ) : ‖fderiv ℝ (U z) v‖ ≤ L :=
    (frame_bounds (e z) (hf _) v).1.trans_le (hl _ _ (by simpa using hv))
  have hc' (z : S) (v : FrameSpace E) (hv : ‖v‖ ≤ ρ) : ‖Jet.d2 (U z) v‖ ≤ C*K :=
    (frame_bounds (e z) (hf _) v).2.trans_le (hc _ _ (by simpa using hv))
  rw [tangent_peaks_frame hs e hf] at hpeak
  rw [tangent_trials_frame hs e]
  obtain ⟨hm,hm',hmax,z,u,hu,hpos,he⟩ := moving_center_max (U:=U)
    hρ hK hC hL hB h h0 hjU.continuousOn hj.continuousOn hl' hc' hpeak hθ hi hr hp hgain
  refine ⟨hm,hm',?_,?_⟩
  · intro y v hv hz hb
    obtain ⟨w,rfl⟩ := hs y
    obtain ⟨hv',hz',hb'⟩ := frame_feasible (e w).symm hv hz hb
    have hu' := hmax w _ hv' hz' hb'
    rw [frame_cost] at hu'
    simpa only [U,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using hu'
  · obtain ⟨hv,hz,hb⟩ := frame_feasible (e z) (Lp.memLp u).aestronglyMeasurable hu.1 hu.2
    refine ⟨z.1.2,e z ∘ u,hv,hz,hb,by rwa [frame_cost],?_⟩
    rw [frame_cost]
    exact he

/-- Agreement with the paper's uncentered numerator and external weight. -/
theorem tangent_average (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (W : M → ℝ)
    (x : M) {u : ℝ → TangentSpace I x} (hu : AEStronglyMeasurable u intervalLaw)
    (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) :
    (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) =
      ((∫ t, φ (riemannianExp I M x (u t)) ∂intervalLaw) - φ x) / W x := by
  have hg := (tangent_smooth hφ (contMDiff_const (c:=(1:ℝ))) (fun _ => zero_lt_one) x).continuous
  have hc : Continuous (fun v : TangentSpace I x => φ (riemannianExp I M x v)) := by
    convert hg.add (continuous_const (y:=φ x)) using 1
    funext v
    simp [tangentPotential]
  have hi := profile_integrable hc hu hb
  unfold tangentPotential
  rw [integral_div,integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]

end MAKH.Profile
