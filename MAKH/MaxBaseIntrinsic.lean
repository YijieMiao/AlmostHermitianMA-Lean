module
public import MAKH.MaxBaseAtlas
public import MAKH.MaxBaseRotate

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


/-- The intrinsic maximum is defined by the second variation of φ
along geodesics, normalized by the weight at the center. -/
def tangentPeaks (φ W : M → ℝ) : Set ℝ :=
  {q | ∃ (x : M) (e : TangentSpace I x), ‖e‖ = 1 ∧
    Jet.d2 (tangentPotential I φ W x) 0 e e = q}

/-- Profile values without any choice of a frame. -/
def tangentTrials (φ W : M → ℝ) (A : ℝ → ℝ) (B ρ : ℝ) : Set ℝ :=
  {q | ∃ (x : M) (u : ℝ → TangentSpace I x),
    AEStronglyMeasurable u intervalLaw ∧ (∫ t, u t ∂intervalLaw) = 0 ∧
    (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) ∧ 0 < cost intervalLaw id B u ∧
    (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) / A (cost intervalLaw id B u) = q}

theorem tangent_smooth {φ W : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) (x : M) :
    ContDiff ℝ ∞ (tangentPotential I φ W x) := by
  obtain ⟨_,_,hx,f,hf⟩ := smooth_local_potential hφ hW hw x
  obtain ⟨⟨e,he⟩,hc⟩ := hf _ hx
  apply smooth_unframe e
  rw [← he]
  exact smooth_on_fiber (I:=I) (f:=f) hc

section Atlas
variable {S : Set (M × M)} {φ W : M → ℝ}

omit [CompactSpace M] [IsRiemannianManifold I M] in
theorem tangent_peaks_frame (hs : Function.Surjective (fun z : S => z.1.2))
    (e : ∀ z : S, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I z.1.2)
    (hf : ∀ x, ContDiff ℝ ∞ (tangentPotential I φ W x)) :
    tangentPeaks (I:=I) φ W =
      {q | ∃ (z : S) (a : FrameSpace E), ‖a‖ = 1 ∧ Jet.d2 (tangentPotential I φ W z.1.2 ∘ e z) 0 a a = q} := by
  ext q
  constructor
  · rintro ⟨x,v,hv,hq⟩
    obtain ⟨z,rfl⟩ := hs x
    obtain ⟨a,rfl⟩ := (e z).surjective v
    refine ⟨z,a,by simpa using hv,?_⟩
    rwa [frame_hess (e z) (hf _),map_zero]
  · rintro ⟨z,v,hv,hq⟩
    refine ⟨z.1.2,e z v,by simpa using hv,?_⟩
    rwa [frame_hess (e z) (hf _),map_zero] at hq

omit [CompactSpace M] [IsRiemannianManifold I M] in
theorem tangent_trials_frame (hs : Function.Surjective (fun z : S => z.1.2))
    (e : ∀ z : S, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I z.1.2) (φ W : M → ℝ)
    (A : ℝ → ℝ) (B ρ : ℝ) :
    tangentTrials (I:=I) φ W A B ρ =
      trialValues (fun z : S => tangentPotential I φ W z.1.2 ∘ e z) A B ρ := by
  ext q
  constructor
  · rintro ⟨x,u,hu,hz,hb,hp,rfl⟩
    obtain ⟨z,rfl⟩ := hs x
    obtain ⟨hu',hz',hb'⟩ := frame_feasible (e z).symm hu hz hb
    have ht := trial_of_profile (U:=fun p : S => tangentPotential I φ W p.1.2 ∘ e p)
      (B:=B) (x:=z) A hu' hz' hb' (by rwa [frame_cost])
    rw [frame_cost] at ht
    simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using ht
  · rintro ⟨z,u,hu,hp,hq⟩
    obtain ⟨hu',hz',hb'⟩ := frame_feasible (e z) (Lp.memLp u).aestronglyMeasurable hu.1 hu.2
    refine ⟨z.1.2,e z ∘ u,hu',hz',hb',by rwa [frame_cost],?_⟩
    rw [frame_cost]
    exact hq
end Atlas

theorem tangent_peak_exists [Nonempty M] [Nontrivial (FrameSpace E)] {φ W : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) :
    ∃ K, IsGreatest (tangentPeaks (I:=I) φ W) K := by
  obtain ⟨S,hS,hs,e,_,_,_,_,hc⟩ := compact_frame_coordinates hφ hW hw
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := hs.nonempty
  rw [tangent_peaks_frame hs e (tangent_smooth hφ hW hw)]
  exact moving_peak_exists (U:=fun z : S => tangentPotential I φ W z.1.2 ∘ e z)
    zero_lt_one hc.continuousOn

end MAKH.Profile
