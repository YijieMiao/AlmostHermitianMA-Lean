module
public import MAKH.MaxBaseDini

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

/-- Weighted Rayleigh quotients of the covariant real Hessian. -/
def hessianValues (φ W : M → ℝ) : Set ℝ :=
  {q | ∃ (x : M) (X : TangentSpace I x), ‖X‖ = 1 ∧
    (W x)⁻¹ * hessian I φ x X X = q}

/-- Numerator and denominator in the paper, before centering and
normalizing the potential. -/
def paperRatio (φ W : M → ℝ) (θ : ℝ → ℝ) (B : ℝ) (x : M) (u : ℝ → TangentSpace I x) : ℝ :=
  ((∫ t, φ (riemannianExp I M x (u t)) ∂intervalLaw) - φ x) /
    (W x * penalty θ (cost intervalLaw id B u))

def paperValues (φ W : M → ℝ) (θ : ℝ → ℝ) (B ρ : ℝ) : Set ℝ :=
  {q | ∃ (x : M) (u : ℝ → TangentSpace I x),
    AEStronglyMeasurable u intervalLaw ∧ (∫ t, u t ∂intervalLaw) = 0 ∧
    (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) ∧ 0 < cost intervalLaw id B u ∧
    paperRatio (I:=I) φ W θ B x u = q}

variable {φ W : M → ℝ} {θ : ℝ → ℝ} {K L C B ρ : ℝ}

theorem hessianValues_eq (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) :
    hessianValues (I:=I) φ W = tangentPeaks (I:=I) φ W := by
  have he (x : M) (X : TangentSpace I x) :
      (W x)⁻¹ * hessian I φ x X X = Jet.d2 (tangentPotential I φ W x) 0 X X := by
    rw [(normal_jet hφ hW hw x X).2,div_eq_inv_mul]
  ext q
  simp only [hessianValues,tangentPeaks,mem_ofPred_eq,he]

theorem ratio_identity (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {x : M} {u : ℝ → TangentSpace I x}
    (hu : AEStronglyMeasurable u intervalLaw)
    (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) :
    paperRatio (I:=I) φ W θ B x u =
      (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) / penalty θ (cost intervalLaw id B u) := by
  rw [paperRatio,tangent_average hφ W x hu hb,div_div]

theorem paperValues_eq (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    paperValues (I:=I) φ W θ B ρ = tangentTrials (I:=I) φ W (penalty θ) B ρ := by
  ext q
  constructor
  · rintro ⟨x,u,hu,hz,hb,hp,hq⟩
    exact ⟨x,u,hu,hz,hb,hp,(ratio_identity hφ hu hb).symm.trans hq⟩
  · rintro ⟨x,u,hu,hz,hb,hp,hq⟩
    exact ⟨x,u,hu,hz,hb,hp,(ratio_identity hφ hu hb).trans hq⟩

set_option maxHeartbeats 1200000 in
theorem paper_profile (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (h : ProfileMaximum (I:=I) φ W θ K B ρ C L) :
    let m := sSup (paperValues (I:=I) φ W θ B ρ)
    K/2 < m ∧ m ≤ 2*C*K ∧ IsGreatest (paperValues (I:=I) φ W θ B ρ) m ∧
    ∀ x (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      0 < cost intervalLaw id B u → paperRatio (I:=I) φ W θ B x u = m →
      let r := √(cost intervalLaw id B u)
      r ≤ 4*L/K ∧ ∃ g : ℝ → TangentSpace I x, g =ᵐ[intervalLaw] u ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
          ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3) := by
  obtain ⟨hm,hm',hmax,⟨x,u,hu,hz,hb,hp,he⟩,hs⟩ := h
  have hpos (t : ℝ) (ht : 0 < t) : 0 < penalty θ t := mul_pos ht (Real.exp_pos _)
  rw [paperValues_eq hφ]
  refine ⟨hm,hm',⟨⟨x,u,hu,hz,hb,hp,(div_eq_iff (hpos _ hp).ne').mpr he⟩,?_⟩,?_⟩
  · rintro _ ⟨y,v,hv,hv₁,hv₂,hv₃,rfl⟩
    exact (div_le_iff₀ (hpos _ hv₃)).mpr (hmax y v hv hv₁ hv₂)
  · intro y v hv hv₁ hv₂ hv₃ hv₄
    exact hs y v hv hv₁ hv₂ hv₃ ((div_eq_iff (hpos _ hv₃).ne').mp
      ((ratio_identity hφ hv hv₂).symm.trans hv₄))

end MAKH.Profile
