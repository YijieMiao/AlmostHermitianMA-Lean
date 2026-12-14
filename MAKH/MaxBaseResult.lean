module
public import MAKH.MaxBaseCenter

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


/-- The conclusions of MA Lemma 3.1, including the explicit radius
estimate for every maximizer and separate uniform bounds for g and g'. -/
def ProfileMaximum (φ W : M → ℝ) (θ : ℝ → ℝ) (K B ρ C L : ℝ) : Prop :=
  let m := sSup (tangentTrials (I:=I) φ W (penalty θ) B ρ)
  K/2 < m ∧ m ≤ 2*C*K ∧
  (∀ x (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw →
    (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
    (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) ≤ m * penalty θ (cost intervalLaw id B u)) ∧
  (∃ (x : M) (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw ∧
    (∫ t, u t ∂intervalLaw) = 0 ∧ (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) ∧
    0 < cost intervalLaw id B u ∧
    (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) =
      m * penalty θ (cost intervalLaw id B u)) ∧
  ∀ x (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw →
    (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
    0 < cost intervalLaw id B u →
    (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) = m * penalty θ (cost intervalLaw id B u) →
    let r := √(cost intervalLaw id B u)
    r ≤ 4*L/K ∧ ∃ g : ℝ → TangentSpace I x, g =ᵐ[intervalLaw] u ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
        ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)

variable {φ W : M → ℝ} {θ : ℝ → ℝ} {K C L B R ρ : ℝ}

set_option maxHeartbeats 1800000 in
theorem profile_max_of_bounds (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 8*C+4 < B) (hlarge : 16*L ≤ K*ρ*√(1/3))
    (hl : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖fderiv ℝ (tangentPotential I φ W x) v‖ ≤ L)
    (hc : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I φ W x) v‖ ≤ C*K)
    (hpeak : IsGreatest (tangentPeaks (I:=I) φ W) K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hgain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) :
    ProfileMaximum (I:=I) φ W θ K B ρ C L := by
  obtain ⟨hm,hmu,hmax,ha⟩ := riemannian_max hφ hW hw hρ hK hC hL hB hl hc
    hpeak hθ hi hr (fun t ht => (hp t ht).2) hgain
  refine ⟨hm,hmu,hmax,ha,?_⟩
  intro x u hu hz hb hpos he
  let : MeasurableSpace (TangentSpace I x) := borel _
  let : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have h0 : tangentPotential I φ W x 0 = 0 := by simp [tangentPotential]
  obtain ⟨hr',_,_,g,_,hg,_,ht⟩ := every_maximizer_smooth hρ hK hC hL hB hlarge
    (tangent_smooth hφ hW hw x) h0 (hl x) (hc x) hθ hi hr hp hm (hmax x) hu hz hb hpos he
  refine ⟨hr',g,hg,?_⟩
  intro t h
  obtain ⟨hd,_,_,h₁,_,h₂⟩ := ht t h
  exact ⟨hd,h₁,h₂⟩

theorem center_grad_bound (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) {w G : ℝ} (hw : 0 < w) (hmin : ∀ y, w ≤ W y)
    (hG : 0 ≤ G) (hg : ∀ y, ‖mvfderiv I φ y‖ ≤ G) (x : M) :
    ‖fderiv ℝ (tangentPotential I φ W x) 0‖ ≤ G/w := by
  have hp (y) := hw.trans_le (hmin y)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [(normal_jet hφ hW hp x X).1,norm_div,Real.norm_of_nonneg (hp _).le,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (((mvfderiv I φ x).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (hg x) (norm_nonneg X))) hw (hmin x)

end MAKH.Profile
