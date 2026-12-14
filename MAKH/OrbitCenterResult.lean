module

public import MAKH.OrbitCenterVariation
public import MAKH.OrbitCenterUniform

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M] [CompactSpace M]
  {φ w : M → ℝ} {θ : ℝ → ℝ} {x : M} {h : ℝ → TangentSpace I x}
  {m B r R ρ δ : ℝ} {F : Frame (I:=I) x}

variable {K C G : ℝ}

omit [I.Boundaryless] [CompactSpace M] [IsRiemannianManifold I M] in
theorem ratio_congr {W : M → ℝ} {g : ℝ → TangentSpace I x} (he : g =ᵐ[intervalLaw] h) :
    paperRatio (I:=I) φ W θ B x g = paperRatio (I:=I) φ W θ B x h := by
  unfold paperRatio
  rw [profile_cost_congr he B]
  have hh : (∫ t,φ (riemannianExp I M x (g t)) ∂intervalLaw) =
      ∫ t,φ (riemannianExp I M x (h t)) ∂intervalLaw :=
    integral_congr_ae (he.mono fun _ ht => by simp only [ht])
  rw [hh]

set_option maxHeartbeats 1600000 in
/-- The smooth representative of each maximizing profile works in every
smooth isometric frame. Passing to this representative changes neither
the variance cost nor the endpoint integral. All estimates are at the
actual positive maximizing radius. -/
theorem from_profile (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R))
    (hd : 0 < δ) (hd' : δ ≤ ρ)
    (ht : 4*G/K < R) (ht' : 2*(4*G/K)/√(1/3) ≤ δ/2)
    (hmax : ProfileMaximum (I:=I) φ (fun y => Real.exp (w y)) θ K B ρ C G)
    (hh : AEStronglyMeasurable h intervalLaw) (hz : (∫ z,h z ∂intervalLaw) = 0)
    (hb : ∀ᵐ z ∂intervalLaw, ‖h z‖ ≤ ρ) (hp : 0 < cost intervalLaw id B h)
    (he : paperRatio (I:=I) φ (fun y => Real.exp (w y)) θ B x h =
      sSup (paperValues (I:=I) φ (fun y => Real.exp (w y)) θ B ρ)) :
    let W := fun y => Real.exp (w y)
    let m := sSup (paperValues (I:=I) φ W θ B ρ)
    let r := √(cost intervalLaw id B h)
    let p := 2-θ r
    let q := r * deriv (fun s => 2-θ s) r
    let L := m * W x * Real.exp (-gaugeI θ r)
    K/2 < m ∧ m ≤ 2*C*K ∧ IsGreatest (paperValues (I:=I) φ W θ B ρ) m ∧
      r ∈ Ioo 0 R ∧ r ≤ 4*G/K ∧ q ≤ 0 ∧
      ∃ g : ℝ → TangentSpace I x, g =ᵐ[intervalLaw] h ∧
        (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ g z ∧ ‖g z‖ ≤ 2*r/√(1/3) ∧
          ‖deriv g z‖ ≤ 2*r/√(1/3)) ∧
        ∀ F : Frame (I:=I) x, SmoothFrame δ F →
          Data m δ B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) g ∧
          Maximizes m δ B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) g := by
  intro W m r p q L
  obtain ⟨hlo,hup,hm,hsmooth⟩ := paper_profile hφ hmax
  obtain ⟨hr,g,hg,hg'⟩ := hsmooth x h hh hz hb hp he
  have hr' : r ∈ Ioo 0 R := ⟨Real.sqrt_pos.mpr hp,hr.trans_lt ht⟩
  have hq := (quadratic_gauge hr' hs hθ hi).2.2.2.2.2
  refine ⟨hlo,hup,hm,hr',hr,hq,g,hg,hg',?_⟩
  intro F hF
  have hg₀ : (∫ z,g z ∂intervalLaw) = 0 := (integral_congr_ae hg).trans hz
  have hgc : ContinuousOn g Paired.segment :=
    fun z hz => (hg' z hz).1.continuousAt.continuousWithinAt
  have hgb (z) (hz : z ∈ Paired.segment) : ‖g z‖ ≤ δ/2 := by
    refine (hg' z hz).2.1.trans (le_trans ?_ ht')
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) (by positivity)
  have heq : cost intervalLaw id B g = r^2 :=
    (profile_cost_congr hg B).trans (Real.sq_sqrt hp.le).symm
  exact ⟨data hF hd hφ hw hgc hgb hg₀ hr' heq hs hθ hi,
    maximizes hF.1 hd' hm ((ratio_congr hg).trans he)
      ((profile_cost_congr hg B).symm ▸ hp)⟩

end MAKH.OrbitCenter
