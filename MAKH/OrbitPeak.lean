module

public import MAKH.OrbitVariance

@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]


private theorem weighted_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (ha : 0 ≤ a) (u : V) : ‖a • u‖ = a * ‖u‖ := by
  rw [norm_smul,Real.norm_of_nonneg ha]

theorem scaled_weight {K m w p g : ℝ} (hK : 0 < K) (hm : K/2 < m)
    (hw : 0 < w) (hp : 0 < p) (hg : 0 < g) (hsl : 1 ≤ (2-p)*g) :
    K*w ≤ 4*(m*w*g) := by
  have h2 : 1 ≤ 2 * g := by linarith only [hsl,mul_pos hp hg]
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos (show 0 < m by linarith only [hm,hK]) hw).le,
    mul_lt_mul_of_pos_right hm hw]

theorem fiber_derivatives {φ W : M → ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W)
    (hw : ∀ x, 0 < W x) (x : M) (v : TangentSpace I₀ x) :
    let U := fun y => φ (riemannianExp I₀ M x y)
    let V := tangentPotential I₀ φ W x
    ContDiff ℝ ∞ U ∧ ‖fderiv ℝ U v‖ = W x * ‖fderiv ℝ V v‖ ∧
      ‖Jet.d2 U v‖ = W x * ‖Jet.d2 V v‖ := by
  intro U V
  have hw' := hw x
  have hf : ContDiff ℝ ∞ V := tangent_smooth hφ hW hw x
  have heU : U = fun v => W x • V v + φ x := by
    funext v
    simp only [U,V,tangentPotential,smul_eq_mul]
    field_simp [hw'.ne']
    ring
  have hU : ContDiff ℝ ∞ U := by
    rw [heU]
    exact (contDiff_const (c:=W x) |>.smul hf).add contDiff_const
  have hd := dependent_affine (x:=v) (hf.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
    (Filter.EventuallyEq.of_eq heU)
  rw [hd.1,hd.2,weighted_norm hw'.le (Jet.d2 V v),weighted_norm hw'.le (fderiv ℝ V v)]
  exact ⟨hU,rfl,rfl⟩

theorem profile_weight_slope (a d Z : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {U : V → ℝ}, ContDiff ℝ ∞ U → U 0 ∈ Icc (-Z) 0 →
        ‖fderiv ℝ (profilePhi a d ∘ U) 0‖ ≤ P * ‖fderiv ℝ U 0‖ := by
  have hp := profilePhi_smooth a d
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := -Z) (b := (0:ℝ))).exists_bound_of_continuousOn
    ((hp.fderiv_right (m:=0) (by simp)).continuous.continuousOn)
  refine ⟨max P 0,le_max_right _ _,?_⟩
  intro V _ _ U hu hz
  rw [fderiv_comp 0 (hp.differentiable (by simp) _) (hu.differentiable (by simp) _)]
  exact ((fderiv ℝ (profilePhi a d) (U 0)).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right ((hP _ hz).trans (le_max_left _ _)) (norm_nonneg _))

set_option maxHeartbeats 1900000 in
/-- A variance upper bound on a *single* actual maximizing fibre implies
the scale inequality, with explicit constants and the original weight. -/
theorem scale_on_manifold {φ W : M → ℝ} {θ : ℝ → ℝ} {K B ρ C N D S ε : ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W)
    (hw : ∀ x, 0 < W x) (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 < C) (hB : 8*C+4 < B)
    (hmax : ProfileMaximum (I:=I₀) φ W θ K B ρ C N)
    (hlarge : 16*N ≤ K*ρ*√(1/3))
    (hH : ∀ x (v : TangentSpace I₀ x), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I₀ φ W x) v‖ ≤ C*K)
    (hθ : ContinuousOn θ (Ioi 0)) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    {x : M} {u : ℝ → TangentSpace I₀ x}
    (hme : AEStronglyMeasurable u intervalLaw) (hz : (∫ t, u t ∂intervalLaw) = 0)
    (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) (hpos : 0 < cost intervalLaw id B u)
    (he : paperRatio (I:=I₀) φ W θ B x u = sSup (paperValues (I:=I₀) φ W θ B ρ))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x))
    (hD : 0 ≤ D) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    let r := √(cost intervalLaw id B u)
    let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
    let L := m * W x * Real.exp (-gaugeI θ r)
    r < S → 0 < θ r → θ r ≤ 1 → 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r) →
    fiberSpread e (fun v => φ (riemannianExp I₀ M x v)) u ≤ D*L*ε →
    θ r ≤ 2 * maxConstant B (4*C) D * ε := by
  intro r m L hrs hp hp' hsl hvar
  have hw' := hw x
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hs : cost intervalLaw id B u = r^2 := (Real.sq_sqrt hpos.le).symm
  obtain ⟨hm,_,_,hrep⟩ := paper_profile hφ hmax
  have hm' : K/2 < m := hm
  have hL : 0 < L := mul_pos (mul_pos (by linarith only [hm',hK]) hw') (Real.exp_pos _)
  have hKW : K * W x ≤ 4*L := scaled_weight hK hm' hw' hp (Real.exp_pos _) hsl
  let U := fun v => φ (riemannianExp I₀ M x v)
  let V := tangentPotential I₀ φ W x
  have hU : ContDiff ℝ ∞ U := (fiber_derivatives hφ hW hw x 0).1
  have hH' (v) (hv : ‖v‖ ≤ ρ) : ‖Jet.d2 U v‖ ≤ 4*C*L := by
    have he' : ‖Jet.d2 U v‖ = W x * ‖Jet.d2 V v‖ := (fiber_derivatives hφ hW hw x v).2.2
    rw [he']
    have hb' : ‖Jet.d2 V v‖ ≤ C*K := hH x v hv
    linarith only [mul_le_mul_of_nonneg_left hb' hw'.le,mul_le_mul_of_nonneg_left hKW hC.le]
  have hu : U 0 = φ x := by simp only [U,riemannianExp_zero]
  have hval : (∫ t, U (u t) ∂intervalLaw) - U 0 = m * (W x * penalty θ (cost intervalLaw id B u)) := by
    rw [hu]
    exact (div_eq_iff (mul_pos hw' (show 0 < penalty θ (cost intervalLaw id B u) by
      unfold penalty; positivity)).ne').mp he
  have hpen : m * W x * penalty θ (r^2) = L*r^2 := by
    rw [penalty,Real.sqrt_sq hr.le]
    unfold L
    ring
  rw [hs,← mul_assoc,hpen] at hval
  have hsmall : 2*r/√(1/3) ≤ ρ/2 := by
    have hrN : r ≤ 4*N/K := (hrep x u hme hz hb hpos he).1
    apply (div_le_iff₀ (by positivity : (0:ℝ) < √(1/3))).mpr
    apply le_of_mul_le_mul_left _ hK
    linarith only [(le_div_iff₀ hK).mp hrN,hlarge]
  let : MeasurableSpace (TangentSpace I₀ x) := borel _
  let : BorelSpace (TangentSpace I₀ x) := ⟨rfl⟩
  refine scale_at_peak e hU hρ hL hr hC.le hB (by linarith only [hp']) hp hθ hi hrs hH'
    hme hz hb hs hval hpen hsmall ?_ hD hε hε0 hvar
  intro v hv hvz hvb
  have hv' := hmax.2.2.1 x v hv hvz hvb
  rw [← paperValues_eq hφ,tangent_average hφ W x hv hvb] at hv'
  rw [hu]
  have hv'' := (div_le_iff₀ hw').mp hv'
  exact hv''.trans_eq (by unfold m; ring)

end MAKH.Profile
