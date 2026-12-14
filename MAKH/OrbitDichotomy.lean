module

public import MAKH.OrbitPeak
public import MAKH.TraceConverseNorm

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

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint

set_option maxHeartbeats 4000000 in
/-- Without any regularity or endpoint comparison hypothesis, a solution
beyond a uniform bound has large Hilbert-Schmidt spread at *every*
maximizer, for every orthonormal basis. The factor multiplying the Dini
error is fixed before the solution is chosen. -/
theorem orbit_variance_alternative (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ G₁ G₂ : ℝ, 0 < ρ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ D δ k : ℝ, 0 ≤ D → 0 < δ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T) ∨
      (k < K ∧ 0 < K ∧ K/2 < m ∧ m ≤ C*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
        ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
        (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
        0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
        let r := √(cost intervalLaw id B u)
        let L := m * W x * Real.exp (-gaugeI θ r)
        0 < r ∧ r < δ ∧ r < R/2 ∧ θ r ≤ 1 ∧ |r * deriv θ r| ≤ 1 ∧
        K * W x ≤ 4*L ∧ 1 ≤ L ∧ ‖fderiv ℝ (fun v => profilePhi a d (φ (riemannianExp I₀ M x v))) 0‖ ≤ G₂ ∧
        (∀ v : TangentSpace I₀ x, ‖v‖ ≤ ρ →
          ‖fderiv ℝ (fun v => φ (riemannianExp I₀ M x v)) v‖ ≤ G₁ ∧
          ‖Jet.d2 (fun v => φ (riemannianExp I₀ M x v)) v‖ ≤ (2*C)*L) ∧
        (∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
          D * L * √(Ω r + r) < fiberSpread e (fun v => φ (riemannianExp I₀ M x v)) u) ∧
        ∃ g : ℝ → TangentSpace I₀ x, g =ᵐ[intervalLaw] u ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
            ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)) := by
  obtain ⟨B,C,hB,hC,hBC,hprofile⟩ := dini_profile_with_controls hd hn hj hw hχ hg hR hR'
    hm hΩ₀ hΩ (dini_half_implies_one hR hm hΩ₀ hD) A
  obtain ⟨hmo,hl',hi'⟩ := (scale_inputs hR hm hΩ₀).2 hD
  obtain ⟨θ,hs,hmon,hp,hi,ho,ht,hgain,_⟩ := scale_lemma hR hmo hl' hi'
  obtain ⟨s,hs',hsR,hslope⟩ := gauge_slope_window (half_pos hR) (hmon.monotoneOn _)
    (fun t h => (hp t h.1).le) hi
  have ht0 : Tendsto (fun t => Ω t + t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hΩ.add (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  obtain ⟨s',hs'',heps⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht0.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨G,hG,hgrad⟩ := (global_estimates hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ A).2
    (dini_half_implies_one hR hm hΩ₀ hD)
  obtain ⟨Z,_,hzero⟩ := uniform_zero_order hd hj hw hχ A
  refine ⟨B,2*C,hB,by positivity,θ,hs,hmon,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,L,N,hρ,hL,hN,hmx⟩ := hprofile θ _ (half_pos hR) hs.continuousOn
    (hmon.monotoneOn _) (fun t h => (hp t h.1).le) hi hgain (profilePhi a d) (profilePhi_smooth _ _)
  obtain ⟨D₁,hD₁,hweight⟩ := profile_weight_slope a d Z
  let w₀ := Real.exp (-(a/d)*(Real.exp (d*Z)-1))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  refine ⟨ρ,L,D₁*L,hρ,hL,mul_nonneg hD₁ hL,?_⟩
  intro D δ k hD' hδ
  have hconst : 0 ≤ 2 * maxConstant B (4*C) D := by
    unfold maxConstant radialConstant lineConstant
    positivity
  obtain ⟨s₃,hs₃,hderθ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))
  obtain ⟨η,hη,hgap⟩ := vanishing_strict ho hp hconst (lt_min hδ (lt_min hs' (lt_min hs'' hs₃)))
  let P := max N (max (max k (4/w₀)) (4*L/η))
  have hp' : 0 < P := lt_max_of_lt_left hN
  obtain ⟨T,hT,hb⟩ := controlled_peak hd hj hw hχ hg hG.le hp'
  refine ⟨T,hT,?_⟩
  intro φ F b hu hφ hF hmod W K m
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := (profilePhi_smooth a d).exp.contMDiff.comp hφ
  have hw' (x) : 0 < W x := Real.exp_pos _
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨q,hq⟩ := tangent_peak_exists hφ hW hw'
  have hval := hessianValues_eq hφ hW hw'
  have hK : IsGreatest (tangentPeaks (I:=I₀) φ W) K := by
    unfold K
    rw [hval,hq.csSup_eq]
    exact hq
  have hpK : IsGreatest (hessianValues (I:=I₀) φ W) K := by rwa [hval]
  rcases le_or_gt K P with hsmall|hlarge
  · left
    apply hb φ F W b hu hφ (hgrad φ F b hu hF hmod).2 _ (fun _ hy => (hpK.2 hy).trans hsmall)
    intro x
    obtain ⟨hl,hr⟩ := ((hzero φ F b hu hF).2 x).1
    exact ⟨Real.exp_pos _,(profile_weight_interval a d Z (φ x) ha hd' hl hr).2⟩
  right
  obtain ⟨hNK,hkK₀,hrK⟩ := (max_lt_iff.mp hlarge).imp_right max_lt_iff.mp
  obtain ⟨hprof,hth,hder⟩ := hmx φ F b K hu hφ hF hmod hK hNK.le
  obtain ⟨hlo,hhi,hatt,hmax⟩ := paper_profile hφ hprof
  obtain ⟨hkK,hKw⟩ := max_lt_iff.mp hkK₀
  have hK₀ := hp'.trans hlarge
  refine ⟨hkK,hK₀,hlo,hhi,hatt,?_⟩
  intro x u hme hz hu' hpos he r L'
  obtain ⟨hr,hsmooth⟩ := hmax x u hme hz hu' hpos he
  have hrp : 0 < r := Real.sqrt_pos.mpr hpos
  have hrη : r < η := lt_of_le_of_lt hr ((div_lt_iff₀ (hp'.trans hlarge)).mpr
    (by rw [mul_comm η]; exact (div_lt_iff₀ hη).mp hrK))
  obtain ⟨hsz,hcontr⟩ := hgap r ⟨hrp,hrη.le⟩
  obtain ⟨hrδ,hrs,hrsₘ⟩ := (lt_min_iff.mp hsz).imp_right lt_min_iff.mp
  obtain ⟨hrs',hr₃⟩ := lt_min_iff.mp hrsₘ
  obtain ⟨hθr,hsl⟩ := hslope r ⟨hrp,hrs.le⟩
  have hε : √(Ω r + r) ≤ 1 := by
    have hε' : Ω r + r < 1 := heps (show r ∈ Ioc 0 s' from ⟨hrp,hrs'.le⟩)
    simpa using Real.sqrt_le_sqrt hε'.le
  obtain ⟨hl,hz'⟩ := ((hzero φ F b hu hF).2 x).1
  have hwx : w₀ ≤ W x ∧ W x ≤ 1 := profile_weight_interval a d Z _ ha hd' hl hz'
  have hKW : K * W x ≤ 4*L' := scaled_weight hK₀ hlo (hw' x) (hp r hrp) (Real.exp_pos _) hsl
  have hL' : 1 ≤ L' := by
    linarith only [hKW,(div_lt_iff₀ hw₀).mp hKw,mul_le_mul_of_nonneg_left hwx.1 hK₀.le]
  let U := fun v => φ (riemannianExp I₀ M x v)
  have hdU (v) (hv : ‖v‖ ≤ ρ) :
      ‖fderiv ℝ U v‖ ≤ L ∧ ‖Jet.d2 U v‖ ≤ 2*(2*C)*L' := by
    obtain ⟨_,h1,h2⟩ := fiber_derivatives hφ hW hw' x v
    unfold U
    rw [h1,h2]
    obtain ⟨hg',hh'⟩ := hder x v hv
    constructor
    · exact (mul_le_mul_of_nonneg_left hg' (hw' x).le).trans (mul_le_of_le_one_left hL hwx.2)
    · linarith only [mul_le_mul_of_nonneg_left hh' (hw' x).le,mul_le_mul_of_nonneg_left hKW hC.le]
  have hdw : ‖fderiv ℝ (profilePhi a d ∘ U) 0‖ ≤ D₁*L := by
    have hU0 : U 0 ∈ Icc (-Z) 0 := by simpa only [U,riemannianExp_zero,Set.mem_Icc] using And.intro hl hz'
    exact (hweight (fiber_derivatives hφ hW hw' x 0).1 hU0).trans
      (mul_le_mul_of_nonneg_left (hdU 0 (by simpa using hρ.le)).1 hD₁)
  have hq : |r * deriv θ r| < 1 := hderθ (show r ∈ Ioc 0 s₃ from ⟨hrp,hr₃.le⟩)
  refine ⟨hrp,hrδ,hrs.trans_le hsR,hθr,hq.le,hKW,hL',hdw,hdU,?_,hsmooth⟩
  intro ι inst e
  apply lt_of_not_ge
  intro hv
  exact hcontr.not_ge (scale_on_manifold hφ hW hw' hρ (hp'.trans hlarge) hC hBC hprof
    hth (fun y v hy => (hder y v hy).2) hs.continuousOn hi hme hz hu' hpos he e
    hD' hε (Real.sqrt_nonneg _) (hrs.trans_le hsR) (hp r hrp) hθr hsl hv)

end MAKH.Profile
