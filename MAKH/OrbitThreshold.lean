module

public import MAKH.MaxBaseLemma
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

theorem vanishing_strict {Ω θ : ℝ → ℝ}
    (ho : (fun r => √(Ω r + r)) =o[𝓝[>] 0] θ) (hp : ∀ t, 0 < t → 0 < θ t)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Ioc 0 η, r < δ ∧ D * √(Ω r + r) < θ r := by
  have hd : 0 < D + 1 := by positivity
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ ∧ D * √(Ω r + r) < θ r := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ho (inv_pos.mpr hd),
      self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hr' hx
    have hθ := hp r hr'
    simp only [Real.norm_eq_abs, abs_of_pos hθ, abs_of_nonneg (Real.sqrt_nonneg _)] at hr
    have hh := (le_inv_mul_iff₀ hd).mp hr
    refine ⟨hx,?_⟩
    rcases (Real.sqrt_nonneg (Ω r+r)).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]; exact hθ
    · linarith only [hh,hz]
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp he

set_option maxHeartbeats 1500000 in
/-- Both signs of the covariant Hessian and the trace are bounded when
the weighted largest eigenvalue is bounded above. -/
theorem controlled_peak (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {G P : ℝ} (hG : 0 ≤ G) (hP : 0 < P) :
    ∃ T : ℝ, 0 < T ∧ ∀ (φ F W : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) → (∀ x, W x ∈ Ioc 0 1) →
      P ∈ upperBounds (hessianValues (I:=I₀) φ W) →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T := by
  obtain ⟨A,hA,ha⟩ := paired_lower hj hw hχ (center_metric _ _ hg) hG n
  obtain ⟨C,hC,hc⟩ := trace_converse_sup hd hj hw hχ hg
  refine ⟨max (A+P) (C*(1+(A+P))), lt_max_of_lt_left (by positivity),?_⟩
  intro φ F W b hs hφ hgrad hw' hpeak
  have hUpper (x : M) (X : TangentSpace I₀ x) (hX : ‖X‖ = 1) : hessian I₀ φ x X X ≤ P := by
    have hh : (W x)⁻¹ * hessian I₀ φ x X X ≤ P := hpeak ⟨x,X,hX,rfl⟩
    exact ((inv_mul_le_iff₀ (hw' x).1).mp hh).trans (mul_le_of_le_one_left hP.le (hw' x).2)
  have hH : hessianSup (E:=E) φ ≤ A+P := by
    apply (hessianSup_le_iff_unit hφ (by positivity)).mpr
    intro x X hX
    obtain ⟨Y,hY,hxy⟩ := ha φ F b hs (fun z => mvf_bound (hgrad z)) x X hX
    exact abs_le.mpr ⟨by linarith only [hxy,hUpper x Y hY],
      by linarith only [hA,hUpper x X hX]⟩
  obtain ⟨τ,hτ,_,ht⟩ := (hc φ F b hs hφ).exists
  exact ⟨le_max_of_le_left hH,τ,hτ, le_max_of_le_right
    (ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hH) hC.le))⟩

set_option maxHeartbeats 2800000 in
/-- Quantitative alternative at exactly the maxima of Lemma 3.1.
For any fixed weight and fixed error constant, beyond a uniform bound
every maximizing profile violates the scale inequality in §3.4. Proving
the opposite inequality at these maxima requires the geometric part of
Lemmas 3.3 and 3.4. This theorem does not assume that inequality. -/
theorem orbit_alternative (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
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
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ D δ k : ℝ, 0 ≤ D → 0 < δ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T) ∨
      (k < K ∧ K/2 < m ∧ m ≤ C*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
        ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
        (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
        0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
        let r := √(cost intervalLaw id B u)
        0 < r ∧ r < δ ∧ D * √(Ω r + r) < θ r ∧
        ∃ g : ℝ → TangentSpace I₀ x, g =ᵐ[intervalLaw] u ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
            ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)) := by
  obtain ⟨B,C,hB,hC,θ,hs,hmon,hp,hi,ho,ht,hprofile⟩ :=
    lemma_3_1 hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A
  obtain ⟨G,hG,hgrad⟩ := (global_estimates hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ A).2
    (dini_half_implies_one hR hm hΩ₀ hD)
  obtain ⟨Z,_,hzero⟩ := uniform_zero_order hd hj hw hχ A
  refine ⟨B,C,hB,hC,θ,hs,hmon,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,L,N,hρ,_,hN,hmx⟩ := hprofile a d ha hd'
  refine ⟨ρ,hρ,?_⟩
  intro D δ k hD' hδ
  obtain ⟨η,hη,hgap⟩ := vanishing_strict ho hp hD' hδ
  let P := max N (max k (4*L/η))
  have hp' : 0 < P := lt_max_of_lt_left hN
  obtain ⟨T,hT,hb⟩ := controlled_peak hd hj hw hχ hg hG.le hp'
  refine ⟨T,hT,?_⟩
  intro φ F b hu hφ hF hmod W K m
  obtain ⟨hpK,hbig⟩ := hmx φ F b hu hφ hF hmod
  rcases le_or_gt K P with hsmall|hlarge
  · left
    apply hb φ F W b hu hφ (hgrad φ F b hu hF hmod).2 _ (fun _ hy => (hpK.2 hy).trans hsmall)
    intro x
    obtain ⟨hl,hr⟩ := ((hzero φ F b hu hF).2 x).1
    exact ⟨Real.exp_pos _,(profile_weight_interval a d Z (φ x) ha hd' hl hr).2⟩
  right
  obtain ⟨hNK,hkK,hrK⟩ := (max_lt_iff.mp hlarge).imp_right max_lt_iff.mp
  obtain ⟨hlo,hhi,hatt,hmax⟩ := hbig hNK.le
  refine ⟨hkK,hlo,hhi,hatt,?_⟩
  intro x u hme hz hu' hpos he r
  obtain ⟨hr,hsmooth⟩ := hmax x u hme hz hu' hpos he
  have hrp : 0 < r := Real.sqrt_pos.mpr hpos
  have hrη : r < η := lt_of_le_of_lt hr ((div_lt_iff₀ (hp'.trans hlarge)).mpr
    (by rw [mul_comm η]; exact (div_lt_iff₀ hη).mp hrK))
  exact ⟨hrp,(hgap r ⟨hrp,hrη.le⟩).1,(hgap r ⟨hrp,hrη.le⟩).2,hsmooth⟩

end MAKH.Profile
