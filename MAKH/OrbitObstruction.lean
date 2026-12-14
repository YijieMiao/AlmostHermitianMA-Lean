module

public import MAKH.OrbitBridge
public import MAKH.OrbitDichotomy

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

open MAKH.OrbitCenter

omit [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem paperRatio_congr {φ W : M → ℝ} {θ : ℝ → ℝ} {B : ℝ}
    {x : M} {h u : ℝ → TangentSpace I₀ x} (he : h =ᵐ[intervalLaw] u) :
    paperRatio (I:=I₀) φ W θ B x h = paperRatio (I:=I₀) φ W θ B x u := by
  unfold paperRatio
  rw [profile_cost_congr he B]
  have h := integral_congr_ae (show
      (fun z => φ (riemannianExp I₀ M x (h z))) =ᵐ[intervalLaw]
      (fun z => φ (riemannianExp I₀ M x (u z))) from
        he.mono fun _ ht => by simp only [ht])
  rw [h]

theorem beta_bound {R r : ℝ} {θ : ℝ → ℝ} (hr : r ∈ Ioo 0 R)
    (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hm : Monotone θ)
    (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 R)) (hp : 0 < θ r)
    (hp' : θ r ≤ 1) (hq : |r * deriv θ r| ≤ 1) :
    |r * deriv (fun t => 2 - θ t) r + (2-θ r)^2 - 2*(2-θ r)| ≤ 2 := by
  obtain ⟨_,_,_,_,he,_⟩ := quadratic_gauge hr hs hm hi
  rw [he,neg_mul]
  obtain ⟨h1,h2⟩ := abs_le.mp hq
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (1-θ r)],by nlinarith⟩

set_option maxHeartbeats 5000000 in
/-- Uniform alternative with a smooth maximizing curve. In the large
branch *any* controlled family of horizontal directions violates the
paired upper estimate somewhere if its mixed endpoint error is small.
No bound on the spectrum of the inverse solution metric is used. -/
theorem horizontal_obstruction (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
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
    ∀ A₁ M₁ T₁ δ k : ℝ, 0 ≤ A₁ → 0 ≤ M₁ → 0 ≤ T₁ → 0 < δ → δ ≤ ρ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T) ∨
      (k < K ∧ 0 < K ∧ K/2 < m ∧ m ≤ C*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
        ∃ (x : M) (h : ℝ → TangentSpace I₀ x),
        let r := √(cost intervalLaw id B h)
        let L := m * W x * Real.exp (-gaugeI θ r)
        let w := fun y => profilePhi a d (φ y)
        let p := 2 - θ r
        let q := r * deriv (fun t => 2 - θ t) r
        let U := base (I:=I₀) φ x
        let W' := base (I:=I₀) w x
        0 < r ∧ r < δ ∧ r < R/2 ∧ 1 ≤ p ∧ |r*deriv θ r| ≤ 1 ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧
        (∫ t, h t ∂intervalLaw) = 0 ∧ paperRatio (I:=I₀) φ W θ B x h = m ∧
        (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ h z ∧
          ‖h z‖ ≤ δ/2 ∧ ‖h z‖ ≤ 2*r/√(1/3) ∧ ‖deriv h z‖ ≤ 2*r/√(1/3)) ∧
        ‖fderiv ℝ W' 0‖ ≤ G₂ ∧
        (∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ G₁ ∧ ‖Jet.d2 U v‖ ≤ 2*C*L) ∧
        ∀ F' : Frame (I:=I₀) x, SmoothFrame δ F' →
        let V := endpoint φ F'
        (∀ X : TangentSpace I₀ x, ‖X‖ = 1 → ∃ f : TangentSpace I₀ x →L[ℝ] ℝ,
          ∀ z ∈ Paired.segment, ∀ Z,
            |fderiv ℝ (fderiv ℝ V) (0,h z) (X,-X) (0,Z) - f Z| ≤ T₁*L*r*‖Z‖) →
        ∀ Y : TangentSpace I₀ x → ℝ → TangentSpace I₀ x,
          (∀ X, ‖X‖ = 1 → ContinuousOn (Y X) Paired.segment ∧
            (∫ z, Y X z ∂intervalLaw) = 0 ∧ ∀ z ∈ Paired.segment, ‖Y X z‖ ≤ M₁*r) →
          ∃ X, ‖X‖ = 1 ∧
            A₁*L*(Ω r+r) < Paired.Q B r p q L U W' V h X (Y X) +
              Paired.Q B r p q L U W' V h (J x X) (Y (J x X))) := by
  obtain ⟨B,C,hB,hC,θ,hs,hmθ,hp,hi,ho,ht,halt⟩ :=
    orbit_variance_alternative hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A
  refine ⟨B,C,hB,hC,θ,hs,hmθ,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,hlarge⟩ := halt a d ha hd'
  refine ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,?_⟩
  intro A₁ M₁ T₁ δ k hA hM hT hδ hδρ
  let D := Paired.varianceConstant (Module.finrank ℝ E) A₁ B (2*C) M₁ G₂ 2 T₁
  have hD' : 0 ≤ D := by unfold D Paired.varianceConstant; dsimp only; positivity
  obtain ⟨T,hT',halt'⟩ := hlarge D (min δ (δ*√(1/3)/4)) k hD' (by positivity)
  refine ⟨T,hT',?_⟩
  intro φ F b hu hφ hF hmod W K m
  rcases halt' φ F b hu hφ hF hmod with h|⟨hk,hK,hm₀,hm₁,hatt,hmax⟩
  · exact Or.inl h
  right
  obtain ⟨x,u,hme,hz,hb,hcost,he⟩ := hatt.1
  obtain ⟨hrp,hrδ,hrR,hθ,hq,hKW,hL,hgrad,hH,hspread,h,hhu,hrep⟩ :=
    hmax x u hme hz hb hcost he
  refine ⟨hk,hK,hm₀,hm₁,hatt,x,h,?_⟩
  let r := √(cost intervalLaw id B u)
  have hr : r ∈ Ioo 0 (R/2) := ⟨hrp,hrR⟩
  have hc : cost intervalLaw id B h = r^2 :=
    (profile_cost_congr hhu B).trans (Real.sq_sqrt hcost.le).symm
  have hsmall : 2*r/√(1/3) ≤ δ/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < √(1/3))).mpr
    linarith only [(lt_min_iff.mp hrδ).2]
  have hbound (z) (hz : z ∈ Paired.segment) : ‖h z‖ ≤ δ/2 :=
    (hrep z hz).2.1.trans hsmall
  have hmean : (∫ z, h z ∂intervalLaw) = 0 := (integral_congr_ae hhu).trans hz
  have hval : paperRatio (I:=I₀) φ W θ B x h = m := (paperRatio_congr hhu).trans he
  rw [profile_cost_congr hhu B]
  refine ⟨hrp,(lt_min_iff.mp hrδ).1,hrR,by linarith only [hθ],hq,hKW,hL,hmean,hval,
    fun z hz => ⟨(hrep z hz).1,hbound z hz,(hrep z hz).2⟩,hgrad,hH,?_⟩
  intro F' hFr V hmix Y hY
  by_contra! hfail
  have hw' : ContMDiff I₀ 𝓘(ℝ) ∞ (fun y => profilePhi a d (φ y)) :=
    (profilePhi_smooth a d).contMDiff.comp hφ
  have hj' (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have hΩr := hΩ₀ r ⟨hrp,by linarith only [hrR,hR]⟩
  have hε : r ≤ √(Ω r+r) := by
    apply Real.le_sqrt_of_sq_le
    have hr1 : r ≤ 1 := by linarith only [hrR,hR']
    nlinarith only [hΩr,hr.1,hr1]
  let e := stdOrthonormalBasis ℝ (TangentSpace I₀ x)
  have hsm : ContinuousOn h Paired.segment := fun z hz =>
    (hrep z hz).1.continuousAt.continuousWithinAt
  have hres := spread_of_comparison e hFr hδ hδρ hφ hw' hsm hbound hmean hr hc hs hmθ hi hatt
    (show 0 < m by linarith only [hm₀,hK]) hval (hp _ hrp) hθ hε hA hB.le
    (show 0 ≤ 2*C by positivity) hM hg₂ (by norm_num : (0:ℝ) ≤ 2) hT (J x) hj' Y hY
    (fun z hz => (hH _ ((hbound z hz).trans (by linarith only [hδ,hδρ]))).2) hgrad
    (beta_bound hr hs hmθ hi (hp _ hrp) hθ hq)
    (fun X hX => by rw [Real.sq_sqrt (show 0 ≤ Ω r+r from add_nonneg hΩr hr.1.le)]
                    exact hfail X hX) hmix
  rw [Fintype.card_fin,fiberSpread_congr _ _ hhu] at hres
  exact (hspread e).not_ge hres

end MAKH.Profile
