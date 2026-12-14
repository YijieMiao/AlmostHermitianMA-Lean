module

public import MAKH.OrbitPointwise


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

open MAKH.OrbitCenter CovariantDerivative

open Mollify
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 5500000 in
/-- Large solutions violate the real quadratic comparison for every
matrix family satisfying the stated representation. This uses a rescaled
Dini modulus on the entire orbit, with no doubling condition. -/
theorem quadratic_obstruction (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Icc 0 R)) (hΩ₀ : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hzero : Ω 0 = 0)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/4/2)) ∧
      (fun t => √(scaled 4 Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ G₁ G₂ : ℝ, 0 < ρ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∃ δ₀ D : ℝ, 0 < δ₀ ∧ δ₀ ≤ ρ ∧ 0 < D ∧ ∃ F₀ : ∀ x : M, Frame (I:=I₀) x, (∀ x, SmoothFrame δ₀ (F₀ x)) ∧
    (∀ x, ∀ X Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Z‖ = 1 →
      ‖alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X)
        (fun t : ℝ => F₀ x (t • X) Z) 0‖ ≤ D) ∧
    ∀ Z H M₁ δ k : ℝ, 0 ≤ Z → 0 ≤ H → 0 ≤ M₁ → 0 < δ → δ ≤ δ₀ → ∃ T : ℝ, 0 < T ∧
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
        0 < r ∧ r < δ ∧ r < R/4/2 ∧ 1 ≤ p ∧ |r*deriv θ r| ≤ 1 ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧ L*r ≤ 4*G₁ ∧
        (∫ t, h t ∂intervalLaw) = 0 ∧ paperRatio (I:=I₀) φ W θ B x h = m ∧
        (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ h z ∧
          ‖h z‖ ≤ δ/2 ∧ ‖h z‖ ≤ 2*r/√(1/3) ∧ ‖deriv h z‖ ≤ 2*r/√(1/3)) ∧
        ‖fderiv ℝ W' 0‖ ≤ G₂ ∧
        (∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ G₁ ∧ ‖Jet.d2 U v‖ ≤ 2*C*L) ∧
        let V := endpoint φ (F₀ x)
        ∀ Y : TangentSpace I₀ x → ℝ → TangentSpace I₀ x,
          (∀ X, ‖X‖ = 1 → ContinuousOn (Y X) Paired.segment ∧
            (∫ z, Y X z ∂intervalLaw) = 0 ∧ ∀ z ∈ Paired.segment, ‖Y X z‖ ≤ M₁*r) →
        ∀ s : ℝ, 0 < s → s-1 ≤ Z*r →
        ∀ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A₀ : Matrix (Fin n) (Fin n) ℂ)
          (M₂ V₀ : ℝ → Matrix (Fin n) (Fin n) ℂ) (E₁ : ℝ → TangentSpace I₀ x → ℝ),
        A₀.PosDef → ContinuousOn M₂ Paired.segment → (∀ z ∈ Paired.segment, (M₂ z).PosDef) →
        ContinuousOn V₀ Paired.segment → (∫ z, V₀ z ∂intervalLaw) = 0 →
        (∀ z ∈ Paired.segment, ‖V₀ z‖ ≤ 8*G₂*r) →
        (∀ X, 2*Paired.matVal A₀ (f X) = projected J φ x X) →
        (∀ z ∈ Paired.segment, Real.log A₀.det.re - Real.log (M₂ z).det.re ≤ Ω (4*r) + H*(4*r) ∧
          ∀ X, 2*Paired.matVal (star (1+V₀ z)*M₂ z*(1+V₀ z)) (f X) = E₁ z X) →
        ∃ X, ‖X‖ = 1 ∧
          s * projected J φ x X - (∫ z, E₁ z X ∂intervalLaw) <
            pairedValue B r p q L U W' V h (J x) Y X) := by
  have htriv : IsDataModulus (fun _ : ℝ => (0:ℝ)) Ω R :=
    ⟨hR,hR',hΩ₀,hm,hzero,hΩ,fun x y hxy => by simpa using hΩ₀ _ ⟨dist_nonneg (x:=x) (y:=y),hxy⟩⟩
  obtain ⟨hr₁,hr₂,hnn,hmo₀,_,ht₀,_⟩ := four_modulus htriv
  obtain ⟨B,C,hB,hC,θ,hs,hmo,hp,hi,ho,ht,halt⟩ := horizontal_failure hd hn hj hw hχ hg
    hr₁ hr₂ (hmo₀.mono Ioc_subset_Icc_self) (fun r hr => hnn _ (Ioc_subset_Icc_self hr))
    ht₀ (scaled_root_dini (by norm_num) hR hm hΩ₀ hD) A
  refine ⟨B,C,hB,hC,θ,hs,hmo,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,S,D,hS,hSρ,hD',F₀,hF₀,hcov,hbig⟩ := halt a d ha hd'
  refine ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,S,D,hS,hSρ,hD',F₀,hF₀,hcov,?_⟩
  intro Z H M₁ δ k hZ hH hM hδ hdδ
  obtain ⟨D₀,hD₀,hcentral⟩ := central_bound hj hw hg hC.le hg₁
  let δ' := min δ (1/(16*G₂+1))
  have hd₀ : 0 < δ' := by unfold δ'; positivity
  have hd₁ : δ' ≤ δ := min_le_left _ _
  have hd₂ := hd₁.trans hdδ
  have ha' : 0 ≤ lossConstant n Z H G₂ D₀ := by unfold lossConstant; positivity
  obtain ⟨T,hT,hresult⟩ := hbig _ M₁ δ' k ha' hM hd₀ hd₂
  refine ⟨T,hT,?_⟩
  intro φ F b hsol hφ hF hmod W K m
  rcases hresult φ F b hsol hφ hF (four_modulus hmod) with h|⟨hk,hK,hlo,hhi,hatt,x,h,hspec⟩
  · exact Or.inl h
  right
  refine ⟨hk,hK,hlo,hhi,hatt,x,h,?_⟩
  intro r L w p q U W'
  obtain ⟨hr,hrδ,hrR,hp',hq,hKW,hL,hgain,hz,he,hrep,hg',hdU,htest⟩ := hspec
  refine ⟨hr,hrδ.trans_le hd₁,hrR,hp',hq,hKW,hL,hgain,hz,he,?_,hg',hdU,?_⟩
  · intro z hz'
    exact ⟨(hrep z hz').1,(hrep z hz').2.1.trans (by linarith only [hd₁]),(hrep z hz').2.2⟩
  intro V Y hY s hsp hsz f A₀ M₂ V₀ E₁ hA cM hM₂ cV hmean hV hcent hend
  by_contra! hcmp
  have hh : ContinuousOn h Paired.segment := fun z hz =>
    (hrep z hz).1.continuousAt.continuousWithinAt
  have hc : cost intervalLaw id B h = r^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hr).le).symm
  have hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w := (profilePhi_smooth a d).contMDiff.comp hφ
  have hFr : SmoothFrame δ' (F₀ x) :=
    ⟨(hF₀ x).1,fun X hX => (hF₀ x).2 X (hX.trans_le hd₂)⟩
  have hr₀ : 0 < r := hr
  have hr₃ : r < 1/(16*G₂+1) := (lt_min_iff.mp hrδ).2
  have hsmall : 8*G₂*r ≤ 1/2 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 16*G₂+1)).mp hr₃,hr₀]
  have hr₄ : 4*r ∈ Icc 0 R := ⟨by positivity,by linarith only [hrR,hR]⟩
  obtain ⟨hu,hv⟩ := hdU 0 (by simpa using hρ.le)
  have hbound := pointwise_loss (Ω:=Ω) (endpt:=E₁) hj hw hg hFr hd₀ (hd₂.trans hSρ)
    hφ hw' hh (fun z hz => (hrep z hz).2.1) hz (show r ∈ Ioo 0 (R/4/2) from ⟨hr,hrR⟩)
    hc hs hmo hi hatt he Y (fun X hx => ⟨(hY X hx).1,(hY X hx).2.1⟩)
    hZ hH hD₀.le (by linarith only [hrR,hR']) (hΩ₀ _ hr₄) hsp hsz hsmall
    f hA hM₂ cM cV hmean hV (fun z hz => (hend z hz).1) hcent (fun z hz => (hend z hz).2)
    hL (hcentral hφ x L hL hu hv) hcmp
  obtain ⟨X,hX,hcontr⟩ := htest Y hY
  exact hcontr.not_ge (hbound X hX)

end MAKH.Profile
