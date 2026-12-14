module

public import MAKH.OrbitObstruction
public import MAKH.OrbitCenterCov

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

theorem small_profile {r : ℝ} (hr : 0 < r) : 2*r/√(1/3) ≤ 4*r := by
  have hh : (1:ℝ)/2 ≤ √(1/3) := Real.le_sqrt_of_sq_le (by norm_num)
  exact (div_le_iff₀ (by positivity : (0:ℝ) < √(1/3))).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hh hr.le])

set_option maxHeartbeats 1000000 in
omit [ConnectedSpace M] in
theorem gain_bound {φ W : M → ℝ} {θ : ℝ → ℝ} {m B G ρ r : ℝ} {x : M}
    {h : ℝ → TangentSpace I₀ x} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hw : 0 < W x) (hG : 0 ≤ G) (hr : 0 < r) (hρ : 0 < ρ)
    (hh : ContinuousOn h Paired.segment)
    (hb : ∀ t ∈ Paired.segment, ‖h t‖ ≤ ρ ∧ ‖h t‖ ≤ 2*r/√(1/3))
    (hc : cost intervalLaw id B h = r^2)
    (he : paperRatio (I:=I₀) φ W θ B x h = m)
    (hg : ∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G) :
    m * W x * Real.exp (-gaugeI θ r) * r ≤ 4*G := by
  let U := base (I:=I₀) φ x
  have hu : ContDiff ℝ ∞ U := base_smooth hφ x
  have hb' : ∀ᵐ z ∂intervalLaw, ‖U (h z) - U 0‖ ≤ G * (4*r) := by
    filter_upwards [Paired.ae_segment] with z hz
    apply (orbit_lip hu hg (h z) 0 (hb z hz).1 (by simpa using hρ.le)).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ((hb z hz).2.trans (small_profile hr)) hG
  have hv := norm_integral_le_of_norm_le_const hb'
  have hi : Integrable (fun z => U (h z)) intervalLaw := Paired.law_int (hu.continuous.comp_continuousOn hh)
  rw [integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,mul_one,Real.norm_eq_abs] at hv
  rw [paperRatio,hc,penalty,Real.sqrt_sq hr.le,div_eq_iff (by positivity)] at he
  change (∫ t, U (h t) ∂intervalLaw) - φ x = _ at he
  have h0 : U 0 = φ x := base_zero _ _
  rw [h0,he] at hv
  apply le_of_mul_le_mul_right _ hr
  linarith only [(le_abs_self _).trans hv]

set_option maxHeartbeats 5000000 in
/-- The mixed estimate is obtained in the selected frames, uniformly on the
manifold. Only the paired horizontal comparison remains in the large branch. -/
theorem horizontal_failure (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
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
    ∃ δ₀ D : ℝ, 0 < δ₀ ∧ δ₀ ≤ ρ ∧ 0 < D ∧ ∃ F₀ : ∀ x : M, Frame (I:=I₀) x, (∀ x, SmoothFrame δ₀ (F₀ x)) ∧
    (∀ x, ∀ X Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Z‖ = 1 →
      ‖alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X)
        (fun t : ℝ => F₀ x (t • X) Z) 0‖ ≤ D) ∧
    ∀ A₁ M₁ δ k : ℝ, 0 ≤ A₁ → 0 ≤ M₁ → 0 < δ → δ ≤ δ₀ → ∃ T : ℝ, 0 < T ∧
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
        0 < r ∧ r < δ ∧ r < R/2 ∧ 1 ≤ p ∧ |r*deriv θ r| ≤ 1 ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧ L*r ≤ 4*G₁ ∧
        (∫ t, h t ∂intervalLaw) = 0 ∧ paperRatio (I:=I₀) φ W θ B x h = m ∧
        (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ h z ∧
          ‖h z‖ ≤ δ/2 ∧ ‖h z‖ ≤ 2*r/√(1/3) ∧ ‖deriv h z‖ ≤ 2*r/√(1/3)) ∧
        ‖fderiv ℝ W' 0‖ ≤ G₂ ∧
        (∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ G₁ ∧ ‖Jet.d2 U v‖ ≤ 2*C*L) ∧
        let V := endpoint φ (F₀ x)
        ∀ Y : TangentSpace I₀ x → ℝ → TangentSpace I₀ x,
          (∀ X, ‖X‖ = 1 → ContinuousOn (Y X) Paired.segment ∧
            (∫ z, Y X z ∂intervalLaw) = 0 ∧ ∀ z ∈ Paired.segment, ‖Y X z‖ ≤ M₁*r) →
          ∃ X, ‖X‖ = 1 ∧
            A₁*L*(Ω r+r) < Paired.Q B r p q L U W' V h X (Y X) +
              Paired.Q B r p q L U W' V h (J x X) (Y (J x X))) := by
  obtain ⟨B,C,hB,hC,θ,hs,hmo,hp,hi,ho,ht,halt⟩ :=
    horizontal_obstruction hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A
  obtain ⟨S,D,hS,hD',hu⟩ := uniform_cov_frames (I:=I₀) (M:=M)
  choose F₀ hF₀ hcov hmix using hu
  refine ⟨B,C,hB,hC,θ,hs,hmo,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,hbig⟩ := halt a d ha hd'
  refine ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,min S ρ,D,lt_min hS hρ,min_le_right _ _,hD',F₀,fun x =>
    ⟨(hF₀ x).1,fun X hX => (hF₀ x).2 X (lt_of_lt_of_le hX (min_le_left _ _))⟩,hcov,?_⟩
  intro A₁ M₁ δ k hA hM hδ hdδ
  have hdS := hdδ.trans (min_le_left _ _)
  have hdρ := hdδ.trans (min_le_right _ _)
  let T₁ := (4*C+G₁)*D*4
  have hT₁ : 0 ≤ T₁ := by unfold T₁; positivity
  obtain ⟨T,hT,hresult⟩ := hbig A₁ M₁ T₁ δ k hA hM hT₁ hδ hdρ
  refine ⟨T,hT,?_⟩
  intro φ F b hsol hφ hF hmod W K m
  rcases hresult φ F b hsol hφ hF hmod with h|⟨hk,hK,hlo,hhi,hatt,x,h,hspec⟩
  · exact Or.inl h
  right
  refine ⟨hk,hK,hlo,hhi,hatt,x,h,?_⟩
  intro r L w p q U W'
  obtain ⟨hr,hrδ,hrR,hp',hq,hKW,hL,hz,he,hrep,hg',hH,htest⟩ := hspec
  have hh : ContinuousOn h Paired.segment := fun z hz =>
    (hrep z hz).1.continuousAt.continuousWithinAt
  have hc : cost intervalLaw id B h = r^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hr).le).symm
  have hgain := gain_bound hφ (show 0 < W x from Real.exp_pos _) hg₁ hr hρ hh
    (fun t ht => ⟨(hrep t ht).2.1.trans (by linarith), (hrep t ht).2.2.1⟩) hc he
    (fun v hv => (hH v hv).1)
  refine ⟨hr,hrδ,hrR,hp',hq,hKW,hL,hgain,hz,he,hrep,hg',hH,?_⟩
  apply htest (F₀ x) ⟨(hF₀ x).1,fun X hX => (hF₀ x).2 X (hX.trans_le hdS)⟩
  intro X hX
  obtain ⟨g,hg''⟩ := hmix x φ hφ G₁ (2*C*L) δ hdS
    (hH 0 (by simpa using hρ.le)).1 (fun v hv => (hH v (hv.le.trans hdρ)).2) X hX
  refine ⟨g,?_⟩
  intro z hz' Z
  have hzδ := (hrep z hz').2.1.trans_lt (half_lt_self hδ)
  have hzr : ‖h z‖ ≤ 4*r := (hrep z hz').2.2.1.trans (small_profile hr)
  apply (hg'' (h z) hzδ Z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hLL : 0 < L := zero_lt_one.trans_le hL
  have h1 : 2*(2*C*L)+G₁ ≤ (4*C+G₁)*L := by
    linarith only [mul_le_mul_of_nonneg_left hL hg₁]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right h1 hD'.le) hzr (norm_nonneg _) (by positivity)).trans
  change _ ≤ T₁ * L * r
  unfold T₁
  exact le_of_eq (by ring)

end MAKH.Profile
