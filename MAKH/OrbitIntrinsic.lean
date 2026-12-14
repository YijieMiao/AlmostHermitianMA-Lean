module

public import MAKH.OrbitFirst
public import MAKH.OrbitTransportPull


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

set_option synthInstance.maxSize 4096

/-- The twice projected endpoint form under the actual complex linear map. -/
def endProjected (J : EndField E M) (φ : M → ℝ) (x : M) (h : ℝ → TangentSpace I₀ x)
    (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
    (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (p : ℝ) (z : ℝ) (X : TangentSpace I₀ x) :=
  let y := riemannianExp I₀ M x (h z)
  let Z : TangentSpace I₀ y := P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
  projected J φ y Z

set_option maxHeartbeats 9000000 in
/-- The obstruction is now solely the comparison of actual second
variations with the difference of projected Hessians. The family of
maps in this statement is constructed, not part of the input. -/
theorem intrinsic_obstruction (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Icc 0 R)) (hΩ₀ : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hzero : Ω 0 = 0)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ B C A₁ K₁ : ℝ, 0 < B ∧ 0 < C ∧ 0 < A₁ ∧ 0 < K₁ ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/4/2)) ∧
      (fun t => √(scaled 4 Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ G₁ G₂ : ℝ, 0 < ρ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ δ k : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T) ∨
      (k < K ∧ 0 < K ∧ K/2 < m ∧ m ≤ C*K ∧ IsGreatest (hessianValues (I:=I₀) φ W) K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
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
        ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
          (U₀ : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ Paired.segment, GeoPath.Transport (x:=x) (I:=I₀)
          (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) ∧
        (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
          P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) ∧
        (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X Paired.segment →
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
            TangentBundle I₀ M)) Paired.segment) ∧
        ContinuousOn U₀ Paired.segment ∧
        (∀ z ∈ Paired.segment,
          (∀ X, ‖U₀ z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U₀ z X)) =
            P z 1 (U₀ z (J x X))) ∧
          ‖U₀ z - ContinuousLinearMap.id ℝ _‖ ≤ A₁ * ‖h z‖ ∧
          ‖U₀ z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
            K₁ * ‖h z‖^2) ∧
        ∀ P₀ : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
          TangentSpace I₀ (maximalGeodesic I₀ M x X t), (∀ X, Accel.Radial X (P₀ X)) →
        let ξ := fderiv ℝ W' 0
        let H := Paired.chosen (J x) (nablaJ J x) ξ p h
        let c := 1 + a * Real.exp (-d*φ x) * (L*r^2)
        let Q := radialValue x φ w B r p q L h H P₀
        (∀ Z : TangentSpace I₀ x,
          let g := fun z => deriv (φ ∘ Accel.endpoint x Z (P₀ Z) (h z) 0) 0
          ContinuousOn g Paired.segment ∧
            (∫ z, g z ∂intervalLaw) - mvfderiv I₀ φ x Z = L*r^2 * ξ Z) ∧
        ∃ X, ‖X‖ = 1 ∧
          c * projected J φ x X - (∫ z, endProjected J φ x h P U₀ ξ p z X ∂intervalLaw) <
            Q X + Q (J x X)) := by
  obtain ⟨B,C,hB,hC,θ,hs,hmo,hp,hi,ho,ht,halt⟩ :=
    quadratic_obstruction hd hn hj hw hχ hg hR hR' hm hΩ₀ hzero hΩ hD A
  obtain ⟨A₁,K₁,r₀,hA₁,hK₁,hr₀,hfam⟩ := Orbit.radial_family_full hj hw hg
  obtain ⟨H₀,hH₀,hpull⟩ := Orbit.pullback_family hd hj hw hχ hg
  obtain ⟨N,hN,hcorr⟩ := corrected_metric hj hw hg
  obtain ⟨C₀,hC₀,hzero'⟩ := uniform_zero_order hd hj hw hχ A
  refine ⟨B,C,A₁,K₁,hB,hC,hA₁,hK₁,θ,hs,hmo,hp,hi,ho,ht,?_⟩
  intro a d ha hd'
  obtain ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,S,D,hS,hSρ,hD',F₀,hF₀,hcov,hbig⟩ := halt a d ha hd'
  refine ⟨ρ,G₁,G₂,hρ,hg₁,hg₂,?_⟩
  intro δ k hδ
  let δ' := min δ (min S r₀)
  have hd₀ : 0 < δ' := by unfold δ'; positivity
  have hd₁ : δ' ≤ δ := min_le_left _ _
  have hd₂ : δ' ≤ S := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δ' ≤ r₀ := (min_le_right _ _).trans (min_le_right _ _)
  let M₁ := (2*G₂+N/2+D)*4
  let Z := a * Real.exp (d*C₀) * (4*G₁)
  obtain ⟨T,hT,hresult⟩ := hbig Z H₀ M₁ δ' k (by unfold Z; positivity) hH₀
    (by unfold M₁; positivity) hd₀ hd₂
  refine ⟨T,hT,?_⟩
  intro φ F b hsol hφ hF hmod W K m
  rcases hresult φ F b hsol hφ hF hmod with h|⟨hk,hK,hlo,hhi,hatt,x,h,hspec⟩
  · exact Or.inl h
  right
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := (profilePhi_smooth a d).exp.contMDiff.comp hφ
  have hw₀ (x) : 0 < W x := Real.exp_pos _
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨q₀,hq₀⟩ := tangent_peak_exists hφ hW hw₀
  have hpK : IsGreatest (hessianValues (I:=I₀) φ W) K := by
    unfold K
    rw [hessianValues_eq hφ hW hw₀,hq₀.csSup_eq]
    exact hq₀
  refine ⟨hk,hK,hlo,hhi,hpK,hatt,x,h,?_⟩
  intro r L w p q U W'
  obtain ⟨hr,hrδ,hrR,hp',hq,hKW,hL,hgain,hz,he,hrep,hg',hdU,htest⟩ := hspec
  refine ⟨hr,hrδ.trans_le hd₁,hrR,hp',hq,hKW,hL,hgain,hz,he,?_,hg',hdU,?_⟩
  · intro z hz'
    exact ⟨(hrep z hz').1,(hrep z hz').2.1.trans (by linarith only [hd₁]),(hrep z hz').2.2⟩
  have hh : ContinuousOn h Paired.segment := fun z hz =>
    (hrep z hz).1.continuousAt.continuousWithinAt
  have hc : cost intervalLaw id B h = r^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hr).le).symm
  have hb (z) (hz' : z ∈ Paired.segment) := (hrep z hz').2.1
  have hb' (z) (hz' : z ∈ Paired.segment) : ‖h z‖ ≤ 4*r :=
    (hrep z hz').2.2.1.trans (small_profile hr)
  obtain ⟨P,U₀,hP,hP₀,hvel,hPc,hUc,hU⟩ := hfam (s:=Paired.segment) isCompact_Icc x h hh
    (fun z hz' => (hb z hz').trans_lt ((half_lt_self hd₀).trans_le hd₃))
  refine ⟨P,U₀,hP,hP₀,hvel,hPc,hUc,hU,?_⟩
  intro P₀ hrad ξ H c Q
  have hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w := (profilePhi_smooth a d).contMDiff.comp hφ
  have hFr : SmoothFrame δ' (F₀ x) :=
    ⟨(hF₀ x).1,fun X hX => (hF₀ x).2 X (hX.trans_le hd₂)⟩
  constructor
  · intro Z
    have hd₀' := data (m:=m) hFr hd₀ hφ hw' hh hb hz (show r ∈ Ioo 0 (R/4/2) from ⟨hr,hrR⟩)
      hc hs hmo hi
    have hmx := maximizes hFr.1 (hd₂.trans hSρ) hatt he (hc.symm ▸ pow_pos hr 2)
    exact radial_first x hFr hd₀ (hrad Z) hφ hd₀' hmx
  obtain ⟨Y,hY⟩ := radial_test hj hw hg hFr hd₀ (hd₂.trans hSρ) hφ hw' hh hb hb' hz
    (show r ∈ Ioo 0 (R/4/2) from ⟨hr,hrR⟩) hc hs hmo hi hatt he hD'.le (hcov x)
    (hcorr x).1 hp' hg' P₀ hrad
  have hr₄ : 4*r ≤ R := by linarith only [hrR,hR]
  obtain ⟨f,A₀,M₂,V₀,_,hA,cM,hM₂,cV,hmean,hV,hcent,hend⟩ :=
    hpull hsol hφ hmod hr₄ x h hh hz hb' P U₀ hP (fun z hz' => (hU z hz').1)
      (fun X => hPc _ (hUc.clm_apply continuousOn_const)) ξ hp'
  have hr' : 0 < r := hr
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hc' : 0 < c := by unfold c; positivity
  have hsz : c-1 ≤ Z*r := by
    have hφ₀ := ((hzero' φ F b hsol hF).2 x).1.1
    have ht' := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -d*φ x ≤ d*C₀ by nlinarith only [hd',hφ₀])) ha.le
    have hh' : L*r ≤ 4*G₁ := hgain
    unfold c Z
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul ht' hh' (by positivity) (by positivity)) hr'.le]
  have hv (z) (hz' : z ∈ Paired.segment) : ‖V₀ z‖ ≤ 8*G₂*r := by
    have hξ : ‖ξ‖ ≤ G₂ := hg'
    exact (hV z hz').trans (by linarith only [mul_le_mul_of_nonneg_right hξ hr'.le])
  obtain ⟨X,hX,hfail⟩ := htest Y (fun X hx =>
    ⟨(hY X hx).1,(hY X hx).2.1,(hY X hx).2.2.1⟩) c hc' hsz f A₀ M₂ V₀
      (endProjected J φ x h P U₀ ξ p) hA cM hM₂ cV hmean hv hcent hend
  have hjx : ‖J x X‖ = 1 := by
    rw [← hX]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  refine ⟨X,hX,?_⟩
  unfold pairedValue at hfail
  rw [(hY X hX).2.2.2,(hY (J x X) hjx).2.2.2] at hfail
  exact hfail

end MAKH.Profile
