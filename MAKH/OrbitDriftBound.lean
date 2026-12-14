module

public import MAKH.OrbitDrift
public import MAKH.OrbitMean
public import MAKH.OrbitTransportRawFamily
public import MAKH.AccelDifferential
public import MAKH.OrbitIntrinsic
public import MAKH.AccelSlope
public import MAKH.OrbitTransportFamily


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

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint
open MAKH.Accel


set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000 in
/-- The drift loss uses the mean cancellation of the pulled-back raw
tensor. The local Hessian scale L occurs only once. -/
theorem drift_control
    {J : EndField E M} {ωg : TwoField E M}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {A G B K : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → 4*r < ρ →
      ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ Paired.segment, ∀ W, P z 0 W = W) →
      (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
        P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) Paired.segment) →
      ContinuousOn U Paired.segment →
      (∀ z ∈ Paired.segment,
        (∀ W, ‖U z W‖ = ‖W‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z W)) =
          P z 1 (U z (J x W))) ∧
        ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
        ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
          K * ‖h z‖^2) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p L : ℝ}, 1 ≤ p → 1 ≤ L →
      ∀ P₀ : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
        TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P₀ Z)) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      let t := |ξ X|+|ξ (J x X)|
      let Z := raw J x X X
      let Y := fun z => riemannianExp I₀ M x (h z)
      let V := fun z => P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
      let f := fun z => mvfderiv I₀ φ (Y z) (raw J (Y z) (V z) (V z))
      let u := fun z => deriv (φ ∘ endpoint x Z (P₀ Z) (h z) 0) 0
      t*(4*r) ≤ 1 → t^2 ≤ L → ContinuousOn u Paired.segment →
      (∫ z, u z ∂intervalLaw) - mvfderiv I₀ φ x Z = L*r^2 * ξ Z →
      ContinuousOn f Paired.segment ∧
      (∫ z, f z ∂intervalLaw) ≤ mvfderiv I₀ φ x Z + L*r^2 * ξ Z + C*L*r^2*(1+t) := by
  obtain ⟨D,hD,hraw⟩ := Orbit.raw_family hj hw hm hB hK
  obtain ⟨C,ρ,hC,hρ,horiz⟩ := horizontal_error (E:=E) (M:=M)
  obtain ⟨N,hN,hn⟩ := uniform_raw J hj
  refine ⟨32*G*D + 16*A*D + 16*G*C*N + 1,ρ,by positivity,hρ,?_⟩
  intro x h r hr hr' hh hz hs P U hP h0 hv hc hu hi ξ p L hp hL P₀ hP₀ φ hφ hg hℓ X hX t Z Y V f u ht ht' hcu he
  obtain ⟨W,hW,heW,hpt,hmean⟩ := hraw hh hz hs hP h0 hv hc hu hi ξ hp X hX ht
  have hφ' : ContMDiff I₀ 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hc' (X : TangentSpace I₀ x) : ContinuousOn (fun z =>
      (⟨maximalGeodesic I₀ M x (h z) 1,P z 1 X⟩ : TangentBundle I₀ M)) Paired.segment := by
    have h' := hc (fun _ => X) continuousOn_const
    refine h'.congr ?_
    intro z _
    exact congrArg (fun y : M => (⟨y,P z 1 X⟩ : TangentBundle I₀ M)) (riemannianExp_def x (h z)).symm
  obtain ⟨g,hcg,hfg⟩ := dphi_family x hφ' hh hP h0 hc' (by positivity : 0 ≤ A*L)
    hs hℓ (by positivity)
  have hz' : ‖Z‖ ≤ N := by simpa only [Z,hX,mul_one] using hn x X X
  have hη (z : ℝ) (hz : z ∈ Paired.segment) :
      |g z Z - u z| ≤ G*C*(4*r)^2*N := by
    rw [(hfg z hz).2 Z]
    refine (horiz hφ' hG hg x Z (hP₀ Z) (h z) ((hs z hz).trans_lt hr')
      (hP z hz) (h0 z hz)).trans ?_
    gcongr
    exact hs z hz
  have hfg' (z : ℝ) (hz : z ∈ Paired.segment) : f z = g z (W z) := by
    rw [(hfg z hz).2 (W z)]
    let df (a : M) (w : E) := mvfderiv I₀ φ a w
    change df (Y z) (raw J (Y z) (V z) (V z)) = df _ _
    rw [← show P z 1 (W z) = raw J (Y z) (V z) (V z) from heW z hz]
    exact congrArg (fun a => df a (P z 1 (W z))) (riemannianExp_def x (h z))
  refine ⟨(hcg.clm_apply hW).congr hfg',?_⟩
  have ha := drift_mean hG (by positivity : 0 ≤ A*L*(4*r)) hcg hW hcu (hg x)
    hmean hpt (fun z h => (hfg z h).1) hη
  rw [integral_congr_ae (show f =ᵐ[intervalLaw] (fun z => g z (W z)) from
    Paired.ae_segment.mono hfg')]
  apply ha.trans
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : 1 + t^2 ≤ 2*L*(1+t) := by nlinarith
  have ht2 : 1 ≤ L*(1+t) := by nlinarith
  have e₁ := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ G*D*(4*r)^2)
  have e₂ := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ G*C*(4*r)^2*N)
  have e₃ : 0 ≤ L*r^2*(1+t) := by positivity
  change (∫ z, u z ∂intervalLaw) + G * (D * (4*r)^2 * (1+t^2)) +
    A*L*(4*r)*(D*(4*r)*(1+t)) + G*C*(4*r)^2*N ≤ _
  linarith only [he,e₁,e₂,e₃]
end MAKH.Profile
