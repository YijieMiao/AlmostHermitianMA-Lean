module

public import MAKH.OrbitCentral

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

/-- The two signed second variations at a single direction. -/
def pairedValue {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B r p q L : ℝ) (U W : V → ℝ) (V' : V × V → ℝ)
    (h : ℝ → V) (J : V →L[ℝ] V) (Y : V → ℝ → V) (X : V) :=
  Paired.Q B r p q L U W V' h X (Y X) +
    Paired.Q B r p q L U W V' h (J X) (Y (J X))

set_option maxHeartbeats 2400000 in
omit [ConnectedSpace M] in
theorem pointwise_loss {x : M} {F' : Frame (I:=I₀) x} {φ w : M → ℝ}
    {θ Ω : ℝ → ℝ} {δ ρ r R m B D G Z H s : ℝ} {h : ℝ → TangentSpace I₀ x}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : SmoothFrame δ F') (hd : 0 < δ) (hd' : δ ≤ ρ)
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w)
    (hh : ContinuousOn h Paired.segment) (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ δ/2)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hr : r ∈ Ioo 0 R)
    (hc : cost intervalLaw id B h = r^2) (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R))
    (hm : IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m)
    (hvalue : paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m)
    (Y : TangentSpace I₀ x → ℝ → TangentSpace I₀ x)
    (hY : ∀ X, ‖X‖ = 1 → ContinuousOn (Y X) Paired.segment ∧ (∫ z, Y X z ∂intervalLaw) = 0)
    (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hr' : r ≤ 1) (hΩ : 0 ≤ Ω (4*r)) (hs' : 0 < s) (hz' : s-1 ≤ Z*r)
    (hsmall : 8*G*r ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℂ} {M₁ V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (hA : A.PosDef)
    (hM : ∀ z ∈ Paired.segment, (M₁ z).PosDef)
    (cM : ContinuousOn M₁ Paired.segment) (cV : ContinuousOn V Paired.segment)
    (hmean : (∫ z, V z ∂intervalLaw) = 0)
    (hV : ∀ z ∈ Paired.segment, ‖V z‖ ≤ 8*G*r)
    (hmod : ∀ z ∈ Paired.segment, Real.log A.det.re - Real.log (M₁ z).det.re ≤ Ω (4*r) + H*(4*r))
    (hcent : ∀ X, 2*Paired.matVal A (f X) = projected J φ x X)
    {endpt : ℝ → TangentSpace I₀ x → ℝ}
    (hend : ∀ z ∈ Paired.segment, ∀ X, 2*Paired.matVal (star (1+V z)*M₁ z*(1+V z)) (f X) =
      endpt z X) :
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let Q := pairedValue B r p q L (base (I:=I₀) φ x) (base (I:=I₀) w x) (endpoint φ F') h (J x) Y
    1 ≤ L → (∀ X, ‖X‖ = 1 → projected J φ x X ≤ D*L) →
    (∀ X, ‖X‖ = 1 → Q X ≤ s * projected J φ x X - ∫ z, endpt z X ∂intervalLaw) →
    ∀ X, ‖X‖ = 1 → Q X ≤ lossConstant n Z H G D * L * (scaled 4 Ω r + r) := by
  intro L p q Q hL hcentral hcmp
  have hdata := data (m:=m) hF hd hφ hw' hh hb hz hr hc hs hθ hi
  have hcost : 0 < cost intervalLaw id B h := hc.symm ▸ pow_pos hr.1 2
  have hmax := maximizes hF.1 hd' hm hvalue hcost
  have hjx (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have h0 (X : TangentSpace I₀ x) (hX : ‖X‖ = 1) : 0 ≤ Q X := by
    obtain ⟨hu,hu'⟩ := hY X hX
    obtain ⟨hv,hv'⟩ := hY (J x X) (by rwa [hjx])
    exact add_nonneg (Paired.Q_nonneg hdata hmax X hu hu') (Paired.Q_nonneg hdata hmax (J x X) hv hv')
  have hbound := Paired.deficit_of_quadratics f hA hs' hM cM cV hmean hV hsmall hmod
    (fun X hX => (hcent X).trans_le (hcentral X hX)) hcent hend
    (fun X hX => ⟨h0 X hX,hcmp X hX⟩)
  intro X hX
  apply (hbound.2.2.2.2 X hX).trans
  apply loss_bound hZ hH hD (zero_le_one.trans hL) hr.1 hr' hΩ hs' hz'
  rw [Fintype.card_fin]

end MAKH.Profile
