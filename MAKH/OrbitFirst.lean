module

public import MAKH.OrbitRadial
public import MAKH.OrbitTransportBlocks
public import MAKH.AccelQ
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
open MAKH.OrbitCenter (Frame SmoothFrame base)
set_option maxHeartbeats 1600000

theorem radial_derivative (x : M) {δ : ℝ} {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (v : TangentSpace I₀ x) :
    let U := OrbitCenter.endpoint φ F
    let A := deriv (gauge x F X P) 0
    deriv (φ ∘ Accel.endpoint x X P v 0) 0 =
      fderiv ℝ U (0,v) (X,0) + fderiv ℝ U (0,v) (0,tilt A v 0) := by
  intro U A
  let c := fun t : ℝ => (t • X,gauge x F X P t (v+t • (0:TangentSpace I₀ x)))
  have h0 := gauge_zero x hf.1 hp
  have he : c 0 = (0,v) := by simp [c,h0]
  obtain ⟨_,h1,_⟩ := tilted_jet (gauge_smooth x hf hδ hp) h0 X v 0
  have hu : ContDiffAt ℝ ∞ U (c 0) := by
    rw [he]
    exact OrbitCenter.endpoint_smooth hf hφ _ (by simpa using hδ) _
  have ha := ((hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  rw [he] at ha
  rw [path_identity x F X P,← map_add]
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using ha

/-- The true first variation along the parallel moving centre. The
infinitesimal skew rotation contributes exactly zero to the average,
by vertical stationarity in the constrained class. -/
theorem radial_first (x : M) {δ B m ρ L r p q : ℝ} {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {w : TangentSpace I₀ x → ℝ} {h : ℝ → TangentSpace I₀ x} {ψ : ℝ → ℝ}
    (hd : Paired.Data m ρ B r p q L (base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h)
    (hmax : Paired.Maximizes m ρ B (base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h) :
    let g := fun z => deriv (φ ∘ Accel.endpoint x X P (h z) 0) 0
    ContinuousOn g Paired.segment ∧
    (∫ z, g z ∂intervalLaw) - mvfderiv I₀ φ x X = L*r^2 * fderiv ℝ w 0 X := by
  intro g
  let A := deriv (gauge x F X P) 0
  let U := OrbitCenter.endpoint φ F
  let Y := fun z => tilt A (h z) 0
  let B₁ := fun z => fderiv ℝ U (0,h z) (X,0)
  let B₂ := fun z => fderiv ℝ U (0,h z) (0,Y z)
  have hh := hd.2.1
  have hm := hd.2.2.2.1
  have h0 := gauge_zero x hf.1 hp
  have hsm := gauge_smooth x hf hδ hp
  have hc : ContinuousOn (fun _ : ℝ => (0:TangentSpace I₀ x)) Paired.segment := continuousOn_const
  obtain ⟨hy,hy',_,_⟩ := tilted_mean hh hc hm (by simp) A 0
  have hpair : Paired.pair B h Y = 0 := by
    have he := (tilted_cost hh hc hsm h0 (gauge_norm x F hp) B).1
    exact he.trans (by simp [Paired.pair,coeff])
  have hB₂ : (∫ z, B₂ z ∂intervalLaw) = 0 := by
    exact (vertical_first hd hmax hy hy').trans (by rw [hpair,mul_zero])
  have hcont : ContinuousOn (fun z => fderiv ℝ U (0,h z)) Paired.segment := by
    intro z hz
    have hu := OrbitCenter.endpoint_smooth hf hφ 0 (by simpa using hδ) (h z)
    have hy : ContinuousOn (fun t => ((0:TangentSpace I₀ x),h t)) Paired.segment := continuousOn_const.prodMk hh
    have htemp := (hu.fderiv_right (m:=0) (by simp)).continuousAt.comp_continuousWithinAt
      (f:=fun t => ((0:TangentSpace I₀ x),h t)) (x:=z) (hy z hz)
    exact htemp
  have h1 : ContinuousOn B₁ Paired.segment := hcont.clm_apply continuousOn_const
  have h2 : ContinuousOn B₂ Paired.segment := hcont.clm_apply (continuousOn_const.prodMk hy)
  have hg : g = fun z => B₁ z + B₂ z := funext fun z => radial_derivative x hf hδ hp hφ (h z)
  rw [hg,integral_add (Paired.law_int h1) (Paired.law_int h2),hB₂,add_zero,
    ← (central_jet hφ x X).1]
  exact ⟨h1.add h2,Paired.center_first hd hmax X⟩

end MAKH.Profile
