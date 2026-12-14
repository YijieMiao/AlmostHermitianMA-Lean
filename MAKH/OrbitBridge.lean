module

public import MAKH.OrbitCenterData
public import MAKH.OrbitFiber
public import MAKH.OrbitMixed

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M] [CompactSpace M]
  {φ w : M → ℝ} {θ : ℝ → ℝ} {x : M} {h : ℝ → TangentSpace I x}
  {m B r R ρ δ : ℝ} {F : Frame (I:=I) x}

set_option maxHeartbeats 1600000 in
/-- Variance comparison on the actual manifold. No comparison hypothesis
on vertical variations or derivative of the maximizing profile is used.
The two geometric inputs concern the paired horizontal comparison and
the oscillation of the mixed endpoint error. -/
theorem spread_of_comparison {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hF : SmoothFrame δ F) (hd : 0 < δ) (hd' : δ ≤ ρ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hh : ContinuousOn h Paired.segment) (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ δ/2)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hr : r ∈ Ioo 0 R)
    (hc : cost intervalLaw id B h = r^2) (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R))
    (hm : IsGreatest (paperValues (I:=I) φ (fun y => Real.exp (w y)) θ B ρ) m)
    (hm' : 0 < m) (hvalue : paperRatio (I:=I) φ (fun y => Real.exp (w y)) θ B x h = m)
    (hp : 0 < θ r) (hp' : θ r ≤ 1)
    {A C M' a c T ε : ℝ} (hε : r ≤ ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M') (ha : 0 ≤ a)
    (hc' : 0 ≤ c) (hT : 0 ≤ T)
    (J : TangentSpace I x →L[ℝ] TangentSpace I x) (ho : ∀ X, ‖J X‖ = ‖X‖)
    (Y : TangentSpace I x → ℝ → TangentSpace I x)
    (hY : ∀ X, ‖X‖ = 1 → ContinuousOn (Y X) Paired.segment ∧
      (∫ z, Y X z ∂intervalLaw) = 0 ∧ ∀ z ∈ Paired.segment, ‖Y X z‖ ≤ M'*r) :
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let U := base (I:=I) φ x
    let W := base (I:=I) w x
    let V := endpoint φ F
    (∀ z ∈ Paired.segment, ‖Jet.d2 U (h z)‖ ≤ C*L) → ‖fderiv ℝ W 0‖ ≤ a →
    |q+p^2-2*p| ≤ c →
    (∀ X, ‖X‖ = 1 →
      Q B r p q L U W V h X (Y X) + Q B r p q L U W V h (J X) (Y (J X)) ≤ A*L*ε^2) →
    (∀ X : TangentSpace I x, ‖X‖ = 1 → ∃ f : TangentSpace I x →L[ℝ] ℝ,
      ∀ z ∈ Paired.segment, ∀ Z,
        |fderiv ℝ (fderiv ℝ V) (0,h z) (X,-X) (0,Z) - f Z| ≤ T*L*r*‖Z‖) →
    fiberSpread e U h ≤ varianceConstant (Fintype.card ι) A B C M' a c T * L * ε := by
  intro L p q U W V hH hgrad hβ hcmp he
  have hdata := data (m:=m) hF hd hφ hw hh hb hz hr hc hs hθ hi
  have hcost : 0 < cost intervalLaw id B h := hc.symm ▸ pow_pos hr.1 2
  have hmax := maximizes hF.1 hd' hm hvalue hcost
  have hu := base_smooth hφ x
  have hS := endpoint_represents hu (endpoint_zero hF.1 φ)
    (fun v => (endpoint_smooth hF hφ 0 (by simpa using hd) v).of_le (by simp)) h
  have hcont : ContinuousOn (fun z => fderiv ℝ (orbitGrad U) (h z)) Paired.segment :=
    ((orbitGrad_smooth hu).fderiv_right (m:=0) (by simp)).continuous.comp_continuousOn hh
  obtain ⟨_,_,_,_,_,hq⟩ := quadratic_gauge hr hs hθ hi
  exact variance_of_centered e hdata hmax hS hcont (by linarith) (by linarith) hq
    (by positivity) hε hA hB hC hM ha hc' hT (fun z hz =>
      (orbitGrad_norm_bound hu (h z)).trans (hH z hz)) hgrad hβ J ho Y hY hcmp he

end MAKH.OrbitCenter
