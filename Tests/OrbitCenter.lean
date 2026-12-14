module

import MAKH

open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
open MAKH MAKH.OrbitCenter CovariantDerivative
open MAKH.Profile MAKH.Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]


variable [IsRiemannianManifold I M] [CompactSpace M]
  {φ w : M → ℝ} {θ : ℝ → ℝ} {x : M} {h : ℝ → TangentSpace I x}
  {m B r R ρ δ p q L : ℝ} {F : Frame (I:=I) x} {ψ : ℝ → ℝ} {K C G : ℝ}

set_option maxHeartbeats 1800000

example :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F ∧
      (∀ X Z : TangentSpace I x, ‖X‖ = 1 → ‖Z‖ = 1 →
        ‖alongCurve (leviCivitaConnection I M) (maximalGeodesic I M x X)
          (fun t : ℝ => F (t • X) Z) 0‖ ≤ K) ∧
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ G A ρ : ℝ, ρ ≤ δ →
      ‖fderiv ℝ (base (I:=I) φ x) 0‖ ≤ G →
      (∀ v, ‖v‖ < ρ → ‖Jet.d2 (base (I:=I) φ x) v‖ ≤ A) →
      ∀ X : TangentSpace I x, ‖X‖ = 1 → ∃ g : TangentSpace I x →L[ℝ] ℝ,
      ∀ v : TangentSpace I x, ‖v‖ < ρ → ∀ W : TangentSpace I x,
        |Jet.d2 (endpoint φ F) (0,v) (X,-X) (0,W) - g W| ≤ (2*A+G)*K*‖v‖*‖W‖ :=
  OrbitCenter.uniform_cov_frames (I:=I) (M:=M)

example :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F ∧
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ G A ρ : ℝ, ρ ≤ δ →
      ‖fderiv ℝ (base (I:=I) φ x) 0‖ ≤ G →
      (∀ v, ‖v‖ < ρ → ‖Jet.d2 (base (I:=I) φ x) v‖ ≤ A) →
      ∀ X : TangentSpace I x, ‖X‖ = 1 → ∃ g : TangentSpace I x →L[ℝ] ℝ,
      ∀ v : TangentSpace I x, ‖v‖ < ρ → ∀ W : TangentSpace I x,
        |Jet.d2 (endpoint φ F) (0,v) (X,-X) (0,W) - g W| ≤ (2*A+G)*K*‖v‖*‖W‖ :=
  OrbitCenter.uniform_mixed_frames (I:=I) (M:=M)

example (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R))
    (hd : 0 < δ) (hd' : δ ≤ ρ)
    (ht : 4*G/K < R) (ht' : 2*(4*G/K)/√(1/3) ≤ δ/2)
    (hmax : ProfileMaximum (I:=I) φ (fun y => Real.exp (w y)) θ K B ρ C G)
    (hh : AEStronglyMeasurable h intervalLaw) (hz : (∫ z,h z ∂intervalLaw) = 0)
    (hb : ∀ᵐ z ∂intervalLaw, ‖h z‖ ≤ ρ) (hp : 0 < cost intervalLaw id B h)
    (he : paperRatio (I:=I) φ (fun y => Real.exp (w y)) θ B x h =
      sSup (paperValues (I:=I) φ (fun y => Real.exp (w y)) θ B ρ)) :
    let W := fun y => Real.exp (w y)
    let m := sSup (paperValues (I:=I) φ W θ B ρ)
    let r := √(cost intervalLaw id B h)
    let p := 2-θ r
    let q := r * deriv (fun s => 2-θ s) r
    let L := m * W x * Real.exp (-gaugeI θ r)
    K/2 < m ∧ m ≤ 2*C*K ∧ IsGreatest (paperValues (I:=I) φ W θ B ρ) m ∧
      r ∈ Ioo 0 R ∧ r ≤ 4*G/K ∧ q ≤ 0 ∧
      ∃ g : ℝ → TangentSpace I x, g =ᵐ[intervalLaw] h ∧
        (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ g z ∧ ‖g z‖ ≤ 2*r/√(1/3) ∧
          ‖deriv g z‖ ≤ 2*r/√(1/3)) ∧
        ∀ F : Frame (I:=I) x, SmoothFrame δ F →
          Data m δ B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) g ∧
          Maximizes m δ B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) g :=
  OrbitCenter.from_profile hφ hw hs hθ hi hd hd' ht ht' hmax hh hz hb hp he

omit [IsRiemannianManifold I M] [CompactSpace M] [I.Boundaryless] in
example
    (hd : Data m δ B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h)
    (hm : Maximizes m δ B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h)
    (X : TangentSpace I x) {Z : ℝ → TangentSpace I x}
    (hZ : ContinuousOn Z Paired.segment) (hZm : (∫ z,Z z ∂intervalLaw) = 0) :
    let f := varied m B φ w ψ F h X Z
    let A := Q B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) h X Z
    f 0 = 0 ∧ IsLocalMin f 0 ∧ ContinuousAt f 0 ∧ HasDerivAt f 0 0 ∧
      HasDerivAt (deriv f) A 0 ∧ 0 ≤ A :=
  OrbitCenter.second_variation hd hm X hZ hZm
