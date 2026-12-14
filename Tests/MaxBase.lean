module

import MAKH

open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric MAKH MAKH.Profile
open scoped Real InnerProductSpace ContDiff Manifold Classical

section Riemannian
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

variable {φ W : M → ℝ} {θ : ℝ → ℝ} {K B ρ C R L : ℝ}

example (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 8*C+4 < B)
    (hl : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖fderiv ℝ (tangentPotential I φ W x) v‖ ≤ L)
    (hc : ∀ x (v : TangentSpace I x), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I φ W x) v‖ ≤ C*K)
    (hpeak : IsGreatest (tangentPeaks (I:=I) φ W) K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hgain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) :
    let m := sSup (tangentTrials (I:=I) φ W (penalty θ) B ρ)
    K/2 < m ∧ m ≤ 2*C*K ∧
    (∀ x (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) ≤
        m * penalty θ (cost intervalLaw id B u)) ∧
    ∃ (x : M) (u : ℝ → TangentSpace I x), AEStronglyMeasurable u intervalLaw ∧
      (∫ t, u t ∂intervalLaw) = 0 ∧ (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) ∧
      0 < cost intervalLaw id B u ∧
      (∫ t, tangentPotential I φ W x (u t) ∂intervalLaw) =
        m * penalty θ (cost intervalLaw id B u) :=
  riemannian_max hφ hW hw hρ hK hC hL hB hl hc hpeak hθ hi hr hp hgain

example [Nonempty M] [Nontrivial (FrameSpace E)]
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) :
    ∃ K, IsGreatest (tangentPeaks (I:=I) φ W) K :=
  tangent_peak_exists hφ hW hw

example :
    ∃ ρ D : ℝ, 0 < ρ ∧ 1 ≤ D ∧ ∀ x : M, ∀ v : TangentSpace I x, ‖v‖ ≤ ρ →
      NormalChange (I:=I) D x v :=
  uniform_normal_change

end Riemannian

section Euler
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {θ : ℝ → ℝ} {K B ρ C R L m : ℝ}

example (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 8*C+4 < B) (hlarge : 16*L ≤ K*ρ*√(1/3))
    (h : ContDiff ℝ ∞ U) (h0 : U 0 = 0)
    (hl : ∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ L)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C*K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hm : K/2 < m)
    (hmax : ∀ u : ℝ → E, AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, U (u t) ∂intervalLaw) ≤ m * penalty θ (cost intervalLaw id B u))
    {u : ℝ → E} (hu : AEStronglyMeasurable u intervalLaw)
    (hz : (∫ t, u t ∂intervalLaw) = 0) (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ)
    (hpos : 0 < cost intervalLaw id B u)
    (he : (∫ t, U (u t) ∂intervalLaw) = m * penalty θ (cost intervalLaw id B u)) :
    let P := cost intervalLaw id B u
    let a := coeff intervalLaw id u
    let p := 2-θ √P
    let D := m * Real.exp (-gaugeI θ √P)
    √P ≤ 4*L/K ∧ K/4 ≤ D ∧
    ∃ (ℓ : E) (g : ℝ → E), Measurable g ∧ g =ᵐ[intervalLaw] u ∧
      (∫ t, ⟪orbitGrad U (g t), g t⟫_ℝ ∂intervalLaw) = p * (D * P) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
        orbitGrad U (g t) = ℓ + (p*D) • ((1+B) • g t - B • (t • a)) ∧
        (p*D*(1+B)) • deriv g t - fderiv ℝ (orbitGrad U) (g t) (deriv g t) = (p*D*B) • a ∧
        ‖g t‖ ≤ 2 * √P / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ ∧
        ‖deriv g t‖ ≤ 2 * √P / √(1/3) :=
  every_maximizer_smooth hρ hK hC hL hB hlarge h h0 hl hc hθ hi hr hp hm hmax hu hz hb hpos he

example {k r : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hr : ∀ᶠ j in atTop, 0 ≤ r j ∧ r j ≤ 4*L/k j) :
    Tendsto r atTop (𝓝 0) :=
  moving_scale_vanishes hk hr

end Euler
