module

import MAKH

open Bundle Manifold TauCeti.Manifold Filter Topology Set Metric MAKH MAKH.Profile
open scoped Real InnerProductSpace ContDiff Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

variable {φ W : M → ℝ} {K L C D A ρ : ℝ}

example (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) (x : M) (X : TangentSpace I x) :
    fderiv ℝ (tangentPotential I φ W x) 0 X = mvfderiv I φ x X / W x ∧
    Jet.d2 (tangentPotential I φ W x) 0 X X = hessian I φ x X X / W x :=
  normal_jet hφ hW hw x X

example (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (h1 : ∀ y, ‖fderiv ℝ (tangentPotential I φ W y) 0‖ ≤ L)
    (h2 : ∀ y, ‖Jet.d2 (tangentPotential I φ W y) 0‖ ≤ C*K)
    (hL : L ≤ K) (hD : 0 ≤ D)
    {x : M} {v : TangentSpace I x} (hc : NormalChange (I:=I) D x v)
    (hcomp : W (riemannianExp I M x v) ≤ 2 * W x) :
    ‖fderiv ℝ (tangentPotential I φ W x) v‖ ≤ 2 * (L*D) ∧
      ‖Jet.d2 (tangentPotential I φ W x) v‖ ≤ (2*(D+C*D*D))*K :=
  normal_bounds hφ hW hw h1 h2 hL hD hc hcomp

example (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (hpeak : IsGreatest (tangentPeaks (I:=I) φ W) K)
    (hK : 0 < K) (hA : 0 ≤ A) (hk : ∀ y, 1 ≤ K * W y)
    (hpair : ∀ (x : M) (X : TangentSpace I x), ‖X‖ = 1 →
      ∃ Y : TangentSpace I x, ‖Y‖ = 1 ∧ -A ≤ hessian I φ x X X + hessian I φ x Y Y)
    (x : M) :
    ‖Jet.d2 (tangentPotential I φ W x) 0‖ ≤ (2*(1+A))*K :=
  center_hess_bound hφ hW hw hpeak hK hA hk hpair x
