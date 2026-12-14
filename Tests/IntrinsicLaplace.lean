module

import MAKH

noncomputable section

open Bundle Manifold TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath
open scoped ContDiff Manifold RealInnerProductSpace
open MAKH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable {J : EndField E M} {n : ℕ}
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

example {ωg : TwoField E M} (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {φ : M → ℝ} {p : M} (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ p) :
    canonicalLaplacian J φ p = divergence I₀ (mgradient I₀ φ) p / 2 +
      mvfderiv I₀ φ p (driftVector J p) ∧
    (∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I₀ p)),
      driftVector J p = (4:ℝ)⁻¹ • ∑ i, polarDrift J p (b i) (b i)) ∧
    ∀ (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I₀ p)),
      (∀ i, e (.inr i) = J p (e (.inl i))) →
      driftVector J p = (2:ℝ)⁻¹ • ∑ i, TwoPoint.raw J p (e (.inl i)) (e (.inl i)) :=
  hermitian_laplace hd hJ hw hg hφ
