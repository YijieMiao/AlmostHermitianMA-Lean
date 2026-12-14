module

import MAKH

open Bundle Manifold TauCeti.Manifold Set Metric MAKH.GeoPath MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    (J : EndField E M) (hJ : IsComplexField J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ (D : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
          (v : TangentSpace I₀ x), ‖v‖ = dist x y →
        (∀ t ∈ Icc (0:ℝ) 1, ∀ X Y,
          ⟪D t X,Y⟫ = ⟪nablaJ J (segment I₀ r x y t) (P t v) (P t X),P t Y⟫) →
        ContinuousOn D (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖D t - D 0‖ ≤ C * (dist x y)^2 :=
  nablaJ_lipschitz J hJ
