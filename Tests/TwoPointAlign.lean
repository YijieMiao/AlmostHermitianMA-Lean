module

import MAKH

noncomputable section

open MAKH MAKH.TwoPoint
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian MAKH.GeoPath Bundle Module
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)

example (f : Frame n E) (X Y : V) : f.vec (X-Y) = f.vec X - f.vec Y :=
  MAKH.TwoPoint.Frame.vec_sub f X Y

variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg : TwoField E M}

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

example (p : M) (S : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) p)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) : Frame n E :=
  MAKH.TwoPoint.chartFrame p S b

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField j) (hw : IsPositiveForm j ωg)
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) (x y : M)
    (U : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) y)
    (e : TangentSpace 𝓘(ℝ,E) x) (he : ‖e‖ = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hclose : ∀ X, ‖X‖ ≤ 1 → ‖U.symm (j y (U X)) - j x X‖ ≤ C*dist x y) :
    ∃ ex ey : Frame n E,
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧ ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      (∀ X : V, ‖atPoint x ex X‖ = ‖X‖ ∧ inner ℝ e (atPoint x ex X) = (X i).re) ∧
      (∀ Y : V, ‖atPoint y ey Y‖ = ‖Y‖ ∧ inner ℝ e (U.symm (atPoint y ey Y)) = (Y i).re) ∧
      (∀ X Y : V, ‖atPoint x ex Y - atPoint x ex X‖ = ‖Y-X‖) ∧
      (∀ Y : V, ‖Y‖ ≤ 1 → ‖U.symm (atPoint y ey Y) - atPoint x ex Y‖ ≤
        13^(n+1)*C*dist x y) :=
  MAKH.TwoPoint.aligned_pair hd hj hw hm i x y U e he hC hclose
