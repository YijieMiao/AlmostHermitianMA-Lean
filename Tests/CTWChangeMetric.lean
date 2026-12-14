module

import MAKH

noncomputable section
open Bundle Set Filter Topology TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace MAKH.CTW
open MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫_ℝ)
    (x : M) (X Y : TangentSpace I₀ x) :
    atCenter ωg x X (inFrame J x (chartAt E x x) Y) = ⟪X,Y⟫_ℝ :=
  center_compatible hm x X Y

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) {P : Prop}
    (h : ∀ [_g : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
       [_hc : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x)]
       [_hs : IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)],
       IsPositiveForm J ωg →
       (∀ (p : M) (V W : TangentSpace I₀ p),
         atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) → P) : P :=
  with_positive_metric hJ hw h

end MAKH.CTW
