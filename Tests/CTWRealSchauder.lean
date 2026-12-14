module
import MAKH
noncomputable section
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.Chart MAKH.Intrinsic MAKH.AH MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}
  {n : ℕ} {J : EndField E M} {Ω : TwoField E M}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 600000 in

example (hΩ : IsPositiveForm J Ω) (hK : CoordinateCover p K)
    (S : X →L[ℝ] C(M,ℝ))
    (hN : ∀ {C : ℝ}, 0 ≤ C → ∀ x : X, (∀ q, |S x q| ≤ C) →
      (∀ i, ∀ y ∈ interior (K i), JetBound C (localPotential E (S x) (p i)) y) →
      (∀ i, HolderOnWith C.toNNReal α (Jet.d2 (localPotential E (S x) (p i))) (interior (K i))) →
      ‖x‖ ≤ C)
    (h : ∀ (q : M) (z : E), z ∈ (chartAt E q).target → ∃ U ∈ 𝓝 z,
      ∃ k : ℝ, 0 < k ∧ ∀ (f y : C(M,ℝ)) (C : ℝ≥0), ContMDiff I₀ 𝓘(ℝ) ∞ f →
      HolderWith C α y → Canonical n hΩ f y →
      (∀ w ∈ U, JetBound (k*(‖y‖+(C:ℝ)+‖f‖)) (localPotential E f q) w) ∧
      HolderOnWith (k*(‖y‖+(C:ℝ)+‖f‖)).toNNReal α (Jet.d2 (localPotential E f q)) U) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : X) (y : C(M,ℝ)) (C : ℝ≥0),
        ContMDiff I₀ 𝓘(ℝ) ∞ (S x) → HolderWith C α y →
        Canonical n hΩ (S x) y → ‖x‖ ≤ k * (‖y‖ + C + ‖S x‖) :=
  linear_from_charts hΩ hK S hN h

end MAKH.CTW
