module

import MAKH

open MAKH MAKH.CTW MAKH.CTW.Jets MAKH.Chart MAKH.AH Metric Set Filter Topology Bundle
open scoped NNReal ContDiff Manifold

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {α : ℝ≥0} {f : E → ℝ} (ho : IsOpen U) {u : ℕ → E → ℝ}
    {a : ℕ → Packet U} {b : Packet U}
    (ha : ∀ i, Valid α (u i) (a i)) (hf : ∀ x ∈ U, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (ht : Tendsto a atTop (𝓝 b)) : Valid α f b :=
  Valid.limit ho ha hf ht

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type v} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  {ι : Type w} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}

local notation "I₀" => 𝓘(ℝ,E)

example [IsManifold I₀ ∞ M] (hK : CoordinateCover p K)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ (X : Type (max u v w)) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (S : X →L[ℝ] C(M,ℝ)),
      Function.Injective S ∧ (∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x)) ∧
      (∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ q, S x q = v q) ∧
      (∀ x i, ∃ C, HolderOnWith C α
        (fderiv ℝ (fderiv ℝ (localPotential E (S x) (p i)))) (interior (K i))) ∧
      ∀ {C : ℝ}, 0 ≤ C → ∀ x : X, (∀ q, |S x q| ≤ C) →
        (∀ i, ∀ y ∈ interior (K i), JetBound C (localPotential E (S x) (p i)) y) →
        (∀ i, HolderOnWith C.toNNReal α
          (fderiv ℝ (fderiv ℝ (localPotential E (S x) (p i)))) (interior (K i))) →
        ‖x‖ ≤ C :=
  Jets.exists_space hK ha ha'

omit [CompactSpace M] [Fintype ι] in
example [IsManifold I₀ ∞ M] (hK : CoordinateCover p K) (ha : 0 < α)
    (f : C(M,ℝ)) :
    f ∈ Set.range (Jets.ev p K α) ↔ ContMDiff I₀ 𝓘(ℝ) 2 f ∧
      ∀ i, ∃ C, HolderOnWith C α
        (fderiv ℝ (fderiv ℝ (localPotential E f (p i)))) (interior (K i)) :=
  Jets.range_iff hK ha f
