module
import MAKH
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace MAKH.CTW
open MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}

example {I : Type*} {K : Set E} (hK : IsCompact K)
    (u : I → E → ℝ) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ N : ℝ, 0 < N ∧ ∀ i,
      (∀ z ∈ U, JetBound (N*b i) (u i) z) ∧
        HolderOnWith (N*b i).toNNReal α (Jet.d2 (u i)) U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, (∀ z ∈ K, JetBound (C*b i) (u i) z) ∧
      HolderOnWith (C*b i).toNNReal α (Jet.d2 (u i)) K :=
  patch_jets hK u b hb h

end MAKH.CTW
