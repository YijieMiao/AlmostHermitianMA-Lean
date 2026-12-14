module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}

example {m : ℕ} (hK : CoordinateCover p K)
    (hc : ∀ a, ContDiffOn ℝ m (localPotential E ψ (p a)) (interior (K a))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m ψ :=
  regular_of_cover hK hc

variable [FiniteDimensional ℝ E] [Finite ι] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {B : ℝ}

example {m : ℕ} (hM : 2 ≤ m) (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hm : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (φ i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hB : ∀ i x, |F i x| ≤ B)
    (hK : CoordinateCover p K)
    (hD : ∀ k ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ x ∈ K a,
      ‖iteratedFDeriv ℝ k (localPotential E (φ i) (p a)) x‖ ≤ C)
    (heq : ∀ a, ∀ σ : ℕ → ℕ, UniformEquicontinuous
      (fun i (x : K a) ↦ iteratedFDeriv ℝ m (localPotential E (φ (σ i)) (p a)) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m ψ ∧ solution n hw hχ ψ f b :=
  finite_solution_limit hM hd hJ hw hχ hs hm hF hB hK hD heq

end MAKH.CTW
