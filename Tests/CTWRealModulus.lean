module
import MAKH
open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Abp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

example (m n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : PathModulus m n hw F ↔
  ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ →
      solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b →
      ∀ y ∈ U, ∀ z ∈ U, dist y z < δ →
        dist (iteratedFDeriv ℝ m (localPotential E φ p) y)
          (iteratedFDeriv ℝ m (localPotential E φ p) z) < ε := Iff.rfl

variable {n : ℕ} {F : M → ℝ}
variable [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

example {m : ℕ} (hM : 2 ≤ m) (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathModulus m n hw F)
    (hboot : ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) m φ →
      solution n hw hw φ (fun p ↦ (t:ℝ)*F p) b → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) :
    IsClosed (Parameters n hw F) :=
  closed_of_modulus hM hd hJ hw hf hD hboot

end MAKH.CTW
