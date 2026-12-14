module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

local notation "I₀" => 𝓘(ℝ,E)

example (ev : Y →L[ℝ] C(M,ℝ))
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (p : M) (U : Set M) (hU : U ⊆ (chartAt E p).source)
    (ha : ∀ f : E → ℝ, ContDiffOn ℝ ∞ f (chartAt E p).target →
      ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q))
    (u : X → E → ℝ) (hu : ∀ x, ContDiffOn ℝ 2 (u x) (chartAt E p).target)
    (h₁ : ∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
      ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a)
    (h₂ : ∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
      ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b)
    (j : E → E →L[ℝ] E) (hj : ContDiffOn ℝ ∞ j (chartAt E p).target)
    (A B : E → E) (hA : ContDiffOn ℝ ∞ A (chartAt E p).target)
    (hB : ContDiffOn ℝ ∞ B (chartAt E p).target) :
    ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q =
      fderiv ℝ (dc j (u x)) (chartAt E p q) (A (chartAt E p q)) (B (chartAt E p q)) :=
  dc_entry ev hmul p U hU ha u hu h₁ h₂ j hj A B hA hB

end MAKH.CTW
