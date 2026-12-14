module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I₀" => 𝓘(ℝ,E)

example [T2Space M] (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p) (p : M) :
    ∃ U ∈ 𝓝 p, U ⊆ (chartAt E p).source ∧ ∀ f : E → ℝ,
      ContDiffOn ℝ ∞ f (chartAt E p).target → ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q) :=
  local_algebra ev ι hinc p

omit [IsManifold I₀ ∞ M] in

example (ev : Y →L[ℝ] C(M,ℝ))
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (p : M) (U : Set M)
    (ha : ∀ f : E → ℝ, ContDiffOn ℝ ∞ f (chartAt E p).target →
      ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q))
    (D : X → M → E →L[ℝ] ℝ)
    (hD : ∀ u, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q = D x q u)
    (A : E → E) (hA : ContDiffOn ℝ ∞ A (chartAt E p).target) :
    ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q = D x q (A (chartAt E p q)) :=
  contract_local ev hmul p U ha D hD A hA

end MAKH.CTW
