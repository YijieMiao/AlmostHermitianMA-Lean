module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1) (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x))) (p₀ : M)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    let m := (ContinuousMap.evalCLM ℝ p₀).comp (ev.comp ι)
    let N := L - m.smulRight (1:Y)
    ∃ C : ℝ, 0 < C ∧ ∀ y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) →
      ∃ x, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) ∧ N x = y ∧ ‖x‖ ≤ C * ‖y‖ :=
  smooth_inverse_bound hd hJ hw ev ι L hev he hi hu hinc hc p₀ hest

end MAKH.CTW
