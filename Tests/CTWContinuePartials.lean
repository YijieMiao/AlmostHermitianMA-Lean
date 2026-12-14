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
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [T2Space M]

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b)) :
    MixedVolume n hw ev ι :=
  mixed_of_partials hd hJ hw ev ι he hmul hu hinc hpart

end MAKH.CTW
