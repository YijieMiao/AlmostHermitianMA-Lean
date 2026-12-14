module

public import MAKH.CTWContinueEstimate
public import MAKH.CTWContinueMixed
public import MAKH.CTWExist

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- The linear equation on the Banach spaces follows from the ordinary
unshifted a priori estimate, interpolation and density of smooth data.
Use Borel measure locally in the proof, with the metric of the given form. -/
theorem shift_range_of_bounds (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (hW : MixedVolume n hw ev ι)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, Canonical n hw (ev (ι x)) (ev y) →
      ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    ShiftRange n hw ev ι := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨_,L,_,_,hc,_⟩ := residual_of_mixed hd hJ hw ev ι hev he hmul hW 0
  obtain ⟨K,hK,h⟩ := hest
  have hh := shifted_estimate ev ι L hint ⟨K,hK,fun x ↦ h x (L x) (hc x)⟩
  obtain ⟨s,hs,hr⟩ :=
    smooth_shift_of_estimate hd hJ hw ev ι L hev hu hc hinc hdense hh
  refine ⟨s,hs,fun g ↦ ?_⟩
  obtain ⟨x,hx⟩ := hr g
  change L x - s • ι x = g at hx
  exact ⟨x, by rw [← sub_eq_iff_eq_add.mp hx]; exact hc x⟩

end MAKH.CTW
