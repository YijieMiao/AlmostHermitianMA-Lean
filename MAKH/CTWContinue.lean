module

public import MAKH.CTWContinueRange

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

/-- Existence and uniqueness for two backgrounds, from Banach space
mapping properties and a priori estimates. Only the initial mixed volume
is required. There is no linear solvability or compactness hypothesis. -/
theorem existence_of_bounds (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 3 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (hW : MixedVolume n hw ev ι)
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (ha : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      PathRegularity n hw f ∧ PathBounds n hw f)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  have hu' (z : X) : ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)) := (hu z).of_le (by norm_num)
  have hk := compact_of_interpolation ev ι (unit_equicontinuous (ev.comp ι)
    (fun z ↦ (hu z).of_le (by norm_num))) hint
  apply two_background hd hJ hw hχ hF
  intro f hf
  obtain ⟨x,hx⟩ := hinc ⟨f,hf⟩
  obtain ⟨hboot,hD⟩ := ha f hf
  refine endpoint_of_open hd hJ hw hf.continuous hD
    (path_open hd hJ hw ev ι hev he hmul hi hk hu ⟨ι x,hx⟩ ?_ hboot)
  intro t φ b hφ hs
  have ht : ContMDiff I₀ 𝓘(ℝ) ∞ (fun p ↦ (t:ℝ)*f p) :=
    (contMDiff_const (c := (t:ℝ))).mul hf
  let hΩ := solution_background hJ hw hw hφ hs
  have hW' := mixed_at_solution hJ hw ev ι hmul hu' hinc hW ht hφ hs
  exact ⟨hW',shift_range_of_bounds hd hJ hΩ ev ι hev he hmul hu' hinc hdense hint hW'
    (hest _ hΩ)⟩

end MAKH.CTW
