module

public import MAKH.CTWContinue
public import MAKH.CTWContinuePartials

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

/-- The smooth endpoint for arbitrary smooth backgrounds and smooth data,
conditional on ordinary local derivative bounds, Banach space embeddings,
the unshifted linear a priori estimate and nonlinear regularity estimates. -/
theorem existence_of_local_bounds (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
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
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (ha : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      PathRegularity n hw f ∧ PathBounds n hw f)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  have hW := mixed_of_partials hd hJ hw ev ι he hmul
    (fun x ↦ (hu x).of_le (by norm_num)) hinc hpart
  exact existence_of_bounds hd hJ hw hχ ev ι hev he hmul hi hu hinc hdense hint hW hest ha hF

end MAKH.CTW
