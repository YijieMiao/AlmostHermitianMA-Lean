module

public import MAKH.CTWRealOpen
public import MAKH.CTWRealEstimate
public import MAKH.CTWRealVolume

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

/-- Arbitrary smooth data sufficiently near zero in the algebra norm
have a correction. This uses neither interpolation nor density in Y.
Only a Schauder estimate for smooth potentials enters the argument. -/
theorem smooth_relative_open (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p) (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hW : MixedVolume n hw ev ι)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    ∀ᶠ g in 𝓝 (0:Y), ContMDiff I₀ 𝓘(ℝ) ∞ (ev g) →
      ∃ (z : X) (c : ℝ), ∀ p,
        realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
          (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
        Real.exp (ev g p + c) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  let p₀ := Classical.arbitrary M
  let m := (ContinuousMap.evalCLM ℝ p₀).comp (ev.comp ι)
  obtain ⟨A,L,h₀,hdA,hc,hA⟩ := residual_of_mixed hd hJ hw ev ι hev he hmul hW m
  have hi' := smooth_inverse_bound hd hJ hw ev ι L hev he hi hu hinc hc p₀ hest
  let Q := fun y ↦ ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)
  let P := fun x ↦ Q (ι x)
  have hz : P 0 := by
    unfold P Q
    rw [map_zero,map_zero]
    exact contMDiff_const
  have hadd (x z : X) (hx : P x) (hz : P z) : P (x + z) := by
    unfold P Q
    rw [map_add,map_add]
    exact hx.add hz
  have hsub (y w : Y) (hy : Q y) (hw : Q w) : Q (y - w) := by
    unfold Q
    rw [map_sub]
    exact hy.sub hw
  have hs : ∀ᶠ x in 𝓝 (0:X), P x → Q (A x) :=
    hA.mono fun x ha hx ↦ log_residual_smooth hd hJ hw hx (m x) ha
  have ho := open_on_class P Q hz hadd hsub A _ h₀ hdA hs hi' hA
  filter_upwards [ho] with g hg
  intro h
  obtain ⟨z,hz,rfl⟩ := hg h
  exact ⟨z,m z,hz⟩

end MAKH.CTW
