module

import MAKH

open Bundle Filter Set Topology
open scoped Manifold ContDiff
open MAKH MAKH.Chart MAKH.AH MAKH.Mollify

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {p : ι → M} {K : ι → Set E}
  {A H α R : ℝ} {Ω : ℝ → ℝ}

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (hK : CoordinateCover p K)
    (e : OrthonormalBasis τ ℝ E) (hA : 0 ≤ A) (hH : 0 ≤ H) (hα : 0 < α) (h1 : α < 1)
    (hex : ∀ G : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
      ∃ u b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hχ u G b)
    (hest : ∀ B : ℝ, 0 ≤ B → ∃ κ T : ℝ, 0 < κ ∧ 0 ≤ T ∧
      ∀ (u G : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → (∀ x y, |G x - G y| ≤ B * dist x y ^ α) →
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u → solution n hw hχ u G b →
        EllipticWindow J ωg κ u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound T (localPotential E u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential E u (p a)) (e j) (e k) x y ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential E u (p a)) (e j) (e k) x y ≤ C :=
  holder_completion hd hJ hw hχ hK e hA hH hα h1 hex hest

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
      ∃ u b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hχ u G b)
    (hest : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ (κ T r : ℝ) (m : ι → ℝ → ℝ), 0 < κ ∧ 0 ≤ T ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ (u G : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u → solution n hw hχ u G b →
        EllipticWindow J ωg κ u ∧
        (∀ a, ∀ x ∈ K a, JetBound T (localPotential E u (p a)) x) ∧
        ∀ a, ∀ x ∈ K a, ∀ y ∈ K a, 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential E u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential E u (p a))) y‖ ≤ m a ‖x-y‖) :
    ∃ (C r : ℝ) (m : ι → ℝ → ℝ), 0 < C ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartC2 p K u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential E u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential E u (p a))) y‖ ≤ m a ‖x-y‖ :=
  root_dini_completion hd hJ hw hχ hK hA hR hΩ hn hi hex hest
