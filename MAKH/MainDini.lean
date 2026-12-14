module

public import MAKH.TraceWindowMain
public import MAKH.CTWRealSolve
public import MAKH.OrbitTrace

@[expose] public section
open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}


/-- Theorem 1.2(2) and Corollary 4.2. No smooth existence, elliptic
regularity estimate or geometric variation family is assumed. -/
theorem root_dini (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) :
    (∃ C : ℝ, 0 < C ∧
      (∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∃ u b, solution n hw hχ u F b ∧
          (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
          (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b)) ∧
      (∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖)) ∧
    ∀ (q : M) (S : Set V), IsCompact S → S ⊆ (chartAt V q).target →
      ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
        Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u q)) x -
            fderiv ℝ (fderiv ℝ (localPotential V u q)) y‖ ≤ m ‖x-y‖ := by
  refine Frozen.root_dini_uniform hd hn hJ hw hχ hg hA hR hΩ hnn hi
    (CTW.smooth_exists hd hn hJ hw hχ hg) ?_
  intro S _ hS
  by_cases h : ∃ F : M → ℝ, IsDataModulus F (scaled S Ω) (R/S)
  · obtain ⟨_,hr,_,hn',hm,_⟩ := h
    exact Profile.uniform_trace hd hn hJ hw hχ hg A (R/S) (scaled S Ω) hA hr hm hn' hS
  exact ⟨0,fun _ F _ _ _ _ hm ↦ (h ⟨F,hm⟩).elim⟩

end MAKH.PaperOne
