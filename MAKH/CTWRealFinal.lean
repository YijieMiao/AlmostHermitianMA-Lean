module

public import MAKH.CTWRealTrace

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1200000 in
/-- The second-order version of the continuity argument. Only the
uniform upper bound on the scalar trace of smooth solutions of each
fixed path enters compactness. The smooth upgrade here starts at C². -/
theorem existence_of_path_trace (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 3 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (ha : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      (∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ) ∧
      ∃ T : ℝ, ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ) (τ : M → ℝ),
        ContMDiff I₀ 𝓘(ℝ) ∞ φ → solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b →
        TraceDensity n hw hw φ τ → (⨆ x, τ x) ≤ T)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  refine existence_of_modulus (m := 2) le_rfl (by norm_num) hd hJ hw hχ ev ι hev he hmul
    hi hu hinc hpart hest ?_ hF
  intro f hf
  obtain ⟨hup,hT⟩ := ha f hf
  exact ⟨hup,modulus_of_path_trace hd hn hJ hw hg hf hT⟩

end MAKH.CTW
