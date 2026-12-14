module

public import MAKH.CTWRealSpace
public import MAKH.CTWRealSchauder
public import MAKH.CTWJetBanach
public import MAKH.OrbitTrace

@[expose] public section

noncomputable section
namespace MAKH.CTW

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff NNReal


open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {α : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A concrete finite-atlas continuity argument. The local linear estimate is
used only for smooth functions, and only in the fixed finite atlas chosen here. -/
theorem smooth_of_local_estimate (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ha : 0 < α) (ha' : α < 1)
    {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E}
    (hK : CoordinateCover p K)
    (hchart : ∀ q : M, ∃ U ∈ 𝓝 (chartAt E q q), ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 f →
      (∀ i, ∃ C, HolderOnWith C α (Jet.d2 (localPotential E f (p i))) (interior (K i))) →
      ∃ C, HolderOnWith C α (Jet.d2 (localPotential E f q)) U)
    (hlinear : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω) (q : M) (z : E),
      z ∈ (chartAt E q).target → ∃ U ∈ 𝓝 z,
      ∃ k : ℝ, 0 < k ∧ ∀ (f y : C(M,ℝ)) (C : ℝ≥0), ContMDiff I₀ 𝓘(ℝ) ∞ f →
      HolderWith C α y → Canonical n hΩ f y →
      (∀ w ∈ U, JetBound (k*(‖y‖+(C:ℝ)+‖f‖)) (localPotential E f q) w) ∧
      HolderOnWith (k*(‖y‖+(C:ℝ)+‖f‖)).toNNReal α (Jet.d2 (localPotential E f q)) U) :
    ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b := by
  obtain ⟨X,_,_,_,S,hi,hu,hinc,hH,hN⟩ := Jets.exists_space hK ha ha'.le
  refine smooth_of_holder_space hd hn hJ hw hχ hg ha ha'.le S hi hu hinc ?_ ?_
    (Profile.uniform_trace hd hn hJ hw hχ hg)
  · intro q
    obtain ⟨U,hU,h⟩ := hchart q
    exact ⟨U,hU,fun x => h (S x) (hu x) (hH x)⟩
  · intro Ω hΩ
    exact linear_from_charts hΩ hK S hN (hlinear Ω hΩ)

end MAKH.CTW
