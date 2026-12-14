module

public import MAKH.CTWRealAssemble
public import MAKH.CTWHolderChart
public import MAKH.TraceSchauderCanonical

@[expose] public section

noncomputable section
namespace MAKH.CTW

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff NNReal


open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- Smooth solvability for two positive background forms. The proof uses
the actual finite-atlas and scalar Hölder Banach spaces with exponent 1/2. -/
theorem smooth_exists (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E := E) (M := M)
  have ha : 0 < (1/2 : ℝ≥0) := by norm_num
  have ha' : (1/2 : ℝ≥0) < 1 := by norm_num
  exact smooth_of_local_estimate hd hn hJ hw hχ hg ha ha' hK
    (holder_chart hK ha ha') (fun _ hΩ => TraceSchauder.canonical hd hJ hΩ hn ha ha')

/-- Both the normalized potential and the balancing constant are unique. -/
theorem smooth_exists_unique (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  obtain ⟨u,b,hu,hs⟩ := smooth_exists hd hn hJ hw hχ hg F hF
  refine ⟨(u,b),⟨hu,hs⟩,?_⟩
  rintro ⟨v,c⟩ ⟨_,hv⟩
  exact Prod.ext_iff.mpr (solution_unique hd hJ hw hχ hv hs)

end MAKH.CTW
