module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
open MAKH MAKH.CTW
open SobolevH1 AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ (v : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw v (fun p => y p + c) :=
  nonhom_of_metric hd hJ hw hg y hy

assert_no_sorry MAKH.CTW.nonhom_of_metric
#print axioms MAKH.CTW.nonhom_of_metric
