module

import MAKH

open MAKH MAKH.CTW MAKH.AH
open Bundle Set Filter MeasureTheory TauCeti TauCeti.PDE TopologicalSpace
open scoped Manifold ContDiff Distributions

section
variable {d : Type*} [Fintype d] {V : Opens (EuclideanSpace ℝ d)}
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀) (u g : F₀ → ℝ) (s : ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (hg : ContinuousOn g V)
    (ht : ∀ x ∈ V, 2 * g x = (∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (e i) (e j)) + fderiv ℝ u x (b x))
    (w : W1p volume V 2) (hw : W1p.value w =ᵐ[volume.restrict (V : Set _)] u)
    (φ : 𝓓(V,ℝ)) :
    energyFormH1 a (divergenceDrift a b) (fun _ => 2*s) w (W1p.ofTestFunctionₗ volume V 2 φ) =
      (∫ x in (V : Set _), φ x * (-2 * g x)) +
        (2*s) * ∫ x in (V : Set _), φ x * u x :=
  energy_trace a b u g s ha hu hg ht w hw φ
end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (s : ℝ) (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ChartEnergy n hw s y :=
  chart_energy hd hJ hw s y hy

