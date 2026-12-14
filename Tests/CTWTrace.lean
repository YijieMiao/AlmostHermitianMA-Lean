module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open MAKH MAKH.CTW
open AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀)
    (ht : MapsTo L.symm Ω (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d₀ ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : F₀ → Matrix d₀ d₀ ℝ) (b : F₀ → F₀),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) ∧ ContDiffOn ℝ ∞ b Ω ∧
      (∀ x ∈ Ω, (a x).PosDef) ∧
      ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
      ∀ x ∈ Ω, 2 * g (q x) = (∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) + fderiv ℝ (v ∘ q) x (b x) :=
  local_trace hd hJ hw p L Ω ht

assert_no_sorry MAKH.CTW.local_trace
#print axioms MAKH.CTW.local_trace
