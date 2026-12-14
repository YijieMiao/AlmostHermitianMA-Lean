module

import MAKH
noncomputable section
open Bundle Module Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace
open MAKH MAKH.CTW
open AH Intrinsic Chart Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)

local notation "d₀" => Fin (finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (ht : L.symm x ∈ (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d₀ ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : Matrix d₀ d₀ ℝ) (b : F₀), a.PosDef ∧
      ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
      2 * g (q x) = (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) +
        fderiv ℝ (v ∘ q) x b := local_trace_at hd hJ hw p L x ht

