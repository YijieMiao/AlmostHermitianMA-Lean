module

public import MAKH.TorusLevi

@[expose] public section

/-! The complex manifold structure on the very same quotient space.
The complex charts are the real charts followed by (x,y) ↦ x + i y.
Their coordinate changes are translations over ℂ. -/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.Flat
variable {n : ℕ}

def complexCoordinates (n : ℕ) : Cover n ≃L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ => Complex.equivRealProdCLM.symm

theorem multiplication_i (X : Cover n) :
    complexCoordinates n (complexJ n X) = Complex.I • complexCoordinates n X := by
  funext j
  change (⟨-(X j).2,(X j).1⟩ : ℂ) = Complex.I * (⟨(X j).1,(X j).2⟩ : ℂ)
  apply Complex.ext <;> simp

def complexChart (p : Torus n) : OpenPartialHomeomorph (Torus n) (Fin n → ℂ) :=
  (flatChart p).transHomeomorph (complexCoordinates n).toHomeomorph

scoped instance complexAtlas : ChartedSpace (Fin n → ℂ) (Torus n) where
  atlas := range complexChart
  chartAt := complexChart
  mem_chart_source x := mem_ball_self (by norm_num)
  chart_mem_atlas x := mem_range_self x

theorem holomorphic_overlap (p q : Torus n) {x : Fin n → ℂ}
    (h : p + project ((complexCoordinates n).symm x) ∈ ball q (1/4)) :
    ContDiffAt ℂ ∞ ((complexChart q) ∘ (complexChart p).symm) x := by
  let L := complexCoordinates n
  let v := sectionVec (p + project (L.symm x) - q)
  have he : ContDiffAt ℂ ∞ (fun y => L v + (y - x)) x :=
    contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
  apply he.congr_of_eventuallyEq
  have hh := (transition_translation p q h).comp_tendsto
    (L.symm.continuous.tendsto x)
  filter_upwards [hh] with y hy
  change L (sectionVec (p + project (L.symm y) - q)) = L v + (y - x)
  exact (congrArg L hy).trans (by simp [L,v])

scoped instance torusComplexManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Torus n) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p,rfl⟩ := (show e ∈ range complexChart from he)
  obtain ⟨q,rfl⟩ := (show e' ∈ range complexChart from he')
  intro x hx
  exact (holomorphic_overlap p q (x := x) hx.1.2).contDiffWithinAt

end MAKH.Flat
