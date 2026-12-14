module

public import MAKH.CTWRealFinite
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section
open scoped Manifold
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

abbrev Data (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Z × (V →L[ℝ] ℝ) × (V →L[ℝ] V →L[ℝ] ℝ)

variable {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def state (z : V → Z) (u : V → ℝ) (x : V) : Data V Z :=
  (z x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

abbrev D {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A → ℝ) := fderiv ℝ f

def Elliptic (F : Data V Z → ℝ) (q : Data V Z) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < (D F q) (0, 0, (innerSL ℝ v).smulRight (innerSL ℝ v))

def LocalHolder (α : ℝ≥0) (U : Set V) (f : V → Z) : Prop :=
  ∀ x ∈ U, ∃ s ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f s

def FirstStep (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (α : ℝ≥0) : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set V}, IsOpen U → ∀ (z : V → Z) (u : V → ℝ) (F : Data V Z → ℝ),
    ContDiffOn ℝ 1 z U → LocalHolder α U (fderiv ℝ z) →
    ContDiffOn ℝ 2 u U → LocalHolder α U (fderiv ℝ (fderiv ℝ u)) →
    (∀ x ∈ U, F (state z u x) = 0) →
    (∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x)) →
    (∀ x ∈ U, Elliptic F (state z u x)) →
    ∀ v : V, ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x v) U ∧
      LocalHolder α U (fderiv ℝ (fderiv ℝ (fun x ↦ fderiv ℝ u x v)))

end MAKH.Boot
