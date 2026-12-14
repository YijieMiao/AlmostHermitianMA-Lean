module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

/-!
# Intrinsic Levi-Civita connection on the real tangent bundle

On an arbitrary finite-dimensional C² real manifold with a C¹ Riemannian
metric we use Mathlib's construction by Koszul duality. Uniqueness is asserted
on differentiable fields, the natural domain of a first-order operator.
-/

noncomputable section

open Bundle
open scoped Manifold

namespace MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E]

/-- Existence and uniqueness, with the differentiability domain explicit. -/
theorem exists_unique_leviCivita :
    ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
      D.IsMetricCompatible ∧ D.torsion = 0 ∧
      ∀ D' : CovariantDerivative I E (TangentSpace I : M → Type _),
        D'.IsMetricCompatible → D'.torsion = 0 →
        ∀ (x : M) (X : TangentSpace I x) (Y : Π t : M, TangentSpace I t),
          MDiffAt (T% Y) x → D Y x X = D' Y x X := by
  have h := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := M) I
  refine ⟨CovariantDerivative.leviCivitaConnection I M, h.isMetricCompatible, h.torsion, ?_⟩
  intro D' hm ht x X Y hY
  exact h.uniqueness I (cov' := D') ⟨hm, ht⟩ hY X

variable {x : M} {X Y Z : Π t : M, TangentSpace I t}

/-- Intrinsic torsion identity as a Lie bracket of vector fields. -/
theorem leviCivita_torsion (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    CovariantDerivative.leviCivitaConnection I M Y x (X x) -
      CovariantDerivative.leviCivitaConnection I M X x (Y x) = VectorField.mlieBracket I X Y x :=
  (CovariantDerivative.torsion_eq_zero_iff _).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) hX hY

/-- Intrinsic product rule for the Riemannian metric. -/
theorem leviCivita_metric (X : Π t : M, TangentSpace I t)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    (d% (fun t ↦ inner ℝ (Y t) (Z t)) x) (X x) =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) +
        inner ℝ (Y x) (CovariantDerivative.leviCivitaConnection I M Z x (X x)) :=
  (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hY hZ

end MAKH.Riemannian
