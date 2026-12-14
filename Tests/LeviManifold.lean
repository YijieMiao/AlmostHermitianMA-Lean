module

import MAKH

noncomputable section

open Bundle MAKH.Riemannian
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E]

example :
    ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
      D.IsMetricCompatible ∧ D.torsion = 0 ∧
      ∀ D' : CovariantDerivative I E (TangentSpace I : M → Type _),
        D'.IsMetricCompatible → D'.torsion = 0 →
        ∀ (x : M) (X : TangentSpace I x) (Y : Π t : M, TangentSpace I t),
          MDiffAt (T% Y) x → D Y x X = D' Y x X :=
  exists_unique_leviCivita I

variable {x : M} {X Y Z : Π t : M, TangentSpace I t}

example (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    CovariantDerivative.leviCivitaConnection I M Y x (X x) -
      CovariantDerivative.leviCivitaConnection I M X x (Y x) = VectorField.mlieBracket I X Y x :=
  leviCivita_torsion I hX hY

example (X : Π t : M, TangentSpace I t)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    (d% (fun t ↦ inner ℝ (Y t) (Z t)) x) (X x) =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) +
        inner ℝ (Y x) (CovariantDerivative.leviCivitaConnection I M Z x (X x)) :=
  leviCivita_metric I X hY hZ
