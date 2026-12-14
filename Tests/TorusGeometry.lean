module

import MAKH

open MAKH MAKH.Flat Set
open scoped Manifold ContDiff

variable {n : ℕ}

example : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Torus n) := inferInstance
example : IsManifold 𝓘(ℝ, Cover n) ∞ (Torus n) := inferInstance
example : CompactSpace (Torus n) ∧ ConnectedSpace (Torus n) := torus_compact_connected n
example (X : Cover n) :
    complexCoordinates n (complexJ n X) = Complex.I • complexCoordinates n X :=
  multiplication_i X
example (p q : Torus n) :
    IsLeast (pathLength '' {γ : ℝ → Torus n |
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Cover n) 1 γ ∧ γ 0 = q ∧ γ 1 = p}) (flatDist p q) :=
  distance_isLeast_length p q
example (u : Torus n → ℝ) (p : Torus n) :
    hessSize (Hess (inChart u p) 0) =
      √(∑ i, ∑ j, (Chart.realHessian (Chart.christoffel (fun _ => dot n) 0)
        (inChart u p) 0 (unitAxis i) (unitAxis j))^2) :=
  hess_orthonormal u p
example (u : Torus n → ℝ) (p : Torus n) :
    gradSize u p = √(∑ k, (fderiv ℝ (inChart u p) 0 (unitAxis k)) ^ 2) :=
  grad_orthonormal u p
example (u : Torus n → ℝ) (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u) :
    BddAbove (range fun p => hessSize (Hess (inChart u p) 0)) := hess_bdd hu
