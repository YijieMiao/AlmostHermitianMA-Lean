module

import MAKH

open MAKH MAKH.Flat ExteriorAlgebra

variable {n : ℕ}

example (X : Cover n) : (∑ i, ((X i).1 • eX i + (X i).2 • eY i)) = X :=
  cover_expansion X

example (A : Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ) (hA : ∀ X Y, A X Y = -A Y X)
    (X Y : Cover n) :
    wedgeEval ![X,Y] (exterior (fun U V ↦ A U V)) = A X Y :=
  exterior_eval A hA X Y

example (A : Cover n → Cover n → ℝ) : exterior A ∈ ⋀[ℝ]^2 (Module.Dual ℝ (Cover n)) :=
  exterior_mem A

example (A : Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ) (hA : ∀ X Y, A X Y = -A Y X) :
    exterior (fun X Y ↦ A X Y) = asRealWedge A hA :=
  exterior_canonical A hA

example (X Y : Cover n) : backgroundBilinear n X Y = background X Y :=
  backgroundBilinear_apply X Y

example (X Y : Cover n) : background X Y = -background Y X := background_skew X Y

example (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omegaBilinear u p X Y = omega u p X Y :=
  omegaBilinear_apply u p X Y

example (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omegaBilinear u p X Y = -omegaBilinear u p Y X :=
  omegaBilinear_skew u p X Y

example (u : Torus n → ℝ) (p : Torus n) :
    exterior (omega u p) = asRealWedge (omegaBilinear u p) (omegaBilinear_skew u p) :=
  exterior_omega u p

example (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    wedgeEval ![X,Y] (exterior (omega u p)) = omega u p X Y :=
  exterior_omega_eval u p X Y

example (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omega u p (complexJ n X) (complexJ n Y) = omega u p X Y :=
  omega_invariant u p X Y

example (u : Torus n → ℝ) (p : Torus n) :
    2 * trace (omega u p) = ∑ i : Fin n,
      (omega u p (eX i) (complexJ n (eX i)) + omega u p (eY i) (complexJ n (eY i))) / 2 :=
  trace_real_contraction u p

example (u : Torus n → ℝ) (p : Torus n) (c : ℝ) :
    exterior (omega u p) ^ n = c • (exterior (background (n := n))) ^ n ↔
      asRealWedge (omegaBilinear u p) (omegaBilinear_skew u p) ^ n =
        c • asRealWedge (backgroundBilinear n) (by
          intro X Y
          rw [backgroundBilinear_apply, backgroundBilinear_apply, background_skew X Y]) ^ n :=
  exterior_equation_iff u p c
