module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Matrix Metric Set

variable {V W d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

example (T : W ≃ₗᵢ[ℝ] V) {a : d → W} {b : d → V} (he : ∀ i, T (a i) = b i)
    {u : V → ℝ} {G : Matrix d d ℝ → ℝ}
    (hs : IsSubsolution b G u) (ht : IsSupersolution b G u) :
    IsSubsolution a G (u ∘ T) ∧ IsSupersolution a G (u ∘ T) :=
  ViscIsometry.transport T he hs ht

example (T : W ≃ₗᵢ[ℝ] V) {f : V → ℝ} {x y : W}
    (hf : ContDiffAt ℝ 2 f (T x)) (hg : ContDiffAt ℝ 2 f (T y)) :
    ‖Jet.d2 (f ∘ T) x - Jet.d2 (f ∘ T) y‖ = ‖Jet.d2 f (T x) - Jet.d2 f (T y)‖ :=
  ViscIsometry.norm_d2_sub_comp T hf hg

variable [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
    (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)

include hl hL in
example {u : V → ℝ} {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) :
    ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0 :=
  ViscIsometry.viscosity_interior e hl hL hG hc hs ht

include e hl hL in
example : ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ (u : V → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ ball (0:V) 1, |u y| ≤ a) →
      (∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ∀ y ∈ ball (0:V) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
        ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:V) (1/2),
        ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a*‖y-z‖^ν :=
  ViscIsometry.classical_ek_open e hl hL

include e hl hL in
example : ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ (u : V → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ ball (0:V) 1, |u y| ≤ a) →
      ContinuousOn u (ball 0 1) → IsSubsolution e G u → IsSupersolution e G u →
      (∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) ∧
      ∀ y ∈ ball (0:V) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
        ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:V) (1/2),
        ‖fderiv ℝ u y - fderiv ℝ u z‖ ≤ D*a*‖y-z‖ ∧
        ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a*‖y-z‖^ν :=
  ViscIsometry.viscosity_ek_open e hl hL

include e hl hL in
example [FiniteDimensional ℝ V] : DirichletOnUnit e l L ∧
    ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν :=
  ViscIsometry.frozen_pde e l L hl hL
