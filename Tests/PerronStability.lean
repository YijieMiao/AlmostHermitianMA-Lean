module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hc : Continuous G)
    (h : ∀ x ∈ ball (0:V) 1, ∀ δ > (0:ℝ), ∃ v : V → ℝ,
      ContinuousOn v (ball 0 1) ∧ IsSubsolution e G v ∧
      (∀ y ∈ ball (0:V) 1, v y ≤ u y) ∧ u x - δ < v x) :
    IsSubsolution e G u :=
  subsolution_sup e hc h

example (e : OrthonormalBasis d ℝ V) (hc : Continuous G)
    (h : ∀ x ∈ ball (0:V) 1, ∀ δ > (0:ℝ), ∃ v : V → ℝ,
      ContinuousOn v (ball 0 1) ∧ IsSupersolution e G v ∧
      (∀ y ∈ ball (0:V) 1, u y ≤ v y) ∧ v x < u x + δ) :
    IsSupersolution e G u :=
  supersolution_inf e hc h
