module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : d → V) (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν)
    (hf : Flatness e l L τ ν) (hG : Frozen.UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u)
    (htest : IsSupersolution e G u) {s a : ℝ} (hr : 0 < s) (ha : 0 < a)
    (hin : ball x s ⊆ ball (0:V) 1) (hb : ∀ y ∈ ball x s, |u y| ≤ a) (j : ℕ) :
    ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c M A y| ≤ a * (τ^ν)^j * (τ^j)^2 :=
  local_approximants e hτ ht hν hf hG hc hs htest hr ha hin hb j
