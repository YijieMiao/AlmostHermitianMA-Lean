module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : d → V) (hG : Continuous G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hτ : 0 < τ) (htau : τ < 1) {η : ℝ} (hη : 0 < η)
    {c : ℝ} {M : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ v w, A v w = A w v)
    (hb : ∀ y ∈ closedBall (0:V) τ, |u y - Jet.poly 0 c M A y| ≤ η * τ^2) :
    ∃ H : V →L[ℝ] V →L[ℝ] ℝ, (∀ v w, H v w = H w v) ∧ G (coeff e H) = 0 ∧
      ∀ y ∈ closedBall (0:V) τ, |u y - Jet.poly 0 c M H y| ≤ 4 * η * τ^2 :=
  correct_poly e hG hc hs ht hτ htau hη hsym hb
