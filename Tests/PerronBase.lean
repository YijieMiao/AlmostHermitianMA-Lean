module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : d → V) (a : V) (t : ℝ) :
    hessian e (fun y ↦ q (t • (y-a))) x = t^2 • hessian e q (t • (x-a)) :=
  hessian_zoom e q x a t

example (e : d → V) (hu : IsSubsolution e G u) (hG : ConcaveOn ℝ univ G) (hz : G 0 = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : V}
    (hball : ∀ x ∈ ball (0:V) 1, a + t • x ∈ ball (0:V) 1) (c : ℝ) :
    IsSubsolution e G (fun y ↦ u (a + t • y) - c) :=
  hu.contract hG hz ht ht' hball c

example (e : OrthonormalBasis d ℝ V) (p : V) (a : ℝ) :
    hessian e (fun y ↦ a * ‖y-p‖^2) x = (2*a) • 1 :=
  quad_hessian e p a x
