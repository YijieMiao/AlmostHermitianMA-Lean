module

import MAKH

open Matrix Set Metric MAKH MAKH.Frozen
variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

example (e : d → V) {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) : (hessian e f x).PosSemidef :=
  minimum_hessian e hf hm

example (e : d → V) {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hessian e (u-v) x = hessian e u x - hessian e v x :=
  hessian_sub e hu hv

variable [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]
variable (e : OrthonormalBasis d ℝ V) (G : Matrix d d ℝ → ℝ)
    (w v : V → ℝ) {l C μ : ℝ}

example (hl : 0 < l) (hc : 1 ≤ 2 * Fintype.card d * l * C) (hμ : 0 ≤ μ)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hw : ContinuousOn w (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (hdw : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y)
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → w y ≤ v y)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) - G (hessian e w y) ≤ μ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    w x - v x ≤ C * μ * (1 - ‖x‖^2) :=
  compare_upper e G w v hl hc hμ hG hw hv hdw hdv hb he x hx

example (hl : 0 < l) (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hw : ContinuousOn w (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (hdw : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y)
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → w y = v y)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e w y)| ≤ μ)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) = 0)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |w x - v x| ≤ C * μ * (1 - ‖x‖^2) ∧ |w x - v x| ≤ C * μ :=
  compare_solution e G w v hl hc hG hw hv hdw hdv hb hr he x hx

example {a : ℝ} (hl : 0 < l)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (h0 : G 0 = 0) (hv : ContinuousOn v (closedBall 0 1))
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → |v y| ≤ a)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) = 0)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |v x| ≤ a ∧ (a = 0 → v x = 0) :=
  amplitude e G v hl hG h0 hv hdv hb he x hx
