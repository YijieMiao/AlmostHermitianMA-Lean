module

import MAKH

open MAKH MAKH.Frozen Matrix Metric Set

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]
    {G : Matrix d d ℝ → ℝ} {u v : V → ℝ} {l L : ℝ}
    (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)

include hl hL hG in
example (hc : ContinuousOn u (ball 0 1)) (hu : Perron.IsSubsolution e G u) :
    ∀ K : Set V, K ⊆ ball (0:V) 1 → IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ w : V → ℝ, ∀ x ∈ K, ContDiffAt ℝ 2 w x ∧
      0 ≤ G (hessian e w x) ∧ |w x - u x| < ε :=
  ViscInterior.smooth_approx e hl hL hG hc hu

include hl hL hG in
example (hc : ContinuousOn u (closedBall 0 1)) (hu : Perron.IsSubsolution e G u)
    (hd : ContinuousOn v (closedBall 0 1)) (hv : Perron.IsSupersolution e G v)
    {a : ℝ} (hb : ∀ y, ‖y‖ = 1 → u y - v y ≤ a) :
    ∀ x ∈ closedBall (0:V) 1, u x - v x ≤ a :=
  ViscInterior.comparison e hl hL hG hc hu hd hv hb

include hl hL hG in
example (hc : ContinuousOn u (closedBall 0 1))
    (hu : Perron.IsSubsolution e G u) (hu' : Perron.IsSupersolution e G u)
    (hd : ContinuousOn v (closedBall 0 1))
    (hv : Perron.IsSubsolution e G v) (hv' : Perron.IsSupersolution e G v)
    {b : ℝ} (hb : ∀ y, ‖y‖ = 1 → |u y - v y| ≤ b) :
    ∀ x ∈ closedBall (0:V) 1, |u x - v x| ≤ b :=
  ViscInterior.stability e hl hL hG hc hu hu' hd hv hv' hb

include hl hL hG in
example (hc : ContinuousOn u (ball 0 1)) (hu : Perron.IsSubsolution e G u)
    (hd : ContinuousOn v (ball 0 1)) (hv : Perron.IsSupersolution e G v)
    {x : V} (hx : x ∈ ball (0:V) 1) {q : V → ℝ} (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax (u-v-q) x) :
    ∀ P N : Matrix d d ℝ, P.PosSemidef → N.PosSemidef → hessian e q x = P-N →
      0 ≤ L * P.trace - l * N.trace :=
  ViscInterior.pucci_difference e hl hL hG hc hu hd hv hx hq hm

include hl hL hG in
example (hc : ContinuousOn u (ball 0 1))
    (hu : Perron.IsSubsolution e G u) (hv : Perron.IsSupersolution e G u)
    (h : V) {x : V} (hx : x ∈ ball (0:V) 1) (hp : x+h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x) :
    (IsLocalMax ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (hessian e q x)) ∧
    (IsLocalMin ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (-hessian e q x)) :=
  ViscInterior.pucci_first_difference e hl hL hG hc hv hu h hx hp q hq

include hl hL hG in
example (hc : ContinuousOn u (ball 0 1))
    (hu : Perron.IsSubsolution e G u) (hv : Perron.IsSupersolution e G u)
    (h : V) {a : ℝ} (ha : 0 < a) {x : V} (hx : x ∈ ball (0:V) 1)
    (hp : x+h ∈ ball (0:V) 1) (hn : x-h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax ((fun y => a*(u (y+h) + u (y-h) - 2*u y)) - q) x) :
    PucciUpper l L (hessian e q x) :=
  ViscInterior.pucci_second_difference e hl hL hG hc hv hu h ha hx hp hn q hq hm

include e hl hL in
example : ∃ K : ℝ, 0 < K ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
    Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
    ∀ x ∈ ball (0:V) (1/2), ∀ y ∈ ball (0:V) (1/2), |u x-u y| ≤ K*‖x-y‖ :=
  ViscInterior.viscosity_lipschitz e hl hL

include e hl hL in
example : ∃ K : ℝ, 0 < K ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
    Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
    ∀ x ∈ ball (0:V) (1/8), ∀ h ∈ closedBall (0:V) (1/8),
      u (x+h) + u (x-h) - 2*u x ≤ K * ‖h‖^2 :=
  ViscInterior.viscosity_second_upper e hl hL

include e hl hL in
example : ∃ K : ℝ, 0 < K ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
    Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
    ∀ x ∈ ball (0:V) (1/8), ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ 1/8 →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2 :=
  ViscInterior.viscosity_semiconcave e hl hL
