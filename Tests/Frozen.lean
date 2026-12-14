module

import MAKH

open Matrix Set MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ η : ℝ} {d : Type*} [Fintype d] [DecidableEq d]

-- MA L1831–1859. Amplitude scaling, spatial scaling, and barrier signs.
example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ)
    {W : Matrix d ι ℂ} (hw : (gram W).map Complex.ofReal ∈ window d η)
    (P : Matrix d d ℝ) {a : ℝ} (ha : 0 < a) :
    let F := op κ E W
    let G := fun N => (F (P + a • N) - F P) / a
    G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
    ∀ Q N : Matrix d d ℝ, N.PosSemidef →
      κ * (η / 2) * N.trace ≤ G (Q + N) - G Q ∧
      G (Q + N) - G Q ≤ κ⁻¹ * (η⁻¹ / 2) * N.trace :=
  normalized_operator hκ h₁ E hw P ha

example (F : Matrix d d ℝ → ℝ) {l μ C : ℝ}
    (hF : ∀ P N, N.PosSemidef → l * N.trace ≤ F (P+N) - F P)
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (Q : Matrix d d ℝ) (hq : |F Q| ≤ μ) :
    F (Q - (2 * C * μ) • 1) ≤ 0 ∧ 0 ≤ F (Q + (2 * C * μ) • 1) :=
  barrier_signs F hF hμ hC hc Q hq

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {s : ℝ} (hs : 0 < s) (u : V → ℝ) (x : V) :
    fderiv ℝ (fderiv ℝ (fun y => u (s • y) / s^2)) x =
      fderiv ℝ (fderiv ℝ u) (s • x) :=
  scaled_hessian hs u x

example {s : ℝ} (hs : 0 < s) (u p : V → ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u (s • x)) (hp : ContDiffAt ℝ 2 p (s • x)) :
    fderiv ℝ (fderiv ℝ (fun y => (u (s • y) - p (s • y)) / s^2)) x =
      fderiv ℝ (fderiv ℝ u) (s • x) - fderiv ℝ (fderiv ℝ p) (s • x) :=
  remainder_hessian hs u p x hu hp

example {S : Set V} (v : V → ℝ) {a : ℝ} (ha : 0 < a) (ν C : ℝ) :
    let u := a⁻¹ • v
    (∀ x ∈ S, ContDiffAt ℝ 2 u x) →
    (∀ x ∈ S, ‖u x‖ ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C) →
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      C * dist x y ^ ν) →
    (∀ x ∈ S, ContDiffAt ℝ 2 v x) ∧
    (∀ x ∈ S, ‖v x‖ ≤ a * C ∧ ‖fderiv ℝ v x‖ ≤ a * C ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ a * C) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤
      a * C * dist x y ^ ν) :=
  recover_holder v ha ν C

example (e : d → V) (v : V → ℝ) (x : V) (i j : d) :
    hessian e v x i j = fderiv ℝ (fderiv ℝ v) x (e i) (e j) := rfl

example (e : d → V) (F : Matrix d d ℝ → ℝ)
    (P : Matrix d d ℝ) (v : V → ℝ) (x : V) {a : ℝ} (ha : 0 < a) :
    let G := fun N => (F (P + a • N) - F P) / a
    G (hessian e (a⁻¹ • v) x) = 0 ↔ F (P + hessian e v x) = F P :=
  normalized_hessian_equation e F P v x ha

example (e : d → V) (F : Matrix d d ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (u p : V → ℝ) (x : V) (hu : ContDiffAt ℝ 2 u (s • x)) (hp : ContDiffAt ℝ 2 p (s • x))
    (P : Matrix d d ℝ) (hP : hessian e p (s • x) = P) :
    let w := fun y => (u (s • y) - p (s • y)) / s^2
    F (P + hessian e w x) - F P = F (hessian e u (s • x)) - F P :=
  scaled_residual e F hs u p x hu hp P hP
