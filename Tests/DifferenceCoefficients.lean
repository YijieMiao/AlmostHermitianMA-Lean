module

import MAKH

open MAKH MAKH.Boot Metric Set Filter Topology TauCeti.PDE
open scoped NNReal ContDiff

set_option maxHeartbeats 1600000

example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p v : X} {R t : ℝ} {α K : ℝ≥0} {f : X → Y}
    (hf : ContDiffOn ℝ 1 f (ball p (3*R)))
    (hd : HolderOnWith K α (fderiv ℝ f) (ball p (3*R)))
    (ht : 0 < t) (hr : ‖t • v‖ < R) :
    HolderOnWith (K * ‖v‖₊) α (fun x => t⁻¹ • (f (x + t • v) - f x)) (ball p (2*R)) :=
  holder_difference hf hd ht hr

variable {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}

example {p : V} {z : V → Z} {u : V → ℝ} {U : Set V} {α : ℝ≥0}
    (hα : 0 < α) (hα' : α < 1) (ho : IsOpen U) (hp : p ∈ U)
    (hz : ContDiffOn ℝ 1 z U) (hdz : LocalHolder α U (fderiv ℝ z))
    (hu : ContDiffOn ℝ 2 u U) (hdu : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    {W : Set (Data V Z)} (hw : W ∈ 𝓝 (state z u p)) :
    ∃ R : ℝ, 0 < R ∧ ball p (3*R) ⊆ U ∧ MapsTo (state z u) (ball p (3*R)) W ∧
    ∃ N H M : ℝ≥0, HolderOnWith N α (state z u) (ball p (3*R)) ∧
      HolderOnWith H α (fderiv ℝ z) (ball p (3*R)) ∧
      (∀ x ∈ ball p (3*R), ‖fderiv ℝ z x‖ ≤ M ∧ ‖Jet.d2 u x‖ ≤ M) :=
  local_state hα hα' ho hp hz hdz hu hdu hw

local notation "X" => EuclideanSpace ℝ (Fin (m+1))

example (A : Data X Z →L[ℝ] ℝ) (u : X → ℝ) (x : X) :
    Sharp.pair (coeff A) (Sharp.N u x) = A (0,0,fderiv ℝ (fderiv ℝ u) x) :=
  coeff_pair A u x

example {α K : ℝ≥0} {a : X → CoeffDual (Data X Z)} {S : Set X}
    (ha : HolderOnWith K α a S) (i j : Fin (m+1)) :
    HolderOnWith K α (fun x => coeff (a x) i j) S :=
  coeff_Holder ha i j

example {F : Data X Z → ℝ} {q : Data X Z} (hel : Elliptic F q) :
    ∃ l L : ℝ, ∃ W ∈ 𝓝 (D F q),
      ∀ (a : X → CoeffDual (Data X Z)) (S : Set X), (∀ x ∈ S, a x ∈ W) →
      UniformlyEllipticOn S (fun x => coeff (a x)) l L :=
  coeff_elliptic hel
