module

import MAKH

open Matrix Set MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : Type*} [Fintype d] [DecidableEq d]

-- L1753–1757. A real vector is encoded by its unitary coordinates v.
example (W : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    project W N = (1/2 : ℝ) • (Wᴴ * N.map Complex.ofReal * W) := rfl

example (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.IsSymm) :
    (project W N).IsHermitian :=
  project_hermitian W hN

example (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.PosSemidef) :
    (project W N).PosSemidef :=
  project_nonneg W hN

example (W : Matrix d ι ℂ) (N : Matrix d d ℝ) (v : ι → ℂ) :
    let X := fun z j => ((W *ᵥ z) j).re
    (star v ⬝ᵥ project W N *ᵥ v).re =
      (X v ⬝ᵥ N *ᵥ X v + X (Complex.I • v) ⬝ᵥ N *ᵥ X (Complex.I • v)) / 2 :=
  project_frame_identity W N v

example (W : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    (project W N).trace.re = (gram W * N).trace / 2 :=
  project_trace W N

example (W : Matrix d ι ℂ) : gram W = frame W * (frame W)ᴴ :=
  gram_frame W

example {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (hne : S.Nonempty) (W : X → Matrix d ι ℂ) (hw : ContinuousOn W S)
    (hi : ∀ x ∈ S, Function.Injective (fun v => v ᵥ* frame (W x))) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ x ∈ S,
      (gram (W x)).map Complex.ofReal ∈ window d η :=
  compact_frame_window hs hne W hw hi

example {η : ℝ} {W : Matrix d ι ℂ} (hw : (gram W).map Complex.ofReal ∈ window d η)
    {N : Matrix d d ℝ} (hN : N.PosSemidef) :
    η / 2 * N.trace ≤ (project W N).trace.re ∧
      (project W N).trace.re ≤ η⁻¹ / 2 * N.trace :=
  project_trace_bounds hw hN

example (W : Matrix d ι ℂ) (N : Matrix d d ℝ) (v : ι → ℂ) :
    let X := fun j => ((W *ᵥ v) j).re
    let Y := fun j => ((W *ᵥ v) j).im
    (star v ⬝ᵥ project W N *ᵥ v).re = (X ⬝ᵥ N *ᵥ X + Y ⬝ᵥ N *ᵥ Y) / 2 :=
  project_quadratic W N v

example {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ W : Matrix d ι ℂ,
      Function.Injective (fun v => v ᵥ* frame W) →
      c ≤ (gram W).det → (gram W).trace ≤ T →
      (gram W).map Complex.ofReal ∈ window d η :=
  gram_window hc hT
