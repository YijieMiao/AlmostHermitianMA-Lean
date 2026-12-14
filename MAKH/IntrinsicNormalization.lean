module

public import MAKH.IntrinsicDensity
public import MAKH.Normalization

@[expose] public section

/-!
# Normalization bounds directly from the exterior-form equation

The chart domain has a fixed auxiliary Euclidean norm. The positive background
form ω is independent of that norm. The logarithmic ratio G is specified by
the equality ωⁿ = exp(G) χⁿ. Neither a matrix representation of the potential
nor a determinant identity is an input.
-/

noncomputable section

namespace MAKH.Intrinsic

open Matrix Module Chart
open scoped ComplexOrder MatrixOrder

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- In chart coordinates use the actual background form, replacing the
auxiliary Euclidean fundamental term in deformedForm. -/
def potentialForm (φ : M → ℝ) (J : M → E → E →L[ℝ] E)
    (ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ω x + (deformedForm (J x) (localPotential E φ x) (chartAt E x x) -
    fundamental (J x (chartAt E x x)))

theorem potentialForm_apply (φ : M → ℝ) (J : M → E → E →L[ℝ] E)
    (ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) (X Y : E) :
    potentialForm φ J ω x X Y = ω x X Y +
      complexHessian (J x) (localPotential E φ x) (chartAt E x x) X Y := by
  change ω x X Y + (deformedForm (J x) (localPotential E φ x) (chartAt E x x) X Y -
    inner ℝ (J x (chartAt E x x) X) Y) = _
  rw [deformedForm_apply, add_sub_cancel_left]

theorem potentialForm_skew (φ : M → ℝ) (J : M → E → E →L[ℝ] E)
    (ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) (hs : ∀ X Y, ω x X Y = -ω x Y X)
    (X Y : E) : potentialForm φ J ω x X Y = -potentialForm φ J ω x Y X := by
  rw [potentialForm_apply, potentialForm_apply, hs]
  unfold complexHessian type11 ddc
  ring

theorem potentialForm_type (φ : M → ℝ) (J : M → E → E →L[ℝ] E)
    (ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M)
    (hjj : ∀ X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ht : ∀ X Y, ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ω x X Y)
    (X Y : E) : potentialForm φ J ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) =
      potentialForm φ J ω x X Y := by
  rw [potentialForm_apply, potentialForm_apply, ht, complexHessian_J hjj]

/-- MA §2.1, comparing the top forms at the two extrema. -/
theorem normalization_of_forms {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [Nonempty M] {n : ℕ} (hd : Module.finrank ℝ E = 2 * n)
    (φ F G : M → ℝ) (β : ℝ) (J : M → E → E →L[ℝ] E)
    (ω χ : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hφ : Continuous φ)
    (hu : ∀ x, ContDiffAt ℝ 2 (localPotential E φ x) (chartAt E x x))
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hjj : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hs : ∀ x X Y, ω x X Y = -ω x Y X)
    (ht : ∀ x X Y, ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ω x X Y)
    (hp : ∀ x X, X ≠ 0 → 0 < ω x X (J x (chartAt E x x) X))
    (hχ : ∀ x X Y, χ x X Y = -χ x Y X)
    (had : ∀ x X, X ≠ 0 → 0 < potentialForm φ J ω x X (J x (chartAt E x x) X))
    (hg : ∀ x, realWedge (ω x) (hs x) ^ n =
      Real.exp (G x) • realWedge (χ x) (hχ x) ^ n)
    (he : ∀ x, realWedge (potentialForm φ J ω x) (potentialForm_skew φ J ω x (hs x)) ^ n =
      Real.exp (F x + β) • realWedge (χ x) (hχ x) ^ n) :
    ∃ x y, (∀ z, φ x ≤ φ z) ∧ (∀ z, φ z ≤ φ y) ∧
      G x - F x ≤ β ∧ β ≤ G y - F y := by
  have hrel (x : M) :
      realWedge (potentialForm φ J ω x) (potentialForm_skew φ J ω x (hs x)) ^ n =
        Real.exp (F x + β - G x) • realWedge (ω x) (hs x) ^ n := by
    rw [he, hg, smul_smul, ← Real.exp_add, sub_add_cancel]
  have localData (x : M) := matrix_of_density (J x (chartAt E x x)) (hjj x)
    (potentialForm φ J ω x) (potentialForm_skew φ J ω x (hs x))
    (potentialForm_type φ J ω x (hjj x) (ht x)) hd (had x) (ω x) (hs x) (ht x) (hp x)
    _ (hrel x)
  choose V B _hV hB hdet hQ using localData
  have hquad (x : M) (v : Fin n → ℂ) :
      (star v ⬝ᵥ B x *ᵥ v).re = (star v ⬝ᵥ v).re +
        complexHessian (J x) (localPotential E φ x) (chartAt E x x)
          (V x v) (J x (chartAt E x x) (V x v)) := by
    rw [(hQ x v).1, (hQ x v).2, potentialForm_apply]
  obtain ⟨x, y, hmin, hmax, _, _, hlow, hhigh⟩ :=
    normalization_bounds φ F G β J V B hφ hu hJ hjj hB hquad hdet
  exact ⟨x, y, hmin, hmax, hlow, hhigh⟩

end MAKH.Intrinsic
