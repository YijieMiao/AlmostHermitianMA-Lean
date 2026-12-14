module

public import MAKH.FrameSplit

@[expose] public section
open Matrix Set MAKH.Intrinsic MAKH.Chart
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] {n : ℕ} [FiniteDimensional ℝ V]

def driftMatrix (j : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (v : Fin n → V) :
    (V →L[ℝ] ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
   ({ toFun := fun g : V →L[ℝ] ℝ => Matrix.of fun i k =>
      (⟨g (direction j B (v i) (j (v k))), g (direction j B (v i) (v k))⟩ : ℂ)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext i k; apply Complex.ext <;> simp } :
      (V →L[ℝ] ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)

theorem split_frame (e : OrthonormalBasis d ℝ V)
    {J : V → V →L[ℝ] V} {u : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (hj : ∀ X, J x (J x X) = -X)
    (A ω : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ X Y, A X Y = ω X Y + complexHessian J u x X Y)
    (T : V ≃L[ℝ] V) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V) :
    let v := fun i => T (b (.inl i))
    frameMatrix (J x) A T b = frameMatrix (J x) ω T b +
      driftMatrix (J x) (fderiv ℝ J x) v (fderiv ℝ u x) +
      project (columns e (J x) v) (hessian e u x) := by
  intro v
  apply Matrix.ext
  intro i k
  rw [Matrix.add_apply, Matrix.add_apply, projection_entry]
  simp only [frameMatrix, formMatrix, Matrix.of_apply, formPair, pullForm_apply,
    frameJ_apply, hA, split_hessian hu hJ hj, hj, map_neg]
  apply Complex.ext
  · change _ = _ + fderiv ℝ u x (direction (J x) (fderiv ℝ J x) (v i) (J x (v k))) + _
    simp only [v]
    ring
  · change _ = _ + fderiv ℝ u x (direction (J x) (fderiv ℝ J x) (v i) (v k)) + _
    simp only [v]
    ring


/-- The genuine exterior equation in the background unitary frame gives the
exact affine-plus-projection equation to which the elliptic estimates apply. -/
theorem wedge_to_frozen (e : OrthonormalBasis d ℝ V)
    {J : V → V →L[ℝ] V} {u : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (hj : ∀ X, J x (J x X) = -X)
    (A ω : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ X Y, A X Y = ω X Y + complexHessian J u x X Y)
    (ha : ∀ X Y, A X Y = -A Y X) (hta : ∀ X Y, A (J x X) (J x Y) = A X Y)
    (hpa : ∀ X, X ≠ 0 → 0 < A X (J x X))
    (hs : ∀ X Y, ω X Y = -ω Y X) (hω : ∀ X Y, ω (J x X) (J x Y) = ω X Y)
    (hpos : ∀ X, X ≠ 0 → 0 < ω X (J x X))
    (T : V ≃L[ℝ] V) (hT : ∀ X Y, ω (T X) (J x (T Y)) = ⟪X, Y⟫)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (hb : ∀ i, b (.inr i) = frameJ T (J x) (b (.inl i))) (c : ℝ) :
    let v := fun i => T (b (.inl i))
    let E := 1 + driftMatrix (J x) (fderiv ℝ J x) v (fderiv ℝ u x)
    let P := project (columns e (J x) v)
    (E + P (hessian e u x)).PosDef ∧
      (realWedge A ha ^ n = c • realWedge ω hs ^ n ↔ (E + P (hessian e u x)).det = (c:ℂ)) := by
  have ho := frameJ_orthogonal (J x) hj ω hs T hT
  have hunit : frameMatrix (J x) ω T b = 1 := by
    rw [frameMatrix, pull_metric (J x) ω hω T hT, fundamental_matrix _ ho b hb]
  have he := split_frame e hu hJ hj A ω hA T b
  dsimp only at he ⊢
  rw [hunit] at he
  rw [← he, realWedge_equation _ hj _ ha hta T b hb hpa ω hs hω hpos c, hunit,
    det_one,mul_one]
  exact ⟨frameMatrix_posDef _ hj _ ha hta T b hb hpa,Iff.rfl⟩

end MAKH.Frozen
