module

public import MAKH.FrameEquation

@[expose] public section
open Matrix Set MAKH.Intrinsic MAKH.Chart
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] {n : ℕ}

/-- A fixed list of real chart vectors induces a moving complex basis together
with its J-images. This removes the need to differentiate an eigenbasis. -/
def entries (j : V →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) (v : Fin n → V) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => (⟨A (v i) (j (v k)), A (v i) (v k)⟩ : ℂ)

theorem entries_eq_frame (j : V →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (T : V ≃L[ℝ] V) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V) :
    entries j A (fun i => T (b (.inl i))) = frameMatrix j A T b := by
  ext i k
  simp [entries, frameMatrix, formMatrix, formPair, pullForm_apply, frameJ_apply]

theorem change_entries (j : V →L[ℝ] V) (hj : ∀ X, j (j X) = -X)
    (T : V ≃L[ℝ] V) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (hb : ∀ i, b (.inr i) = frameJ T j (b (.inl i))) (v : Fin n → V) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, ∀ A : V →L[ℝ] V →L[ℝ] ℝ,
      (∀ X Y, A (j X) (j Y) = A X Y) → entries j A v = Rᴴ * frameMatrix j A T b * R := by
  let R : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun k i => coordinates b (T.symm (v i)) k
  refine ⟨R,?_⟩
  intro A hA
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  have h := frameMatrix_eval j hj A hA T b hb (T.symm (v i)) (T.symm (v k))
  rw [T.apply_symm_apply,T.apply_symm_apply] at h
  exact h.symm

variable [FiniteDimensional ℝ V]

theorem normalized_columns (hd : Module.finrank ℝ V = 2*n) (j : V →L[ℝ] V)
    (hj : ∀ X, j (j X) = -X)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ X Y, B X Y = -B Y X)
    (ht : ∀ X Y, B (j X) (j Y) = B X Y)
    (hp : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    ∃ v : Fin n → V, entries j B v = 1 := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hj B hs ht hp
  have ho := frameJ_orthogonal j hj B hs T hT
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hj T) ho hd
  refine ⟨fun i => T (b (.inl i)), ?_⟩
  rw [entries_eq_frame,frameMatrix,pull_metric j B ht T hT, fundamental_matrix _ ho b hb]

/-- The coordinate frame may be nonunitary. Both determinants acquire
exactly the same Jacobian factor. -/
theorem change_equation (hd : Module.finrank ℝ V = 2*n) (j : V →L[ℝ] V)
    (hj : ∀ X, j (j X) = -X) (A B : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hta : ∀ X Y, A (j X) (j Y) = A X Y)
    (hpa : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (ht : ∀ X Y, B (j X) (j Y) = B X Y)
    (hp : ∀ X, X ≠ 0 → 0 < B X (j X))
    (v : Fin n → V) (hv : (entries j B v).det ≠ 0) (c : ℝ) :
    (entries j A v).PosDef ∧
      (realWedge A ha ^ n = c • realWedge B hs ^ n ↔
        (entries j A v).det = (c:ℂ) * (entries j B v).det) := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hj B hs ht hp
  have ho := frameJ_orthogonal j hj B hs T hT
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hj T) ho hd
  obtain ⟨R,hR⟩ := change_entries j hj T b hb v
  rw [hR B ht, det_mul, det_mul] at hv
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have h₂ := right_ne_zero_of_mul hv
  rw [hR A hta,hR B ht,realWedge_equation _ hj _ ha hta T b hb hpa B hs ht hp c]
  constructor
  · exact (frameMatrix_posDef j hj A ha hta T b hb hpa).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_det_ne_zero h₂)
  simp only [det_mul]
  rw [← mul_assoc (c:ℂ), mul_left_comm (c:ℂ), mul_left_inj' h₂, mul_right_inj' h₁]

end MAKH.Frozen
