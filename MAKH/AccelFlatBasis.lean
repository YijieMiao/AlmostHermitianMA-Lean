module
public import MAKH.WedgeFlat
public import MAKH.Frozen
public import MAKH.FrozenFrame
@[expose] public section
noncomputable section
open Set Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
namespace MAKH.Flat
variable {n : ℕ}
local notation "Iₙ" => Fin n ⊕ Fin n
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
set_option maxHeartbeats 1300000

/-- Split the real coordinates into the n factors of the covering space. -/
def splitCoordinates (n : ℕ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃L[ℝ] Cover n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => (v (.inl i),v (.inr i))
      invFun := fun X => WithLp.toLp 2 (Sum.elim (fun i => (X i).1) (fun i => (X i).2))
      left_inv := by intro x;ext i;cases i <;> rfl
      right_inv := by intro x;rfl
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }

def splitRoot : ℝ := √(1/2:ℝ)

/-- The real background associated to the product two-form is 2I.
Thus the columns of the projection must be normalized by 1/√2. -/
def splitFrame (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Sum.elim
    (fun k => if k=j then (splitRoot : ℂ) else 0)
    (fun k => if k=j then -(splitRoot : ℂ)*Complex.I else 0) i

variable (n) in
theorem splitFrame_gram :
    Frozen.gram (splitFrame n) = (1/2:ℝ) • (1 : Matrix Iₙ Iₙ ℝ) := by
  have he : Frozen.frame (splitFrame n) = splitRoot • (1 : Matrix Iₙ Iₙ ℝ) := by
    ext i j
    cases i <;> cases j <;> simp [Frozen.frame,splitFrame,Matrix.one_apply,mul_ite,neg_ite, apply_ite Complex.re,
      apply_ite Complex.im,Complex.mul_re,Complex.mul_im]
  rw [Frozen.gram_frame,he,conjTranspose_smul,star_trivial,conjTranspose_one,smul_mul_assoc,
    one_mul,smul_smul,splitRoot,Real.mul_self_sqrt (by norm_num)]

variable (n) in
theorem splitFrame_window :
    (Frozen.gram (splitFrame n)).PosDef ∧
    (Frozen.gram (splitFrame n)).map Complex.ofReal ∈ Frozen.window Iₙ (1/2) := by
  rw [splitFrame_gram]
  refine ⟨Matrix.PosDef.one.smul (by norm_num),?_⟩
  have he : ((1/2:ℝ) • (1 : Matrix Iₙ Iₙ ℝ)).map Complex.ofReal =
      (1/2:ℝ) • (1 : Matrix Iₙ Iₙ ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h,Complex.real_smul]
  rw [he]
  exact ⟨le_rfl,smul_le_smul_of_nonneg_right (by norm_num) Matrix.PosDef.one.posSemidef.nonneg⟩

/-- Ordinary complex coordinates on the real covering space. -/
def torusVector (X : Cover n) : Fin n → ℂ := fun i => complexFrame torusDx torusDy i X

theorem torusVector_apply (X : Cover n) (i : Fin n) :
    torusVector X i = (⟨(X i).1,(X i).2⟩ : ℂ) := by
  change ((X i).1:ℂ)+((X i).2:ℂ)*Complex.I = _
  apply Complex.ext <;> simp

theorem torusVector_J (X : Cover n) :
    torusVector (complexJ n X) = Complex.I • torusVector X := by
  funext i
  rw [Pi.smul_apply,torusVector_apply,torusVector_apply,complexJ_apply,smul_eq_mul]
  apply Complex.ext <;> simp

theorem splitFrame_vector (X : Cover n) :
    (fun i => ((splitFrame n *ᵥ torusVector X) i).re) =
      fun i => splitRoot * ((splitCoordinates n).symm X) i := by
  funext i
  cases i <;> simp [mulVec,dotProduct,splitFrame,ite_mul,torusVector_apply,splitCoordinates,
    Complex.mul_re,Complex.mul_im]

end MAKH.Flat
