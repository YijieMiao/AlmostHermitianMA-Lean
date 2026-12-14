module

public import MAKH.TwoPointAH

@[expose] public section
noncomputable section
open MAKH.Intrinsic MAKH.AH MAKH.Chart Module Matrix
open scoped ComplexOrder RealInnerProductSpace
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

structure Frame (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  scale : E ≃L[ℝ] E
  basis : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E
  Γ : E →L[ℝ] E →L[ℝ] E

namespace Frame
local notation "V" => EuclideanSpace ℂ (Fin n)

def unitary (e : Frame n E) (j : E →L[ℝ] E) (w : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (∀ X Y, w (e.scale X) (j (e.scale Y)) = ⟪X,Y⟫) ∧
    (∀ i, e.basis (.inr i) = frameJ e.scale j (e.basis (.inl i))) ∧
    (∀ X Y, e.Γ X Y = e.Γ Y X)

def encode (e : Frame n E) : E ≃ (Fin n → ℂ) :=
  Equiv.ofBijective (coordinates e.basis)
    ⟨coordinates_injective e.basis,coordinates_surjective e.basis⟩

def vec (e : Frame n E) (X : V) : E := e.scale (e.encode.symm X.ofLp)

theorem encode_vec (e : Frame n E) (X : V) :
    coordinates e.basis (e.encode.symm X.ofLp) = X.ofLp :=
  e.encode.apply_symm_apply _

theorem vec_zero (e : Frame n E) : e.vec 0 = 0 := by
  have hh : e.encode.symm (0:V).ofLp = 0 := by
    apply coordinates_injective e.basis
    rw [encode_vec,coordinates_zero]; rfl
  rw [vec,hh,map_zero]

theorem vec_neg (e : Frame n E) (X : V) : e.vec (-X) = -e.vec X := by
  unfold vec
  rw [← map_neg]
  apply congrArg
  apply coordinates_injective e.basis
  rw [encode_vec]
  have eq : ∀ z, coordinates e.basis (-z) = -coordinates e.basis z := by
    intro z
    funext i
    apply Complex.ext <;> simp [coordinates]
  rw [eq,encode_vec]; rfl

variable {e : Frame n E} {j : E →L[ℝ] E} {w : E →L[ℝ] E →L[ℝ] ℝ}

theorem vec_J (hj : ∀ z, j (j z) = -z) (hw : ∀ X Y, w X Y = -w Y X)
    (he : e.unitary j w) (X : V) : e.vec (J X) = j (e.vec X) := by
  have ho := frameJ_orthogonal j hj w hw e.scale he.1
  have eq (z : E) : coordinates e.basis (frameJ e.scale j z) =
      Complex.I • coordinates e.basis z := by
    funext i
    apply Complex.ext
    · simp only [coordinates,dx,dy,Pi.smul_apply,smul_eq_mul,Complex.mul_re,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,dual_inner,he.2.1]
      rw [inner_J_skew _ (frameJ_sq j hj e.scale) ho,neg_neg]
    · simp only [coordinates,dx,dy,Pi.smul_apply,smul_eq_mul,Complex.mul_im,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,dual_inner,he.2.1,
        inner_J_J _ ho]
  unfold vec
  rw [← frameJ_apply]
  apply congrArg
  apply coordinates_injective e.basis
  rw [eq,encode_vec,encode_vec]
  rfl

theorem vec_norm (hj : ∀ z, j (j z) = -z) (hw : ∀ X Y, w X Y = -w Y X)
    (ht : ∀ X Y, w (j X) (j Y) = w X Y) (he : e.unitary j w) (X : V) :
    w (e.vec X) (j (e.vec X)) = ‖X‖^2 := by
  have ho := frameJ_orthogonal j hj w hw e.scale he.1
  have hI : frameMatrix j w e.scale e.basis = 1 := by
    rw [frameMatrix,pull_metric j w ht e.scale he.1,fundamental_matrix _ ho _ he.2.1]
  have h := frameMatrix_eval j hj w ht e.scale e.basis he.2.1
    (e.encode.symm X.ofLp) (e.encode.symm X.ofLp)
  rw [encode_vec,hI,one_mulVec] at h
  have h' : (star X.ofLp ⬝ᵥ X.ofLp).re = w (e.vec X) (j (e.vec X)) := congrArg Complex.re h
  rw [← h']
  rw [dotProduct_comm]
  have hh := inner_self_eq_norm_sq (𝕜:=ℂ) X
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  exact hh

end Frame
end MAKH.TwoPoint


