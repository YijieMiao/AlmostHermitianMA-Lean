module

public import MAKH.PairedMatrix
public import MAKH.IntrinsicDensity

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace MAKH.Orbit
open MAKH.Intrinsic MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1400000

/-- Complex coordinates of the adapted real frame as a real linear equivalence. -/
def coordEquiv (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    E ≃ₗ[ℝ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective
    (show E →ₗ[ℝ] (Fin n → ℂ) from {
      toFun := coordinates b
      map_add' := by
        intro X Y
        funext i
        apply Complex.ext <;> simp [coordinates]
      map_smul' := by
        intro a X
        funext i
        apply Complex.ext <;> simp [coordinates] })
    ⟨coordinates_injective b,coordinates_surjective b⟩

theorem coord_equiv_apply (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (X : E) :
    coordEquiv b X = coordinates b X := rfl

/-- The sign of the imaginary coordinate fixes both the J action and the
normalization of the Hermitian matrix representing the metric. -/
theorem coord_units (J : E →L[ℝ] E) (hj : ∀ X, J (J X) = -X)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) :
    (∀ X, coordEquiv b (J X) = Complex.I • coordEquiv b X) ∧
    ∀ X, Paired.matVal 1 (coordEquiv b X) = ‖X‖^2 := by
  constructor
  · intro X
    funext i
    apply Complex.ext
    · simp only [coord_equiv_apply,coordinates,dx,dy,Pi.smul_apply,smul_eq_mul,Complex.mul_re,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,dual_inner,hb]
      rw [inner_J_skew J hj ho,neg_neg]
    · simp only [coord_equiv_apply,coordinates,dx,dy,Pi.smul_apply,smul_eq_mul,Complex.mul_im,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,dual_inner,hb,
        inner_J_J J ho]
  · intro X
    have he := formMatrix_eval J hj (fundamental J) (fundamental_J J ho) b hb X X
    rw [fundamental_matrix J ho b hb,fundamental_metric J ho,real_inner_self_eq_norm_sq] at he
    exact congrArg Complex.re he

/-- Construct the common basis in the model space once, before
transporting it down any of the radial geodesics. -/
theorem fixed_basis {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (hd : finrank ℝ E = 2*n) (he : finrank ℝ D = finrank ℝ E)
    (J : D →L[ℝ] D) (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖) :
    ∃ (S : E ≃ₗᵢ[ℝ] D) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
      (f : D ≃ₗ[ℝ] (Fin n → ℂ)),
      (∀ i, S (b (.inr i)) = J (S (b (.inl i)))) ∧
      (∀ X, f (S X) = coordinates b X) ∧
      (∀ X, f (J X) = Complex.I • f X) ∧
      ∀ X, Paired.matVal 1 (f X) = ‖X‖^2 := by
  let S : E ≃ₗᵢ[ℝ] D := (stdOrthonormalBasis ℝ E).repr.trans
    (((stdOrthonormalBasis ℝ D).reindex (finCongr he)).repr.symm)
  let J' := S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (J.comp S.toContinuousLinearEquiv.toContinuousLinearMap)
  have hS (X) : S (J' X) = J (S X) := S.apply_symm_apply _
  have hJ' (X) : J' (J' X) = -X := by
    apply S.injective
    rw [hS,hS,hj,map_neg]
  have ho' (X) : ‖J' X‖ = ‖X‖ := by rw [← S.norm_map (J' X),hS,ho,S.norm_map]
  obtain ⟨b,hb⟩ := exists_adapted J' hJ' ho' hd
  obtain ⟨hI,hN⟩ := coord_units J' hJ' ho' b hb
  refine ⟨S,b,S.symm.toLinearEquiv.trans (coordEquiv b),fun i => by rw [hb,hS],?_,?_,?_⟩
  · intro X
    change coordEquiv b (S.symm (S X)) = _
    rw [S.symm_apply_apply,coord_equiv_apply]
  · intro X
    change coordEquiv b (S.symm (J X)) = Complex.I • coordEquiv b (S.symm X)
    rw [← hI]
    exact congrArg _ (by apply S.injective;rw [hS,S.apply_symm_apply,S.apply_symm_apply])
  · intro X
    change Paired.matVal _ (coordEquiv b (S.symm X)) = _
    rw [hN,S.symm.norm_map]

end MAKH.Orbit

