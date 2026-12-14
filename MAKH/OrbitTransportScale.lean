module

public import MAKH.OrbitTransportBasis

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace MAKH.Orbit
open MAKH.Intrinsic MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 1400000

variable [FiniteDimensional ℝ E] (f : E ≃ₗ[ℝ] (Fin n → ℂ))
    {j : E →L[ℝ] E} (ξ : E →L[ℝ] ℝ) {p : ℝ}

/-- The correction matrix depends real-linearly on the displacements, before integration. -/
def matrixScale (j : E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) (p : ℝ) :
    E →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => Matrix.of fun i k =>
      f (Transport.V j ξ p v (f.symm (Pi.single k 1))) i
    map_add' := by
      intro a b
      ext i k
      simp [map_add]
    map_smul' := by
      intro a b
      ext i k
      simp [map_smul] }

theorem matrixScale_mulVec (hj : ∀ X, j (j X) = -X)
    (hI : ∀ X, f (j X) = Complex.I • f X) (v X : E) :
    matrixScale f j ξ p v *ᵥ f X = f (Transport.V j ξ p v X) := by
  let g := f.toLinearMap.comp ((Transport.V j ξ p v).toLinearMap.comp f.symm.toLinearMap)
  have hg (u) : g (Complex.I • u) = Complex.I • g u := by
    have hu : f.symm (Complex.I • u) = j (f.symm u) := by
      apply f.injective
      rw [f.apply_symm_apply,hI,f.apply_symm_apply]
    change f (Transport.V j ξ p v (f.symm (Complex.I • u))) =
      Complex.I • f (Transport.V j ξ p v (f.symm u))
    rw [hu,← Transport.V_complex hj,hI]
  have he (c : ℂ) (u : Fin n → ℂ) : c • u = c.re • u + c.im • (Complex.I • u) := by
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.real_smul]
    rw [← mul_assoc,← add_mul,Complex.re_add_im]
  let G : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro c u
        change g (c • u) = c • g u
        rw [he,map_add,map_smul,map_smul,hg,← he] }
  have eq : matrixScale f j ξ p v = LinearMap.toMatrix' G := by
    ext i k; rfl
  rw [eq,LinearMap.toMatrix'_mulVec]
  change f (Transport.V j ξ p v (f.symm (f X))) = _
  rw [f.symm_apply_apply]

theorem matrixScale_norm (hj : ∀ X, j (j X) = -X) (ho : ∀ X, ‖j X‖ = ‖X‖)
    (hI : ∀ X, f (j X) = Complex.I • f X)
    (hN : ∀ X, Paired.matVal 1 (f X) = ‖X‖^2) (hp : 1 ≤ p) (v : E) :
    ‖matrixScale f j ξ p v‖ ≤ 2 * ‖ξ‖ * ‖v‖ := by
  have hu (X : E) : ‖(WithLp.toLp 2 (f X) : EuclideanSpace ℂ (Fin n))‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hN,Paired.matVal,one_mulVec,dotProduct_comm]
    have hh := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 (f X) : EuclideanSpace ℂ (Fin n))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
    exact hh.symm
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  obtain ⟨X,hX⟩ := f.surjective z.ofLp
  have he : z = WithLp.toLp 2 (f X) := by rw [hX]
  rw [he,Matrix.toEuclideanCLM_toLp,matrixScale_mulVec f ξ hj hI,hu,hu]
  refine (Transport.V_bound ho ξ hp _ _).trans ?_
  have h₁ := ξ.le_opNorm X
  have h₂ := ξ.le_opNorm (j X)
  rw [ho] at h₂
  rw [Real.norm_eq_abs] at h₁ h₂
  exact (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (norm_nonneg v)).trans_eq (by ring)

theorem matrixScale_quadratic (hj : ∀ X, j (j X) = -X)
    (hI : ∀ X, f (j X) = Complex.I • f X) (v X : E) (A : Matrix (Fin n) (Fin n) ℂ) :
    Paired.matVal (star (1+matrixScale f j ξ p v)*A*(1+matrixScale f j ξ p v)) (f X) =
      Paired.matVal A (f (X+Transport.V j ξ p v X)) := by
  rw [Paired.matVal,Paired.matVal,Matrix.star_eq_conjTranspose,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,matrixScale_mulVec f ξ hj hI,map_add]

end MAKH.Orbit


