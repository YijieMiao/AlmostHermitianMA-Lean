module

public import MAKH.TraceWindowChange
public import MAKH.AscoliApprox

@[expose] public section
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH MAKH.CTW MAKH.TwoPoint Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section
namespace MAKH.Frozen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}


omit [FiniteDimensional ℝ V] in
/-- Evaluate a matrix inequality on the coordinates of an arbitrary
real vector, using the very same metric frame on both sides. -/
theorem bounds_in_frame (j : V →L[ℝ] V) (hj : ∀ X, j (j X) = -X)
    (A B : Tensor V) (hta : ∀ X Y, A (j X) (j Y) = A X Y)
    (htb : ∀ X Y, B (j X) (j Y) = B X Y)
    (U : V ≃L[ℝ] V) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (he : ∀ i, e (.inr i) = frameJ U j (e (.inl i)))
    {κ : ℝ} (hunit : frameMatrix j B U e = 1)
    (hlo : κ • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ frameMatrix j A U e)
    (hhi : frameMatrix j A U e ≤ κ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) (X : V) :
    κ*B X (j X) ≤ A X (j X) ∧ A X (j X) ≤ κ⁻¹ * B X (j X) := by
  have ha := frameMatrix_eval j hj A hta U e he (U.symm X) (U.symm X)
  have hb := frameMatrix_eval j hj B htb U e he (U.symm X) (U.symm X)
  rw [U.apply_symm_apply] at ha hb
  rw [hunit,one_mulVec] at hb
  have hl := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg
    (coordinates e (U.symm X)))).1
  have hh := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg
    (coordinates e (U.symm X)))).1
  rw [sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,one_mulVec,dotProduct_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,ha,hb,sub_nonneg] at hl hh
  exact ⟨hl,hh⟩

end MAKH.Frozen
