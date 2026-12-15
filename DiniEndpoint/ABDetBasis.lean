module
public import DiniEndpoint.ABDetResolvent
public import MAKH.IntrinsicLaplace
public import MAKH.CTWChangeMetric

/-! Unitary coordinates of the real top direction and the projected Hessian. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic MAKH.Frozen MAKH.ABSharp

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x

omit [FiniteDimensional ℝ E] in
theorem chart_center (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) (X Y : Tx) :
    atCenter ωg x X Y = ωg x X Y := by
  have h := (CTW.center_compatible hg x X (J x Y)).trans (hg x X (J x Y)).symm
  erw [Orbit.complex_at_centre,hJ.2,map_neg,map_neg] at h
  exact neg_injective h

omit [FiniteDimensional ℝ E] in
theorem chart_potential (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) (u : M → ℝ)
    (X Y : Tx) :
    chartForm J ωg x u (chartAt E x x) X Y = (ωg x + tangentComplexHessian J u x) X Y := by
  unfold chartForm tangentComplexHessian
  erw [Strong.localForm_apply]
  exact congrArg₂ (· + ·) (chart_center hJ hg X Y) (CTW.direction_apply _ _ _ _ _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem J_norm (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) (X : Tx) :
    ‖J x X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hJ.2,map_neg,
    hw.2.1,neg_neg]

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)
def col (P : DiagonalGauge n J ωg u F x) (i : Fin n) : Tx := P.V (chartAt E x x) i

theorem adapted (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ Tx,
      (∀ i, b (.inl i) = P.col i) ∧ ∀ i, b (.inr i) = J x (b (.inl i)) := by
  have he (i k : Fin n) : hermitian (J x) (P.col i) (P.col k) = if i = k then 1 else 0 := by
    have hv := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i k) P.norm.self_of_nhds
    simp only [entries,of_apply,Matrix.one_apply] at hv
    refine Eq.trans ?_ hv
    apply Complex.ext
    · exact (CTW.center_compatible hg x (P.col i) (P.col k)).symm
    · change ⟪J x (P.col i),P.col k⟫ = atCenter ωg x (P.col i) (P.col k)
      rw [← hg,hw.2.2.1,chart_center hJ hg]
  have ho := real_orthonormal_of_unitary (J x) (J_norm hJ hw hg) he
  have hcard : Fintype.card (Fin n ⊕ Fin n) = finrank ℝ Tx := by
    have hd' : finrank ℝ Tx = 2*n := hd
    simp [hd',two_mul]
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨OrthonormalBasis.mk ho hsp.ge,fun i => ?_,fun i => ?_⟩
  all_goals rw [OrthonormalBasis.coe_mk]; rfl

omit [FiniteDimensional ℝ E] in
theorem tangent_diagonal (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ Tx} (hb : ∀ i, b (.inl i) = P.col i) :
    formMatrix (J x) (ωg x + tangentComplexHessian J u x) b =
      Matrix.diagonal (fun i => (P.g i : ℂ)) := by
  rw [← P.diag]
  ext i k
  simp only [formMatrix,Matrix.of_apply,formPair,hb,unitaryField,entries]
  apply Complex.ext
  · exact (chart_potential hJ hg u (P.col i) (J x (P.col k))).symm.trans
      (congrArg (chartForm J ωg x u (chartAt E x x) (P.col i)) (Orbit.complex_at_centre J x (P.col k)).symm)
  · exact (chart_potential hJ hg u (P.col i) (P.col k)).symm



variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

theorem coefficient (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ Tx} (hb : ∀ i, b (.inl i) = P.col i)
    (hb' : ∀ i, b (.inr i) = J x (b (.inl i))) (V : Tx) :
    ∑ j, P.g j * ‖coordinates b V j‖^2 =
      ‖V‖^2 + (TauCeti.Manifold.hessian I₀ u x V V +
        TauCeti.Manifold.hessian I₀ u x (J x V) (J x V) +
        mvfderiv I₀ u x (TwoPoint.raw J x V V))/2 := by
  let A := ωg x + tangentComplexHessian J u x
  have ht (X Y : Tx) : A (J x X) (J x Y) = A X Y := by
    simp only [A,_root_.add_apply,hw.2.2.1,tangentComplexHessian_type hJ]
  have he := formMatrix_eval _ (hJ.2 x) A ht b hb' V V
  unfold A at he
  rw [P.tangent_diagonal hJ hg hb] at he
  have h := congrArg Complex.re he
  simp only [dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,Complex.re_sum,
    _root_.add_apply,hg,real_inner_self_eq_norm_sq,real_projection_at hJ (hu x)] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end DiagonalGauge
end MAKH.AB
