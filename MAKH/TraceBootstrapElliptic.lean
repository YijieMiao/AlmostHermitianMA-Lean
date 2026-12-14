module

public import MAKH.TraceBootstrapResidual
public import MAKH.LogLine

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal RealInnerProductSpace
namespace MAKH.TraceBootstrap
open MAKH.Frozen MAKH.Boot

variable {V : Type} {d ι : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2000000

private theorem directional {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → ℝ} {x v : Y} (hf : ContDiffAt ℝ ∞ F x)
    {m : ℝ} (h : HasDerivAt (fun t : ℝ ↦ F (x+t • v)) m 0) :
    D F x v = m := by
  have ht : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (by simp)).unique h

/-- Strict positivity on every nonzero real rank-one quadratic form,
computed by differentiating the determinant along the corresponding line. -/
theorem residual_elliptic (e : OrthonormalBasis d ℝ V)
    {G : V → Matrix ι ι ℂ} {L : V → (V →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℂ}
    {W : V → Matrix d ι ℂ} {f : V → ℝ} {q : Data V V}
    (hs : ContDiffAt ℝ ∞ (residual e G L W f) q)
    (ha : (G q.1 + L q.1 q.2.1 + project (W q.1) (evalHessian e q.2.2)).PosDef)
    {η : ℝ} (hη : 0 < η) (hw : (gram (W q.1)).map Complex.ofReal ∈ window d η) :
    Elliptic (residual e G L W f) q := by
  intro v hv
  let R := (innerSL ℝ v).smulRight (innerSL ℝ v)
  let N := evalHessian e R
  let A := G q.1 + L q.1 q.2.1 + project (W q.1) (evalHessian e q.2.2)
  let B := project (W q.1) N
  have hN : N = vecMulVec (e.repr v).ofLp (e.repr v).ofLp := by
    ext i j
    change inner ℝ v (e i) * inner ℝ v (e j) = e.repr v i * e.repr v j
    rw [e.repr_apply_apply,e.repr_apply_apply,real_inner_comm v,real_inner_comm v]
  have hn : N.PosSemidef := by
    rw [hN]
    simpa using posSemidef_vecMulVec_self_star (e.repr v).ofLp
  have ht : N.trace = ‖v‖^2 := by
    have aux (ξ : EuclideanSpace ℝ d) : (vecMulVec ξ.ofLp ξ.ofLp).trace = ‖ξ‖^2 := by
      simp [trace_vecMulVec,dotProduct,EuclideanSpace.norm_sq_eq,sq_abs,← sq]
    rw [hN,aux,e.repr.norm_map]
  have ht' : 0 < B.trace.re := by
    have h := (project_trace_bounds hw hn).1
    rw [ht] at h
    exact lt_of_lt_of_le (by positivity) h
  have hB : B.PosSemidef := project_nonneg _ hn
  have hdet : 0 < A.det.re := (RCLike.pos_iff.mp ha.det_pos).1
  obtain ⟨κ,hκ,_,hwin⟩ := uniform_ellipticity (ι:=ι) hdet
    (show 0 < max 1 A.trace.re from lt_max_of_lt_left zero_lt_one)
  have hwA : A ∈ window ι κ := hwin _ ha le_rfl (le_max_right _ _)
  have hpos : 0 < (A⁻¹ * B).trace.re := (mul_pos hκ ht').trans_le (slope_bounds hκ hwA hB).1
  have hline (t : ℝ) :
      residual e G L W f (q + t • ((0,0,R) : Data V V)) =
      Real.log (A + t • B).det.re - f q.1 := by
    simp only [residual,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_zero,add_zero,map_add,map_smul,A,B,N,add_assoc]
  have hl : HasDerivAt (fun t : ℝ ↦ residual e G L W f (q+t • ((0,0,R) : Data V V)))
      (A⁻¹ * B).trace.re 0 := by
    simp_rw [hline]
    exact (log_line_deriv ha hB.isHermitian).sub_const (f q.1)
  exact (directional hs hl).symm ▸ hpos

end MAKH.TraceBootstrap
