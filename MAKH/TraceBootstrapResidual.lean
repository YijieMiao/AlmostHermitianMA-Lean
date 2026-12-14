module

public import MAKH.CTWRealPDE
public import MAKH.TraceBootstrapPower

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

private def lookup (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

def evalHessian (e : OrthonormalBasis d ℝ V) :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] Matrix d d ℝ :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=V →L[ℝ] V →L[ℝ] ℝ) (F':=Matrix d d ℝ)
    { toFun := fun (H : V →L[ℝ] V →L[ℝ] ℝ) ↦ Matrix.of fun i j ↦ H (e i) (e j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The chart equation as a smooth function of independent variables for
position, gradient and Hessian near a solution jet. -/
def residual (e : OrthonormalBasis d ℝ V)
    (D : V → Matrix ι ι ℂ) (L : V → (V →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℂ)
    (W : V → Matrix d ι ℂ) (f : V → ℝ) (q : Data V V) : ℝ :=
  Real.log (D q.1 + L q.1 q.2.1 + project (W q.1) (evalHessian e q.2.2)).det.re - f q.1

private theorem smooth_ld {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Y → Matrix ι ι ℂ} {y : Y} (ha : ContDiffAt ℝ ∞ A y)
    (hne : (A y).det.re ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ Real.log (A z).det.re) y := by
  have hd : ContDiffAt ℝ ∞ (fun z ↦ (A z).det) y := by
    have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
        ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, A z (σ i) i) y := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffAt_const (𝕜:=ℝ) (n:=∞) (x:=y) (c:=(1:ℂ)))
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((lookup (σ i) i).contDiff.contDiffAt.comp y ha).mul ih
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hprod σ _)
  exact ContDiffAt.log (Complex.reCLM.contDiff.contDiffAt.comp y hd) hne

private def adjointEntries : Matrix d ι ℂ →L[ℝ] Matrix ι d ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᴴ
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by simp }

private def mulMatrices {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] :
    Matrix m n ℂ →L[ℝ] Matrix n k ℂ →L[ℝ] Matrix m k ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := fun B C ↦ Matrix.mul_add A B C
          map_smul' := fun r B ↦ Matrix.mul_smul A r B }
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun C ↦ Matrix.add_mul A B C
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun C ↦ Matrix.smul_mul r A C }

private theorem clmSmooth {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) : ContDiff ℝ ∞ L := L.contDiff

theorem residual_smooth (e : OrthonormalBasis d ℝ V)
    {D : V → Matrix ι ι ℂ} {L : V → (V →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℂ}
    {W : V → Matrix d ι ℂ} {f : V → ℝ} {q : Data V V}
    (hD : ContDiffAt ℝ ∞ D q.1) (hL : ContDiffAt ℝ ∞ L q.1)
    (hW : ContDiffAt ℝ ∞ W q.1) (hf : ContDiffAt ℝ ∞ f q.1)
    (ha : (D q.1 + L q.1 q.2.1 + project (W q.1) (evalHessian e q.2.2)).PosDef) :
    ContDiffAt ℝ ∞ (residual e D L W f) q := by
  have h₀ : ContDiffAt ℝ ∞ (fun z : Data V V ↦ W z.1) q := hW.comp q contDiffAt_fst
  have hclm := clmSmooth (A:=V →L[ℝ] V →L[ℝ] ℝ) (B:=Matrix d d ℝ) (evalHessian e)
  have hs : ContDiffAt ℝ ∞ (fun z : Data V V ↦ z.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
  have hn := hclm.contDiffAt.comp q hs
  have h₁ := (complexify d).contDiff.contDiffAt.comp q hn
  have h₂ : ContDiffAt ℝ ∞ (fun z : Data V V ↦ project (W z.1) (evalHessian e z.2.2)) q := by
    have h₃ := adjointEntries.contDiff.contDiffAt.comp q h₀
    have h₄ := (mulMatrices.contDiff.contDiffAt.comp q h₃).clm_apply h₁
    have h₅ := ((mulMatrices (m:=ι) (n:=d) (k:=ι)).contDiff.contDiffAt.comp q h₄).clm_apply h₀
    have h₆ := (contDiffAt_const (c:=(1/2:ℝ))).smul h₅
    exact h₆
  have hA : ContDiffAt ℝ ∞ (fun z : Data V V ↦ D z.1 + L z.1 z.2.1 +
      project (W z.1) (evalHessian e z.2.2)) q :=
    ((hD.comp q contDiffAt_fst).add
      ((hL.comp q contDiffAt_fst).clm_apply (contDiffAt_fst.comp q contDiffAt_snd))).add h₂
  exact (smooth_ld hA (RCLike.pos_iff.mp ha.det_pos).1.ne').sub (hf.comp q contDiffAt_fst)

end MAKH.TraceBootstrap
