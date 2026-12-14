module
public import MAKH.FrameLocal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section
open Matrix Set Filter Topology MAKH.Intrinsic MAKH.Strong
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] {n : ℕ} {x : V} {J : V → V →L[ℝ] V}
  {B : V → Tensor V}

theorem smooth_complex {f g : V → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => (⟨f y,g y⟩ : ℂ)) x := by
  convert (Complex.ofRealCLM.contDiff.contDiffAt.comp x hf).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hg).mul (contDiffAt_const (c:=Complex.I))) using 1
  funext y
  exact (Complex.re_add_im (⟨f y,g y⟩:ℂ)).symm

theorem smooth_array {k : Type*} [Fintype k] [DecidableEq k] {A : V → Matrix d k ℂ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) : ContDiffAt ℝ ∞ A x := by
  have he : A = fun y => ∑ i, ∑ j, (A y i j) • (Matrix.single i j (1:ℂ)) := by
    funext y
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [he]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const

theorem smooth_column (e : OrthonormalBasis d ℝ V) (hJ : ContDiffAt ℝ ∞ J x)
    (v : Fin n → V) : ContDiffAt ℝ ∞ (fun z => columns e (J z) v) x := by
  apply smooth_array
  intro i k
  apply smooth_complex contDiffAt_const
  exact ((EuclideanSpace.proj i).contDiff.contDiffAt.comp x
    (e.repr.contDiff.contDiffAt.comp x (hJ.clm_apply contDiffAt_const))).neg

theorem smooth_entry (hJ : ContDiffAt ℝ ∞ J x) (hb : ContDiffAt ℝ ∞ B x)
    (v : Fin n → V) (i k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => entries (J z) (B z) v i k) x :=
  smooth_complex ((hb.clm_apply contDiffAt_const).clm_apply (hJ.clm_apply contDiffAt_const))
    ((hb.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem smooth_log_density (hJ : ContDiffAt ℝ ∞ J x) (hb : ContDiffAt ℝ ∞ B x)
    (v : Fin n → V) (hne : (entries (J x) (B x) v).det.re ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => Real.log (entries (J z) (B z) v).det.re) x := by
  have ha : ContDiffAt ℝ ∞ (fun z => (entries (J z) (B z) v).det) x := by
    have hprod (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
        ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, entries (J z) (B z) v (σ i) i) x := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffAt_const (𝕜:=ℝ) (n:=∞) (x:=x) (c:=(1:ℂ)))
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (smooth_entry hJ hb v (σ i) i).mul ih
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
      (hprod σ _)
  exact ContDiffAt.log (Complex.reCLM.contDiff.contDiffAt.comp x ha) hne

theorem smooth_direction (hJ : ContDiffAt ℝ ∞ J x) {X Y : V → V}
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (fun z => direction (J z) (fderiv ℝ J z) (X z) (Y z)) x := by
  have hB : ContDiffAt ℝ ∞ (fderiv ℝ J) x := hJ.fderiv_right (by simp)
  exact contDiffAt_const.smul ((((hB.clm_apply hY).clm_apply hX).sub
    ((hB.clm_apply hX).clm_apply hY)).add
    (((hB.clm_apply (hJ.clm_apply hY)).clm_apply (hJ.clm_apply hX)).sub
    ((hB.clm_apply (hJ.clm_apply hX)).clm_apply (hJ.clm_apply hY))))

variable [FiniteDimensional ℝ V]

theorem smooth_drift {U : Set V} (ho : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (v : Fin n → V) :
    ContDiffOn ℝ ∞ (fun z => driftMatrix (J z) (fderiv ℝ J z) v) U := by
  rw [contDiffOn_clm_apply]
  intro g
  apply ho.contDiffOn_iff.mpr
  intro z hz
  have hj := ho.contDiffOn_iff.mp hJ hz
  apply smooth_array
  intro i k
  exact smooth_complex
    (g.contDiff.contDiffAt.comp z (smooth_direction hj contDiffAt_const
      (hj.clm_apply contDiffAt_const)))
    (g.contDiff.contDiffAt.comp z (smooth_direction hj contDiffAt_const contDiffAt_const))

end MAKH.Frozen
