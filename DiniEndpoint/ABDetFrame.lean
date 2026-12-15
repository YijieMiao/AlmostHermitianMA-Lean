module

public import DiniEndpoint.ABDetGauge
public import DiniEndpoint.ABRescaleChart
public import MAKH.FrameSmooth

/-! A local unitary frame diagonalizing the solution at a prescribed point.
The smooth part of the frame depends only on the background. -/

@[expose] public section
noncomputable section
open Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff ComplexConjugate
namespace MAKH.AB
open MAKH.Frozen MAKH.ABSharp MAKH.Strong

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def rotate (j : E →L[ℝ] E) (v : Fin n → E) (C : Mat) (k : Fin n) : E :=
  ∑ i, ((C i k).re • v i + (C i k).im • j (v i))

theorem rotate_entries {j : E →L[ℝ] E} {A : Tensor E}
    (hj : ∀ X, j (j X) = -X) (ht : ∀ X Y, A (j X) (j Y) = A X Y) (v : Fin n → E) (C : Mat) :
    entries j A (rotate j v C) = star C * entries j A v * C := by
  have h (X Y : E) : A (j X) Y = -A X (j Y) := by
    have h' := ht X (j Y)
    rw [hj, map_neg] at h'
    exact neg_eq_iff_eq_neg.mp h'
  ext i k
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.mul_sum,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,entries, Matrix.of_apply,rotate,map_sum,_root_.sum_apply]
  apply Complex.ext
  · simp only [Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,hj,map_neg,
      smul_eq_mul,ht,h,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  · simp only [Complex.im_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul,ht,h,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring

private def select (i j : Fin n) : Mat →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem rotate_smooth {J : E → E →L[ℝ] E} {C : E → Mat} {x : E}
    (hJ : ContDiffAt ℝ ∞ J x) (hC : ContDiffAt ℝ ∞ C x) (v : Fin n → E) (k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => rotate (J y) v (C y) k) x := by
  refine ContDiffAt.sum fun i _ => ?_
  have h := (select i k).contDiff.contDiffAt.comp x hC
  exact ((Complex.reCLM.contDiff.contDiffAt.comp x h).smul contDiffAt_const).add
    ((Complex.imCLM.contDiff.contDiffAt.comp x h).smul (hJ.clm_apply contDiffAt_const))

theorem field_smooth {J : E → E →L[ℝ] E} {v : E → Fin n → E}
    {A : E → Tensor E} {x : E}
    (hJ : ContDiffAt ℝ ∞ J x) (hA : ContDiffAt ℝ ∞ A x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun y => v y i) x) :
    ContDiffAt ℝ ∞ (fun y => entries (J y) (A y) (v y)) x := by
  apply smooth_array
  intro i k
  exact smooth_complex ((hA.clm_apply (hv i)).clm_apply (hJ.clm_apply (hv k)))
    ((hA.clm_apply (hv i)).clm_apply (hv k))

theorem local_unitary {J : E → E →L[ℝ] E} {B : E → Tensor E} {x : E}
    (hJ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ J y) (hB : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y)
    (hs : ∀ᶠ y in 𝓝 x, (∀ X, J y (J y X) = -X) ∧
      (∀ X Y, B y X Y = -B y Y X) ∧ (∀ X Y, B y (J y X) (J y Y) = B y X Y))
    (v : Fin n → E) (hv : entries (J x) (B x) v = 1) :
    ∃ V : E → Fin n → E, (∀ i, ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ (fun y => V y i) t) ∧
      (∀ᶠ y in 𝓝 x, entries (J y) (B y) (V y) = 1) := by
  let P := fun y => entries (J y) (B y) v
  have hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y := by
    filter_upwards [hJ,hB] with y hj hb
    exact smooth_array (smooth_entry hj hb v)
  obtain ⟨W,hw,_,he⟩ := local_orthonormalizer (Fin n)
  have hP : P x = 1 := hv
  have ht : Tendsto P (𝓝 x) (𝓝 1) := hP ▸ hp.self_of_nhds.continuousAt.tendsto
  refine ⟨fun y => rotate (J y) v (W (P y)),?_,?_⟩
  · intro i
    filter_upwards [hJ,hp,ht.eventually (hw.eventually (by simp))] with y hj hp' hw'
    exact rotate_smooth hj ((hw'.of_le (by simp)).comp y hp') v i
  filter_upwards [hs,ht.eventually he] with y hy hy'
  rw [rotate_entries hy.1 hy.2.2]
  exact (hy' (entries_hermitian hy.1 hy.2.1 hy.2.2 v)).2

theorem rotate_unitary {J : E → E →L[ℝ] E} {B : E → Tensor E}
    {V : E → Fin n → E} {x : E}
    (hJ : ContDiffAt ℝ ∞ J x)
    (hs : ∀ᶠ y in 𝓝 x, (∀ X, J y (J y X) = -X) ∧
      (∀ X Y, B y (J y X) (J y Y) = B y X Y))
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun y => V y i) x)
    (hu : ∀ᶠ y in 𝓝 x, entries (J y) (B y) (V y) = 1)
    (C : unitary Mat) :
    (∀ i, ContDiffAt ℝ ∞ (fun y => rotate (J y) (V y) C i) x) ∧
    ∀ᶠ y in 𝓝 x, entries (J y) (B y) (rotate (J y) (V y) C) = 1 := by
  constructor
  · intro k
    exact ContDiffAt.sum fun i _ => (contDiffAt_const.smul (hv i)).add
      (contDiffAt_const.smul (hJ.clm_apply (hv i)))
  · filter_upwards [hs,hu] with y hy hy'
    rw [rotate_entries hy.1 hy.2,hy',mul_one]
    exact C.property.1

end MAKH.AB
