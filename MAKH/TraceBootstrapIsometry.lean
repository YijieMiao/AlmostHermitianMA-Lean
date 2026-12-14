module

public import MAKH.CTWRealPDE
public import MAKH.ViscIsometryBase

@[expose] public section

noncomputable section
open Metric Set Filter Topology ContinuousLinearMap
open scoped ContDiff NNReal RealInnerProductSpace
namespace MAKH.TraceBootstrap
open MAKH.Boot

variable {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

def slotMap {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : V →L[ℝ] W) (B : Y →L[ℝ] Z) :
    (W →L[ℝ] Y) →L[ℝ] (V →L[ℝ] Z) :=
  (compL ℝ V Y Z B).comp ((compL ℝ V W Y).flip A)

/-- Pull the gradient and the two slots of the Hessian back to the
original space, keeping the position argument fixed. -/
def changeState (T : W ≃ₗᵢ[ℝ] V) : Data W V →L[ℝ] Data V V :=
  let A := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let M := (compL ℝ V W ℝ).flip A
  let B := slotMap (Y:=W →L[ℝ] ℝ) (Z:=V →L[ℝ] ℝ) A M
  (ContinuousLinearMap.id ℝ V).prodMap (M.prodMap B)

theorem change_state (T : W ≃ₗᵢ[ℝ] V) {u : V → ℝ} {x : W}
    (hu : ContDiffAt ℝ 2 u (T x)) :
    changeState T (state T (u ∘ T) x) = state id u (T x) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (u ∘ T) x (T.symm v) = fderiv ℝ u (T x) v
    rw [((hu.differentiableAt (by simp)).hasFDerivAt.comp x T.hasFDerivAt).fderiv]
    change fderiv ℝ u (T x) (T (T.symm v)) = _
    rw [T.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change Jet.d2 (u ∘ T) x (T.symm v) (T.symm w) = Jet.d2 u (T x) v w
    rw [ViscIsometry.d2_comp T hu,T.apply_symm_apply,T.apply_symm_apply]

theorem change_rank (T : W ≃ₗᵢ[ℝ] V) (v : W) :
    changeState T (0,0,(innerSL ℝ v).smulRight (innerSL ℝ v)) =
      (0,0,(innerSL ℝ (T v)).smulRight (innerSL ℝ (T v))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change inner ℝ v (T.symm a) * inner ℝ v (T.symm b) =
    inner ℝ (T v) a * inner ℝ (T v) b
  have h (x : V) : inner ℝ v (T.symm x) = inner ℝ (T v) x := by
    rw [← T.inner_map_map v (T.symm x),T.apply_symm_apply]
  rw [h,h]

private theorem D_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {F : Y → ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ F (A x)) (v : X) : D (F ∘ A) x v = D F (A x) (A v) := by
  unfold D
  rw [fderiv_comp x (hf.differentiableAt (by simp)) A.differentiableAt,A.fderiv]
  rfl

theorem change_elliptic (T : W ≃ₗᵢ[ℝ] V) {F : Data V V → ℝ} {q : Data W V}
    (hf : ContDiffAt ℝ ∞ F (changeState T q)) (he : Elliptic F (changeState T q)) :
    Elliptic (F ∘ changeState T) q := by
  intro v hv
  have h := D_comp (X:=Data W V) (Y:=Data V V) (changeState T) (F:=F) (x:=q) hf
    (0,0,(innerSL ℝ v).smulRight (innerSL ℝ v))
  rw [change_rank] at h
  exact lt_of_lt_of_eq (he _ (by simpa using hv : T v ≠ 0)) h.symm

end MAKH.TraceBootstrap
