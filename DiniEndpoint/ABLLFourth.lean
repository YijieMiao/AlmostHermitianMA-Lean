module

public import DiniEndpoint.ABLLJet

/-! Fourth-order commutators with the curvature convention of the Levi-Civita connection. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Cov

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}


def fourth (f : Scalar I x) (A X Y Z : Field I x) : ℝ :=
  (diff A (third f X Y Z)).val x - (third f (cov A X) Y Z).val x -
    (third f X (cov A Y) Z).val x - (third f X Y (cov A Z)).val x

def second (A X Y : Field I x) : TangentSpace I x :=
  (cov A (cov X Y)).val x - (cov (cov A X) Y).val x

def nablaR (A X Y Z : Field I x) : TangentSpace I x :=
  (cov A (curvature X Y Z)).val x - (curvature (cov A X) Y Z).val x -
    (curvature X (cov A Y) Z).val x - (curvature X Y (cov A Z)).val x

theorem fourth_last (f : Scalar I x) (A X Y Z : Field I x) :
    fourth f A X Y Z = fourth f A X Z Y := by
  have he : (third f X Y Z).val =ᶠ[𝓝 x] (third f X Z Y).val := by
    filter_upwards [f.smooth.eventually_nhds,X.smooth.eventually_nhds,
      Y.smooth.eventually_nhds,Z.smooth.eventually_nhds] with y hf hX hY hZ
    exact third_symm (f.atPoint hf) (X.atPoint hX) (Y.atPoint hY) (Z.atPoint hZ)
  unfold fourth
  rw [diff_congr A he,third_symm f (cov A X) Y Z,third_symm f X (cov A Y) Z,
    third_symm f X Y (cov A Z)]
  ring

theorem fourth_middle (f : Scalar I x) (A X Y Z : Field I x) :
    fourth f A X Y Z - fourth f A Y X Z =
      -(hess f A (curvature X Y Z)).val x - mvfderiv I f.val x (nablaR A X Y Z) := by
  have he : (third f X Y Z + diff (curvature X Y Z) f).val =ᶠ[𝓝 x]
      (third f Y X Z).val := by
    filter_upwards [f.smooth.eventually_nhds,X.smooth.eventually_nhds,
      Y.smooth.eventually_nhds,Z.smooth.eventually_nhds] with y hf hX hY hZ
    have h := third_swap (f.atPoint hf) (X.atPoint hX) (Y.atPoint hY) (Z.atPoint hZ)
    change (third f X Y Z).val y + (diff (curvature X Y Z) f).val y = (third f Y X Z).val y
    change (third f X Y Z).val y - (third f Y X Z).val y = -(diff (curvature X Y Z) f).val y at h
    linarith only [h]
  have h := diff_congr A he
  rw [diff_add,diff_diff f A (curvature X Y Z)] at h
  have hn : mvfderiv I f.val x (nablaR A X Y Z) =
      (diff (cov A (curvature X Y Z)) f).val x - (diff (curvature (cov A X) Y Z) f).val x -
      (diff (curvature X (cov A Y) Z) f).val x - (diff (curvature X Y (cov A Z)) f).val x := by
    rw [nablaR,map_sub,map_sub,map_sub]
    rfl
  unfold fourth
  rw [hn]
  linarith only [h,third_swap f (cov A X) Y Z,third_swap f X (cov A Y) Z,
    third_swap f X Y (cov A Z)]

theorem diff_hess (f : Scalar I x) (X Y Z : Field I x) :
    (diff X (hess f Y Z)).val x = (third f X Y Z).val x +
      (hess f (cov X Y) Z).val x + (hess f Y (cov X Z)).val x := by
  rw [third_eq]
  ring

theorem second_hess (f : Scalar I x) (A X Y Z : Field I x) :
    (hess (hess f Y Z) A X).val x = fourth f A X Y Z +
      (third f A (cov X Y) Z).val x + (third f A Y (cov X Z)).val x +
      (third f X (cov A Y) Z).val x + (third f X Y (cov A Z)).val x +
      (hess f (cov X Y) (cov A Z)).val x + (hess f (cov A Y) (cov X Z)).val x +
      hessian I f.val x (second A X Y) (Z.val x) +
      hessian I f.val x (Y.val x) (second A X Z) := by
  have hl : hessian I f.val x (second A X Y) (Z.val x) =
      (hess f (cov A (cov X Y)) Z).val x - (hess f (cov (cov A X) Y) Z).val x := by
    simp only [second,hess,hessian_def,map_sub,inner_sub_left]
  have hr : hessian I f.val x (Y.val x) (second A X Z) =
      (hess f Y (cov A (cov X Z))).val x - (hess f Y (cov (cov A X) Z)).val x := by
    simp only [second,hess,hessian_def,inner_sub_right]
  have hd : (diff A (third f X Y Z)).val x =
      (diff A (diff X (hess f Y Z))).val x - (diff A (hess f (cov X Y) Z)).val x -
      (diff A (hess f Y (cov X Z))).val x := by
    rw [third,diff_sub,diff_sub]
  rw [diff_diff,diff_hess f (cov A X),diff_hess f A (cov X Y),diff_hess f A Y] at hd
  rw [fourth,hl,hr,hd]
  ring

theorem fourth_first (f : Scalar I x) (A X Y Z : Field I x) :
    fourth f A X Y Z - fourth f X A Y Z =
      -(hess f (curvature A X Y) Z).val x - (hess f Y (curvature A X Z)).val x := by
  have hl : (hess f (curvature A X Y) Z).val x =
      hessian I f.val x (second A X Y) (Z.val x) -
      hessian I f.val x (second X A Y) (Z.val x) := by
    simp only [second,hess,cov_commute,hessian_def,map_sub,inner_sub_left]
    ring
  have hr : (hess f Y (curvature A X Z)).val x =
      hessian I f.val x (Y.val x) (second A X Z) -
      hessian I f.val x (Y.val x) (second X A Z) := by
    simp only [second,hess,cov_commute,hessian_def,inner_sub_right]
    ring
  have h := hess_comm (hess f Y Z) A X
  rw [second_hess,second_hess] at h
  rw [hl,hr]
  linarith only [h]

/-- The order of derivatives required for the largest eigenvalue estimate. -/
theorem fourth_exchange (f : Scalar I x) (V X : Field I x) :
    fourth f V V X X = fourth f X X V V -
      (hess f V (curvature V X X)).val x - mvfderiv I f.val x (nablaR V V X X) -
      (hess f (curvature V X X) V).val x - (hess f X (curvature V X V)).val x -
      (hess f X (curvature V X V)).val x - mvfderiv I f.val x (nablaR X V X V) := by
  linarith only [fourth_middle f V V X X,fourth_last f V X V X,
    fourth_first f V X X V,fourth_middle f X V X V]

end MAKH.AB.Cov
