module

public import DiniEndpoint.ABLLNormalJets

/-! The real diagonal and lower-order drift terms after the derivative exchange. -/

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


def errSecond (f : Scalar I x) (V X : Field I x) : ℝ :=
  2 * (hess f (cov V X) (cov V X)).val x +
  2 * hessian I f.val x (second V V X) (X.val x) -
  4 * (diff (curvature V X (cov V X)) f).val x -
  2 * (hess f V (curvature V X X)).val x -
  2 * (hess f X (curvature V X V)).val x -
  mvfderiv I f.val x (nablaR V V X X) - mvfderiv I f.val x (nablaR X V X V)

def errDrift (f : Scalar I x) (V Z : Field I x) : ℝ :=
  2 * (hess f V (cov V Z)).val x + mvfderiv I f.val x (second V V Z) -
    (diff (curvature V Z V) f).val x

theorem second_diagonal (f : Scalar I x) (V X : Field I x) :
    (hess (hess f X X) V V).val x = fourth f X X V V +
      4 * (third f X V (cov V X)).val x + errSecond f V X := by
  rw [second_hess,fourth_exchange,third_symm f V (cov V X) X,
    hessian_symm x (f.smooth.self_of_nhds.of_le (by simp)) (X.val x) (second V V X),
    hess_comm f (curvature V X X),errSecond]
  linarith only [third_swap f V X (cov V X)]

theorem second_drift (f : Scalar I x) (V Z : Field I x) :
    (hess (diff Z f) V V).val x = (third f Z V V).val x + errDrift f V Z := by
  have he := diff_hess_eq f V V Z
  rw [diff_diff (diff Z f),diff_diff f (cov V V),diff_diff f V (cov V Z),
    diff_hess,third_symm f V V Z] at he
  have ht : mvfderiv I f.val x (second V V Z) =
      (diff (cov V (cov V Z)) f).val x - (diff (cov (cov V V) Z) f).val x := by
    rw [second,map_sub]
    rfl
  rw [errDrift,ht]
  linarith only [he,third_swap f V Z V]

end MAKH.AB.Cov
