module

public import DiniEndpoint.ABLLCov

/-! The geometric Hessian and its first covariant derivative. -/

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


def hess (f : Scalar I x) (X Y : Field I x) : Scalar I x where
  val y := hessian I f.val y (X.val y) (Y.val y)
  smooth := by
    have e : (fun y => hessian I f.val y (X.val y) (Y.val y)) =ᶠ[𝓝 x]
        (diff X (diff Y f) - diff (cov X Y) f).val := by
      filter_upwards [f.smooth,Y.smooth] with y hf hy
      exact hessian_apply_eq_mvfderiv_sub y (hf.of_le (by simp)) X.val Y.val
        (hy.mdifferentiableAt (by simp))
    filter_upwards [(diff X (diff Y f) - diff (cov X Y) f).smooth,
      e.eventually_nhds] with y h h'
    exact h.congr_of_eventuallyEq h'

theorem hess_smooth {X Y : ∀ p : M, TangentSpace I p} {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hX : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun z : M => (⟨z,X z⟩ : TangentBundle I M)) y)
    (hY : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun z : M => (⟨z,Y z⟩ : TangentBundle I M)) y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ (fun z => hessian I v z (X z) (Y z)) y :=
  (hess (Scalar.of_global hv x) ⟨X,hX⟩ ⟨Y,hY⟩).smooth

theorem hess_comm (f : Scalar I x) (X Y : Field I x) :
    (hess f X Y).val x = (hess f Y X).val x :=
  hessian_symm x (f.smooth.self_of_nhds.of_le (by simp)) _ _

theorem hess_eq (f : Scalar I x) (X Y : Field I x) :
    (hess f X Y).val x = (diff X (diff Y f)).val x - (diff (cov X Y) f).val x :=
  hessian_apply_eq_mvfderiv_sub x (f.smooth.self_of_nhds.of_le (by simp)) X.val Y.val Y.md

theorem diff_diff (f : Scalar I x) (X Y : Field I x) :
    (diff X (diff Y f)).val x = (hess f X Y).val x + (diff (cov X Y) f).val x := by
  rw [hess_eq,sub_add_cancel]

theorem diff_hess_eq (f : Scalar I x) (X Y Z : Field I x) :
    (diff X (hess f Y Z)).val x =
      (diff X (diff Y (diff Z f))).val x - (diff X (diff (cov Y Z) f)).val x := by
  rw [← diff_sub]
  apply diff_congr
  filter_upwards [f.smooth,Z.smooth] with y hf hz
  exact hessian_apply_eq_mvfderiv_sub y (hf.of_le (by simp)) Y.val Z.val
    (hz.mdifferentiableAt (by simp))

def third (f : Scalar I x) (X Y Z : Field I x) : Scalar I x :=
  diff X (hess f Y Z) - hess f (cov X Y) Z - hess f Y (cov X Z)

theorem third_eq (f : Scalar I x) (X Y Z : Field I x) :
    (third f X Y Z).val x = (diff X (hess f Y Z)).val x -
      (hess f (cov X Y) Z).val x - (hess f Y (cov X Z)).val x := rfl

theorem third_symm (f : Scalar I x) (X Y Z : Field I x) :
    (third f X Y Z).val x = (third f X Z Y).val x := by
  have he : (hess f Y Z).val =ᶠ[𝓝 x] (hess f Z Y).val := by
    filter_upwards [f.smooth] with y hf
    exact hessian_symm y (hf.of_le (by simp)) _ _
  rw [third_eq,third_eq,diff_congr X he,hess_comm f (cov X Y),hess_comm f Y]
  ring

/-- The commutator of the first two slots is minus the differential
evaluated on the curvature vector. -/
theorem third_swap (f : Scalar I x) (X Y Z : Field I x) :
    (third f X Y Z).val x - (third f Y X Z).val x =
      -(diff (curvature X Y Z) f).val x := by
  have he : (diff (curvature X Y Z) f).val x =
      (diff (cov X (cov Y Z)) f).val x - (diff (cov Y (cov X Z)) f).val x -
      ((diff (cov (cov X Y) Z) f).val x - (diff (cov (cov Y X) Z) f).val x) := by
    change mvfderiv I f.val x ((curvature X Y Z).val x) = _
    simp only [cov_commute,map_sub]
    rfl
  rw [third_eq,third_eq,diff_hess_eq,diff_hess_eq,
    diff_diff (diff Z f) X Y,diff_diff (diff Z f) Y X,hess_comm (diff Z f) X Y,
    diff_diff f X (cov Y Z),diff_diff f Y (cov X Z),
    diff_diff f (cov X Y) Z,diff_diff f (cov Y X) Z,he]
  ring

end MAKH.AB.Cov
