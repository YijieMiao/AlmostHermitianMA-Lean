module
public import DiniEndpoint.ABDetOperator
public import DiniEndpoint.ABAbsorption

/-! The scalar Bochner identity in each moving direction, before summation. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

def speed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (u : M → ℝ) (x : M) : ℝ := ‖mvfderiv 𝓘(ℝ,E) u x‖ ^ 2

theorem speed_smooth (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (speed E u) := by
  have : IsManifold I₀ (∞+1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
  unfold speed
  simpa only [norm_mgradient_eq_norm_mvfderiv] using
    contMDiff_norm_sq_mgradient (n:=∞) (show ContMDiff I₀ 𝓘(ℝ) (∞+1) u by simpa using hu)

namespace Cov

def grad (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (x : M) : Cov.Field I₀ x where
  val := mgradient I₀ u
  smooth := by
    have : IsManifold I₀ (∞+1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
    exact Eventually.of_forall fun y => contMDiffAt_mgradient (n:=∞)
      (by simpa using (hu y) : ContMDiffAt I₀ 𝓘(ℝ) (∞+1) u y)

theorem d_speed (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (V : Tx) :
    mvfderiv I₀ (speed E u) x V = 2 * H u x V (mgradient I₀ u x) := by
  let U := grad hu x
  have he : speed E u = (pairing U U).val := by
    ext p
    simp only [speed,pairing,U,grad,real_inner_self_eq_norm_sq,norm_mgradient_eq_norm_mvfderiv]
  rw [he,hessian_def]
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    (fun p => (show TangentSpace I₀ p from V)) U.md U.md
  change mvfderiv I₀ (pairing U U).val x V =
    ⟪CovariantDerivative.leviCivitaConnection I₀ M U.val x V,U.val x⟫ +
    ⟪U.val x,CovariantDerivative.leviCivitaConnection I₀ M U.val x V⟫ at h
  rw [real_inner_comm (CovariantDerivative.leviCivitaConnection I₀ M U.val x V)] at h
  rw [h,two_mul]
  rfl

theorem dd_speed (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (X : Cov.Field I₀ x) :
    let U := grad hu x
    let f := Scalar.of_global hu x
    H (speed E u) x (X.val x) (X.val x) =
      2 * (‖(cov X U).val x‖^2 + (third f X X U).val x) := by
  intro U f
  let q := Scalar.of_global (speed_smooth hu) x
  have he : (diff X q).val =ᶠ[𝓝 x] (hess f X U + hess f X U).val := by
    filter_upwards with y
    exact (d_speed hu (X.val y)).trans (two_mul _)
  have hc : (diff (cov X X) q).val x = 2 * (hess f (cov X X) U).val x := d_speed hu _
  have hn : (hess f X (cov X U)).val x = ‖(cov X U).val x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hessian_def I₀ u x _ _
  change (hess q X X).val x = _
  rw [hess_eq,diff_congr X he,diff_add,hc,third_eq,hn]
  ring

end Cov
namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

def rowSize (P : DiagonalGauge n J ωg u F x) (i : Fin n) : ℝ :=
  let B := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ u) x
  Real.sqrt ((‖B (P.col i)‖^2 + ‖B (J x (P.col i))‖^2)/2)

def S (P : DiagonalGauge n J ωg u F x) : ℝ :=
  ∑ i, (P.g i)⁻¹ * (P.rowSize i)^2

theorem rowSize_sq (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (i : Fin n) :
    let U := grad hu x
    (P.rowSize i)^2 = (‖(cov (P.fx i) U).val x‖^2 + ‖(cov (P.fy hJ i) U).val x‖^2)/2 := by
  intro U
  unfold rowSize
  rw [Real.sq_sqrt (by positivity)]
  simp only [cov,U,grad,fx,fy,Y,X_center]

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

theorem bochner_entry (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (i : Fin n) :
    let U := grad hu x
    let f := Scalar.of_global hu x
    let X := P.fx i
    let Y := P.fy hJ i
    P.op (base (I:=I₀) (speed E u) x) i =
      2*(P.rowSize i)^2 + (third f X X U).val x + (third f Y Y U).val x +
        (hess f (polar hJ X X) U).val x := by
  intro U f X Y
  have hX : X.val x = P.col i := P.X_center i
  have hY : Y.val x = J x (P.col i) := congrArg _ (P.X_center i)
  have hz : (polar hJ X X).val x = TwoPoint.raw J x (P.col i) (P.col i) := by
    change polarDrift J x (X.val x) (X.val x) = _
    rw [hX,polarDrift_diag]
  have hd : mvfderiv I₀ (speed E u) x (TwoPoint.raw J x (P.col i) (P.col i)) =
      2 * (hess f (polar hJ X X) U).val x := by rw [← hz]; exact d_speed hu _
  have hx := dd_speed hu X
  have hy := dd_speed hu Y
  rw [hX] at hx
  rw [hY] at hy
  rw [P.op_base (speed_smooth hu),P.rowSize_sq hJ hu]
  dsimp only at hx hy
  unfold X Y U f at *
  linarith only [hx,hy,hd]

end DiagonalGauge
end MAKH.AB
