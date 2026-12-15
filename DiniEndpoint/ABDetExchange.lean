module
public import DiniEndpoint.ABDetRows
public import DiniEndpoint.ABLLExchange

/-! Exchange the differentiation directions in both components of every row. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic MAKH.Frozen MAKH.ABSharp MAKH.Riemannian Cov Largest

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

namespace Cov

def errFirst (f : Scalar I₀ x) (V X Y : Cov.Field I₀ x) : ℝ :=
  (hess f (cov V X) Y).val x + (hess f X (cov V Y)).val x -
    (diff (curvature V X Y) f).val x

theorem first_mixed (f : Scalar I₀ x) (V X Y : Cov.Field I₀ x) :
    (diff V (hess f X Y)).val x = (third f X V Y).val x + errFirst f V X Y := by
  unfold errFirst
  linarith only [third_eq f V X Y,third_swap f V X Y]

end Cov
variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)
local notation "H" => TauCeti.Manifold.hessian I₀

theorem mixed_errors (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : Normal (I:=I₀) x)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ Tx}
    (hb : ∀ i, b (.inl i) = P.col i) (hb' : ∀ i, b (.inr i) = J x (b (.inl i)))
    (V : Tx) (i k : Fin n) :
    let f := Scalar.of_global hu x
    let X := P.fx
    let Y := P.fy hJ
    let W := normalField N V
    let T := fderiv ℝ (moving u N.frame) 0
    let B := deriv (P.curve V) 0 i k
    let R := mixedRow b (thirdRow T (P.col i) (J x (P.col i)) V) k
    2 * (B - R).re = errFirst f W (X i) (X k) + errFirst f W (Y i) (Y k) +
      (diff W (diff (polar hJ (X i) (X k)) f)).val x ∧
    2 * (B - R).im = errFirst f W (Y i) (X k) - errFirst f W (X i) (Y k) -
      (diff W (diff (polar hJ (X i) (Y k)) f)).val x := by
  intro f X Y W T B R
  have hr := (P.real_derivatives hJ hg hu (normalField N V) i k).1
  have hi := P.imag_derivative hJ hg hu (normalField N V) i k
  have hm := thirdRow_mixed T (P.col i) (J x (P.col i)) V b k
  have hx (i : Fin n) : (P.fx i).val x = P.col i := P.X_center i
  have hy (i : Fin n) : (P.fy hJ i).val x = J x (P.col i) := congrArg _ (P.X_center i)
  simp only [first_mixed,third_eq_moving N hu,normal_center,hx,hy] at hr hi
  rw [hb',hb] at hm
  unfold f X Y W B R T
  dsimp only [T] at hm
  constructor
  · rw [Complex.sub_re]
    linarith only [hr,hm.1]
  · rw [Complex.sub_im]
    linarith only [hi,hm.2]

def principal (P : DiagonalGauge n J ωg u F x) (N : Normal (I:=I₀) x) (V : Tx)
    (i : Fin n) : ℝ :=
  (deriv (deriv fun t : ℝ => ray u N.frame V (t • P.col i)) 0 +
   deriv (deriv fun t : ℝ => ray u N.frame V (t • J x (P.col i))) 0 +
   fderiv ℝ (moving u N.frame) 0 (TwoPoint.raw J x (P.col i) (P.col i)) V V)/2

theorem diagonal_exchange (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : Normal (I:=I₀) x)
    (V : Tx) {l : ℝ} (hV : ∀ Z, H u x V Z = l * ⟪V,Z⟫) (i : Fin n) :
    let f := Scalar.of_global hu x
    let X := P.fx i
    let Y := P.fy hJ i
    let W := normalField N V
    let T := fderiv ℝ (moving u N.frame) 0
    2 * ((deriv (deriv (P.curve V)) 0 i i).re - P.principal N V i) =
      4 * (T (P.col i) V ((cov W X).val x) + T (J x (P.col i)) V ((cov W Y).val x)) +
      errSecond f W X + errSecond f W Y + errDrift f W (polar hJ X X) := by
  intro f X Y W T
  have h := (P.real_derivatives hJ hg hu (normalField N V) i i).2
  have hx : (P.fx i).val x = P.col i := P.X_center i
  have hy : (P.fy hJ i).val x = J x (P.col i) := congrArg _ (P.X_center i)
  have hz : (polar hJ (P.fx i) (P.fx i)).val x = TwoPoint.raw J x (P.col i) (P.col i) := by
    change polarDrift J x ((P.fx i).val x) ((P.fx i).val x) = _
    rw [hx,polarDrift_diag]
  simp only [second_diagonal,second_drift,fourth_eq_moving N hu _ V hV,third_eq_moving N hu,
    normal_center,hx,hy,hz] at h
  unfold principal f X Y W T
  linarith only [h]

end DiagonalGauge
end MAKH.AB
