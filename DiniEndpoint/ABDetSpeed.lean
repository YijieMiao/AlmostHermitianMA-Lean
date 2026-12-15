module
public import DiniEndpoint.ABDetBochner

/-! Differentiation of the gradient square and cancellation of the drift. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M} {C P κ A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg u F x)

local notation "Idx" => Fin n ⊕ Fin n
local notation "Ext" => Idx ⊕ (Idx × Idx)

theorem row_nonnegative (i : Fin n) : 0 ≤ Q.rowSize i := Real.sqrt_nonneg _

theorem S_nonnegative : 0 ≤ Q.S :=
  Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (Q.pos i).le) (sq_nonneg _)

theorem control_first (hc : 0 ≤ C) (hQ : Q.controls C)
    (Z : Cov.Field I₀ x) (hz : ∃ k : Ext, Z.val = expanded J Q.X k)
    (U : Cov.Field I₀ x) : ‖(cov U Z).val x‖ ≤ C * ‖U.val x‖ := by
  let B := CovariantDerivative.leviCivitaConnection I₀ M Z.val x
  have hb : ‖B‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
    intro W hw
    let V : Cov.Field I₀ x := ⟨fromCoords x (fun _ : E => W),
      fromCoords_smooth x _ (Eventually.of_forall fun _ => contDiffAt_const)⟩
    have he : V.val x = W := symmL_trivializationAt_self (I:=I₀) x W
    rw [← he]
    exact (hQ Z hz V (by rw [he,hw])).2.1
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem speed_error (hC : 0 ≤ C) (hR : GeoPath.CurvatureBound I₀ M C)
    (hQ : Q.controls C) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (X : Cov.Field I₀ x) (hx : ∃ k : Ext, X.val = expanded J Q.X k) (hx' : ‖X.val x‖ ≤ 1)
    {m : ℝ} (hm : ‖(cov X (grad hu x)).val x‖ ≤ 2*m) :
    errFirst (Scalar.of_global hu x) (grad hu x) X X ≤ 8*C*√P*m + 4*C*P := by
  let U := grad hu x
  have hv : ‖U.val x‖ ≤ 2*√P := by
    change ‖mgradient I₀ u x‖ ≤ _
    rwa [norm_mgradient_eq_norm_mvfderiv]
  have hj := (Q.control_first hC hQ X hx U).trans (mul_le_mul_of_nonneg_left hv hC)
  have hh : |H u x (X.val x) ((cov U X).val x)| ≤ 4*C*√P*m := by
    rw [hessian_def]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hm hj (norm_nonneg _) ((norm_nonneg _).trans hm)).trans_eq (by ring))
  have hr : |mvfderiv I₀ u x ((curvature U X X).val x)| ≤ 4*C*P := by
    rw [← Real.norm_eq_abs]
    have hb : ‖(curvature U X X).val x‖ ≤ C*(2*√P)*1*1 := by
      refine (hR x _ _ _).trans ?_
      gcongr
    refine ((mvfderiv I₀ u x).le_opNorm _).trans
      ((mul_le_mul hdu hb (norm_nonneg _) (by positivity)).trans_eq ?_)
    nlinarith only [congrArg (fun a => 4*C*a) (Real.sq_sqrt hP.le)]
  change errFirst _ U _ _ ≤ _
  rw [errFirst,hess_comm _ (cov U X)]
  change H u x (X.val x) ((cov U X).val x) + H u x (X.val x) ((cov U X).val x) -
    mvfderiv I₀ u x ((curvature U X X).val x) ≤ _
  linarith only [abs_le.mp hh,abs_le.mp hr]

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

theorem W_speed (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) (i : Fin n) :
    Q.W (base (I:=I₀) (speed E u) x) i ≤ 16*P*(Q.rowSize i)^2 := by
  let B := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ u) x
  have hx (X : Tx) : (mvfderiv I₀ (speed E u) x X)^2 ≤ 16*P*‖B X‖^2 := by
    rw [d_speed hu,hessian_def,mul_pow]
    have h := abs_real_inner_le_norm (B X) (mgradient I₀ u x)
    rw [norm_mgradient_eq_norm_mvfderiv] at h
    have hi := pow_le_pow_left₀ (abs_nonneg _) (h.trans
      (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))) 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hP.le] at hi
    unfold B at *
    linarith only [hi]
  rw [Q.W_base (speed_smooth hu),rowSize,Real.sq_sqrt (by positivity)]
  unfold B at *
  linarith only [hx (Q.col i),hx (J x (Q.col i))]

theorem bochner_error (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hC : 0 ≤ C) (hR : GeoPath.CurvatureBound I₀ M C) (hQ : Q.controls C)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) (i : Fin n) :
    (deriv (Q.curve (mgradient I₀ u x)) 0 i i).re -
      (Q.op (base (I:=I₀) (speed E u) x) i / 2 - (Q.rowSize i)^2) ≤
      (8*C)*P + (8*C)*√P*Q.rowSize i := by
  let U := grad hu x
  let f := Scalar.of_global hu x
  let X := Q.fx i
  let Y := Q.fy hJ i
  let Z := polar hJ X X
  have hx : ‖X.val x‖ ≤ 1 := by
    change ‖Q.X i x‖ ≤ 1
    rw [X_center,Q.col_norm hd hJ hw hg]
  have hy : ‖Y.val x‖ ≤ 1 := by
    change ‖J x (Q.X i x)‖ ≤ 1
    rw [J_norm hJ hw hg,X_center,Q.col_norm hd hJ hw hg]
  have hs : (Q.rowSize i)^2 = (‖(cov X U).val x‖^2 + ‖(cov Y U).val x‖^2)/2 :=
    Q.rowSize_sq hJ hu i
  have h₁ := Q.speed_error hC hR hQ hu hP hdu X ⟨.inl (.inl i),rfl⟩ hx (m:=Q.rowSize i)
    (by nlinarith only [hs,sq_nonneg ‖(cov Y U).val x‖,Q.row_nonnegative i])
  have h₂ := Q.speed_error hC hR hQ hu hP hdu Y ⟨.inl (.inr i),rfl⟩ hy (m:=Q.rowSize i)
    (by nlinarith only [hs,sq_nonneg ‖(cov X U).val x‖,Q.row_nonnegative i])
  have hv : ‖U.val x‖ ≤ 2*√P := by
    change ‖mgradient I₀ u x‖ ≤ _
    rwa [norm_mgradient_eq_norm_mvfderiv]
  have h₃ : (diff (cov U Z) f).val x ≤ 4*C*P := by
    have hb := (Q.control_first hC hQ Z ⟨.inr (.inl i,.inl i),rfl⟩ U).trans
      (mul_le_mul_of_nonneg_left hv hC)
    refine (le_abs_self _).trans ?_
    change |mvfderiv I₀ u x _| ≤ _
    rw [← Real.norm_eq_abs]
    refine ((mvfderiv I₀ u x).le_opNorm _).trans
      ((mul_le_mul hdu hb (norm_nonneg _) (by positivity)).trans_eq ?_)
    nlinarith only [congrArg (fun a => 4*C*a) (Real.sq_sqrt hP.le)]
  have hb := Q.bochner_entry hJ hu i
  have he := (Q.real_derivatives hJ hg hu U i i).1
  dsimp only at hb he
  rw [first_mixed,first_mixed,third_symm,third_symm _ (Q.fy hJ i),Cov.diff_diff,
    hess_comm _ U] at he
  change (deriv (Q.curve (U.val x)) 0 i i).re - _ ≤ _
  unfold Z f Y X U at *
  linarith only [he,hb,h₁,h₂,h₃,mul_nonneg hC hP.le]



def speedConstant (C : ℝ) := 2*(8*C)+(8*C)^2

theorem L_speed (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hC : 0 ≤ C) (hR : GeoPath.CurvatureBound I₀ M C) (hQ : Q.controls C)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hF : ContMDiff I₀ 𝓘(ℝ) 2 F) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    {e : ℝ} (he : -e ≤ mvfderiv I₀ F x (mgradient I₀ u x)/P) :
    Q.S/P - speedConstant C*Q.mass - 2*e ≤ Q.L (base (I:=I₀) (speed E u) x)/P := by
  let U := mgradient I₀ u x
  let r := fun i => (deriv (Q.curve U) 0 i i).re -
    (Q.op (base (I:=I₀) (speed E u) x) i/2 - (Q.rowSize i)^2)
  let A := fun i => (Q.g i)⁻¹
  let l := Q.L (base (I:=I₀) (speed E u) x)
  refine gradient_square A Q.rowSize r (C:=8*C) (third:=l/2-Q.S) (drift:=0) hP
    (fun i => inv_nonneg.mpr (Q.pos i).le) ?_ ?_
    (Q.bochner_error hd hJ hw hg hC hR hQ hu hP hdu) he
  · change l/2 = Q.S + _ + _
    ring
  rw [(Q.geodesic hF U one_pos).1]
  unfold l L S A r
  rw [Finset.sum_div,← Finset.sum_sub_distrib,add_zero,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DiagonalGauge
end MAKH.AB
