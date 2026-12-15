module
public import DiniEndpoint.ABDetFields

/-! The real and imaginary entries of the moving matrix by polarization. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic MAKH.Frozen MAKH.ABSharp MAKH.Riemannian

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

theorem polar_projection (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (X Y : Tx) :
    2 * tangentComplexHessian J u x X (J x Y) = H u x X Y + H u x (J x X) (J x Y) +
      mvfderiv I₀ u x (polarDrift J x X Y) := by
  have hs (X Y : Tx) : tangentComplexHessian J u x X Y = -tangentComplexHessian J u x Y X :=
    CTW.direction_skew (inFrame J x) (localPotential E u x) (chartAt E x x) X Y
  have hs' : tangentComplexHessian J u x Y (J x X) = tangentComplexHessian J u x X (J x Y) := by
    rw [hs,form_J_left _ (hJ.2 x) _ (tangentComplexHessian_type hJ u x),neg_neg]
  have h (Z : Tx) := real_projection_at hJ (hu x) Z
  have h₁ := h (X + Y)
  have h₂ := h X
  have h₃ := h Y
  have hp (Z : Tx) := polarDrift_diag J x Z
  have hs'' : polarDrift J x Y X = polarDrift J x X Y := by
    simp only [polarDrift,_root_.smul_apply,_root_.add_apply]
    rw [add_comm]
    rfl
  simp only [← hp,map_add,_root_.add_apply,hessian_add_left,hessian_add_right,hs',
    hessian_symm x (hu x) Y X,hessian_symm x (hu x) (J x Y) (J x X),hs''] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem center_identity_form (A : TwoField E M) (X Y : Tx) :
    atCenter A x X Y = A x X Y := by
  let z := extChartAt I₀ x x
  have ht (V : Tx) : chartTangent x z V = V := by
    have h := GeoPath.chart_recovers x (mem_extChartAt_source (I:=I₀) x) V
    rw [continuousLinearMapAt_trivializationAt_self] at h
    exact h
  have aux (p : M) (U V : TangentSpace I₀ p) (hp : p = x) (hu : U = X) (hv : V = Y) :
      A p U V = A x X Y := by subst p; rw [hu,hv]
  exact aux _ _ _ (extChartAt_to_inv x) (ht X) (ht Y)

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem chart_pulled (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (x : M) {y : E} (hy : y ∈ (extChartAt I₀ x).target) (X Y : E) :
    let p := (extChartAt I₀ x).symm y
    chartForm J ωg x u y X Y =
      inFrameForm ωg x y X Y + tangentComplexHessian J u p (chartTangent x y X) (chartTangent x y Y) := by
  intro p
  let A := CTW.liftForms (potentialForm u (inFrame J) (atCenter ωg))
  have he : inFrameForm A x y = chartForm J ωg x u y := CTW.liftForms_chart hJ hu ωg x hy
  rw [← he]
  let U := chartTangent x y X
  let V := chartTangent x y Y
  change A p U V = ωg p U V + tangentComplexHessian J u p U V
  rw [← center_identity_form A,show atCenter A p = _ from CTW.liftForms_center _ p]
  exact chart_potential hJ hg u U V

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

theorem projected (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) (i k : Fin n) :
    ∀ᶠ p in 𝓝 x,
      let A := unitaryField J ωg u x P.V (chartAt E x p)
      2 * ((A i k).re - (if i = k then 1 else 0)) =
        H u p (P.X i p) (P.X k p) + H u p (P.Y i p) (P.Y k p) +
          mvfderiv I₀ u p (polarDrift J p (P.X i p) (P.X k p)) ∧
      2 * (A i k).im =
        H u p (P.Y i p) (P.X k p) - H u p (P.X i p) (P.Y k p) -
          mvfderiv I₀ u p (polarDrift J p (P.X i p) (P.Y k p)) := by
  let a := extChartAt I₀ x
  have hc : ContinuousAt a x := (chartAt E x).continuousAt (mem_chart_source E x)
  filter_upwards [extChartAt_source_mem_nhds (I:=I₀) x,hc.eventually P.norm] with p hp hn
  intro A
  let z := a p
  have hz := a.map_source hp
  have h (i : Fin n) : chartTangent x z (P.V z i) = P.X i (a.symm z) :=
    (fromCoords_chart x (fun y => P.V y i) hz).symm
  have hr := chart_pulled hJ hu hg x hz (P.V z i) (inFrame J x z (P.V z k))
  have hi := chart_pulled hJ hu hg x hz (P.V z i) (P.V z k)
  have hv := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i k) hn
  have h₁ := congrArg Complex.re hv
  have h₂ := congrArg Complex.im hv
  simp only [entries,of_apply,Matrix.one_apply,apply_ite Complex.re,apply_ite Complex.im,Complex.one_re,Complex.zero_re,
    Complex.one_im,Complex.zero_im,ite_self] at h₁ h₂
  have he : (A i k).re = (if i = k then 1 else 0) + tangentComplexHessian J u p (P.X i p) (P.Y k p) := by
    dsimp only at hr
    rw [frame_intertwines J x hz,h,h,h₁] at hr
    unfold Y
    rwa [show (extChartAt I₀ x).symm (a p) = p from a.left_inv hp] at hr
  have he' : (A i k).im = tangentComplexHessian J u p (P.X i p) (P.X k p) := by
    dsimp only at hi
    rw [h,h,h₂,zero_add] at hi
    rwa [show (extChartAt I₀ x).symm (a p) = p from a.left_inv hp] at hi
  constructor
  · rw [he,add_sub_cancel_left]
    exact polar_projection hJ hu _ _
  · have ht := polar_projection hJ hu (P.X i p) (P.Y k p)
    have hy : J p (P.Y k p) = - P.X k p := hJ.2 _ _
    rw [hy,map_neg,← neg_one_smul ℝ (P.X k p),hessian_smul_right] at ht
    rw [he']
    unfold Y at ht ⊢
    linarith only [ht]

end DiagonalGauge
end MAKH.AB
