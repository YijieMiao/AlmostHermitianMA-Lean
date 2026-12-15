module
public import DiniEndpoint.ABDetLiftTrace
public import DiniEndpoint.ABPolar

/-! Differentiating the supporting trace at equality. -/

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

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {hw : IsPositiveForm J ωg} {K R G r : ℝ} {e : Frame (I:=I₀) x}
open Matrix MAKH.Frozen MAKH.CTW
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg u F x)



omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
private theorem raw_along_frame {e : OrbitCenter.Frame (I:=I₀) x} (hJ : IsComplexField J) (hr : 0 < r) (he : SmoothFrame (I:=I₀) r e)
    (V : Tx) : ContMDiffAt 𝓘(ℝ,Tx) (I₀).tangent ∞ (fun a : Tx =>
      (⟨riemannianExp I₀ M x a,
        TwoPoint.raw J (riemannianExp I₀ M x a) (e a V) (e a V)⟩ : TangentBundle I₀ M)) 0 := by
  let b := riemannianExp I₀ M x
  let p := b (0:Tx)
  let F := fun a : Tx => (⟨b a,e a V⟩ : TangentBundle I₀ M)
  have h : ContMDiffAt 𝓘(ℝ,Tx) (I₀).tangent ∞ F 0 :=
    (he.2 0 (by simpa using hr) V).comp (0:Tx)
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  rw [contMDiffAt_totalSpace_iff] at h ⊢
  refine ⟨h.1,?_⟩
  have hb : ContMDiffAt 𝓘(ℝ,Tx) I₀ ∞ b 0 := h.1
  have hu := ((contMDiffAt_extChartAt (I:=I₀) (n:=∞) (x:=p)).comp 0 hb).contDiffAt
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt E p).open_target
  have hd := ho.contDiffOn_iff.mp (GeoPath.driftMap_smooth J hJ p) (mem_extChartAt_target p)
  have hi := h.2.contDiffAt
  refine ((((hd.comp (0:Tx) hu).clm_apply hi).clm_apply hi).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I₀) p)] with a ha
  exact raw_chart hJ p ha (e a V) (e a V)

theorem atRow_smooth {e : OrbitCenter.Frame (I:=I₀) x} (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hr : 0 < r) (he : SmoothFrame (I:=I₀) r e) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun a => Q.atRow e u a i) 0 := by
  have h (V : Tx) :
      ContDiffAt ℝ ∞ (fun a => H u (riemannianExp I₀ M x a) (e a V) (e a V)) 0 := by
    simp_rw [← moving_eq hu]
    exact ((moving_smooth hu hr he).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd := raw_along_frame hJ hr he (Q.col i)
  have h' := ((hu _).contMDiffAt_mvfderiv_apply (p:=(⟨_,TwoPoint.raw J _
       (e 0 (Q.col i)) (e 0 (Q.col i))⟩ : TangentBundle I₀ M)) (m:=∞) (by simp)).comp 0 hd
  exact (((h (Q.col i)).add (h (J x (Q.col i)))).add h'.contDiffAt).div_const 2

theorem atTrace_center {e : OrbitCenter.Frame (I:=I₀) x} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (he : Centered (I:=I₀) e) :
    Q.atTrace e u 0 = Q.L (base (I:=I₀) u x) := by
  have hh (V : Tx) := congrArg (fun w : TangentBundle I₀ M => H u w.1 w.2 w.2) (he V)
  have hd (V : Tx) := congrArg (fun w : TangentBundle I₀ M =>
    mvfderiv I₀ u w.1 (TwoPoint.raw J w.1 w.2 w.2)) (he V)
  simp only [OrbitCenter.lift] at hh hd
  simp only [atTrace,L,atRow,Q.op_base hu,hh]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : ℝ => (Q.g i)⁻¹ * ((H u x (Q.col i) (Q.col i) +
    H u x (J x (Q.col i)) (J x (Q.col i)) + t)/2)) (hd (Q.col i))


theorem d_atTrace (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : Auxiliary.LogVolume n hw u F) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    {e : OrbitCenter.Frame (I:=I₀) x} (hr : 0 < r) (he : SmoothFrame (I:=I₀) r e)
    (hj : ∀ a : Tx, ‖a‖ < r → ∀ X : Tx, e a (J x X) = J (riemannianExp I₀ M x a) (e a X))
    (z : Tx) : fderiv ℝ (Q.atTrace e u) 0 z = mvfderiv I₀ F x z := by
  have hmin : IsLocalMin (fun a => Q.atTrace e u a - base (I:=I₀) F x a) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:Tx) hr] with a ha
    have hj' := hj a (by simpa [Metric.mem_ball] using ha)
    simp only [Q.atTrace_center hu.1 he.1,base_zero]
    linarith only [Q.atTrace_le hd hJ hw hg hu.1 hu hj']
  have hs : ContDiffAt ℝ ∞ (Q.atTrace e u) 0 :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.mul (Q.atRow_smooth hJ hu.1 hr he i))
  have h := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub (hs.differentiableAt (by simp))
    ((base_smooth hF x).differentiable (by simp) _),sub_eq_zero] at h
  exact (congrArg (fun g : Tx →L[ℝ] ℝ => g z) h).trans (Profile.central_jet hF x z).1

end DiagonalGauge
end MAKH.AB
