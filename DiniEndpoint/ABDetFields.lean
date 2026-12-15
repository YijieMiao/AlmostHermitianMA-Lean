module
public import DiniEndpoint.ABDetBasis
public import DiniEndpoint.ABPolar

/-! The complex frame as actual vector fields near the base point. -/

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
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x

def fromCoords (x : M) (v : E → E) (p : M) : TangentSpace I₀ p :=
  (trivializationAt E (TangentSpace I₀) x).symmL ℝ p (v (chartAt E x p))

section
omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]

theorem fromCoords_chart (x : M) (v : E → E) {y : E} (hy : y ∈ (extChartAt I₀ x).target) :
    fromCoords x v ((extChartAt I₀ x).symm y) = chartTangent x y (v y) := by
  let a := extChartAt I₀ x
  have hs : a.symm y ∈ (chartAt E x).source := by simpa [a] using a.map_target hy
  unfold fromCoords
  rw [TangentBundle.symmL_trivializationAt hs,mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
  change mfderiv I₀ I₀ a.symm (a (a.symm y)) (v (a (a.symm y))) = _
  rw [a.right_inv hy]
  rfl

theorem fromCoords_smooth (x : M) (v : E → E)
    (hv : ∀ᶠ t in 𝓝 (chartAt E x x), ContDiffAt ℝ ∞ v t) :
    ∀ᶠ p in 𝓝 x, ContMDiffAt I₀ (I₀).tangent ∞
      (fun y => (⟨y,fromCoords x v y⟩ : TangentBundle I₀ M)) p := by
  let e := trivializationAt E (TangentSpace I₀) x
  let w : M → M × E := fun y => (y,v (chartAt E x y))
  have hh := (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  filter_upwards [hh,((chartAt E x).continuousAt (mem_chart_source E x)).eventually hv] with p hp hv'
  have hb : w p ∈ e.target := e.mem_target.mpr (by simpa [e,w] using hp)
  have hc := (contMDiffOn_chart (I:=I₀) (n:=∞) (x:=x)).contMDiffAt ((chartAt E x).open_source.mem_nhds hp)
  have hw : ContMDiffAt I₀ ((I₀).prod I₀) ∞ w p :=
    contMDiffAt_id.prodMk (hv'.contMDiffAt.comp p hc)
  have h := (e.contMDiffAt_symm hb).comp p hw
  apply h.congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually (e.open_target.mem_nhds hb)] with y hy
  have ht : y ∈ e.baseSet := e.mem_target.mp hy
  unfold fromCoords
  rw [Trivialization.symmL_apply _ ht]
  exact e.mk_symm ht _

theorem complex_section (hJ : IsComplexField J) {X : (p : M) → TangentSpace I₀ p}
    (hX : ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle I₀ M)) x) :
    ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,J p (X p)⟩ : TangentBundle I₀ M)) x := by
  have hr : range I₀ = univ := by simp [mfld_simps]
  rw [contMDiffAt_section_iff,contMDiffAt_iff_source,hr,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hX ⊢
  let a := extChartAt I₀ x
  have ho : IsOpen a.target := by simpa [a,mfld_simps] using (chartAt E x).open_target
  have hd := ho.contDiffOn_iff.mp (hJ.1 x) (mem_extChartAt_target x)
  apply (hd.clm_apply hX).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x] with z hz
  let p := a.symm z
  let τ := trivializationAt E (TangentSpace I₀) x
  have ht : p ∈ τ.baseSet := by simpa [τ,p,a] using a.map_target hz
  have hr' (Z : TangentSpace I₀ p) :
      chartTangent x z (τ (⟨p,Z⟩ : TangentBundle I₀ M)).2 = Z := by
    have h := GeoPath.chart_recovers x (a.map_target hz) Z
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,a.right_inv hz] at h
    exact h
  apply (chartTangent_invertible x hz).injective
  exact (hr' (J p (X p))).trans ((frame_intertwines J x hz _).trans
    (congrArg (J p) (hr' (X p)))).symm

end

omit [FiniteDimensional ℝ E]
namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

def X (P : DiagonalGauge n J ωg u F x) (i : Fin n) (p : M) : TangentSpace I₀ p :=
  fromCoords x (fun y => P.V y i) p

def Y (P : DiagonalGauge n J ωg u F x) (i : Fin n) (p : M) : TangentSpace I₀ p :=
  J p (P.X i p)

theorem X_center (i : Fin n) : P.X i x = P.col i :=
  symmL_trivializationAt_self (I:=I₀) x _

theorem X_smooth (i : Fin n) :
    ∀ᶠ p in 𝓝 x, ContMDiffAt I₀ (I₀).tangent ∞
      (fun y => (⟨y,P.X i y⟩ : TangentBundle I₀ M)) p :=
  fromCoords_smooth x _ (P.smooth i)

theorem Y_smooth (hJ : IsComplexField J) (i : Fin n) :
    ∀ᶠ p in 𝓝 x, ContMDiffAt I₀ (I₀).tangent ∞
      (fun y => (⟨y,P.Y i y⟩ : TangentBundle I₀ M)) p :=
  (P.X_smooth i).mono fun _ h => complex_section hJ h

end DiagonalGauge
end MAKH.AB
