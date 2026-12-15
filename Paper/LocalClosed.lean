module
public import Paper.LocalPrimitive

/-! Closedness of the intrinsic form in arbitrary coordinates. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter Topology
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic MAKH.Strong MAKH.KahlerMass
open scoped Manifold ContDiff
namespace MAKH.LocalPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

theorem coordinate_closed (hw : IsPositiveForm J ωg) (hc : Closed ωg)
    (q : M) {z : E} (hz : z ∈ (extChartAt I₀ q).target) (X Y Z : E) :
    fderiv ℝ (inFrameForm ωg q) z X Y Z - fderiv ℝ (inFrameForm ωg q) z Y X Z +
      fderiv ℝ (inFrameForm ωg q) z Z X Y = 0 := by
  let A := (background ωg).inChartAt q
  have hd : DifferentiableAt ℝ (inFrameForm ωg q) z :=
    ((hw.1 q).contDiffAt (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A z := by
    unfold A
    rw [show (background ωg).inChartAt q = alternating E ∘ inFrameForm ωg q from
      funext (background_chart ωg hw.2.1 q)]
    exact ((alternating_smooth E).contDiffAt.comp z ((hw.1 q).contDiffAt (extChartAt_target_mem_nhds' hz))).differentiableAt (by simp)
  have h : extDeriv A z = 0 := by
    have hz' : z ∈ interior (extChartAt I₀ q).target :=
      mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds' hz)
    unfold A
    rw [← ((background_smooth hw).of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv q hz']
    unfold Closed at hc
    rw [hc]
    ext V
    rw [RoughForm.inChartAt_apply]
    rfl
  have he := DFunLike.congr_fun h ![X,Y,Z]
  have hv (v : Fin 2 → E) (B : E) : fderiv ℝ (fun x => A x v) z B =
      fderiv ℝ (inFrameForm ωg q) z B (v 0) (v 1) := by
    have he' (x) : A x v = inFrameForm ωg q x (v 0) (v 1) := by
      rw [show A x = _ from background_chart ωg hw.2.1 q x]
      exact alternating_apply _ (form_skew hw q x) v
    simp_rw [he']
    erw [((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (v 0) z)).clm_apply
      (hasFDerivAt_const (v 1) z)).fderiv]
    simp
  rw [extDeriv_apply hA,Fin.sum_univ_three,hv,hv,hv] at he
  simp only [Fin.val_zero,pow_zero,Fin.val_one,pow_one,one_smul,neg_smul] at he
  change fderiv ℝ (inFrameForm ωg q) z X Y Z + -fderiv ℝ (inFrameForm ωg q) z Y X Z +
    (-1:ℤ) ^ 2 • fderiv ℝ (inFrameForm ωg q) z Z X Y = 0 at he
  simpa only [neg_one_sq,one_smul,sub_eq_add_neg] using he

end MAKH.LocalPotential
