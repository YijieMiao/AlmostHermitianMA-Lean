module

public import MAKH.KahlerMassForm
public import MAKH.KahlerMassTensor

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 250000


open Chart

omit [IsManifold I₀ ∞ M] in
theorem derivative_J_square {I : E → E →L[ℝ] E} {x : E}
    (hj : DifferentiableAt ℝ I x) (hi : ∀ᶠ y in 𝓝 x, ∀ V : E, I y (I y V) = -V)
    (X Y : E) : fderiv ℝ I x X (I x Y) = -I x (fderiv ℝ I x X Y) := by
  have he : (fun y => I y (I y Y)) =ᶠ[𝓝 x] (fun _ => -Y) :=
    hi.mono fun _ hy => hy _
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) X
  rw [fderiv_clm_apply hj (hj.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hj (differentiableAt_const _)] at hd
  simp at hd
  apply eq_neg_of_add_eq_zero_left
  simpa [add_comm] using hd

theorem ddc_invariant {I : E → E →L[ℝ] E} {x : E} {u : E → ℝ}
    (hj : DifferentiableAt ℝ I x) (hi : ∀ᶠ y in 𝓝 x, ∀ V : E, I y (I y V) = -V)
    (hu : ContDiffAt ℝ 2 u x) (X Y : E) (hn : nijenhuis I x X Y = 0) :
    ddc I u x (I x X) (I x Y) = ddc I u x X Y := by
  have hf (U V : E) :
      fderiv ℝ (dc I u) x U V = -fderiv ℝ (fderiv ℝ u) x U (I x V) -
        fderiv ℝ u x (fderiv ℝ I x U V) := by
    simpa [realHessian,covJ] using
      covariant_dc 0 hu hj U V
  have he := hi.self_of_nhds
  have hs := hu.isSymmSndFDerivAt (by simp)
  have hn' := congrArg (fderiv ℝ u x) (congrArg (I x) hn)
  simp only [nijenhuis,map_sub,he,map_neg,map_zero] at hn'
  rw [ddc,ddc,hf,hf,hf,hf,he,he,derivative_J_square hj hi,derivative_J_square hj hi]
  simp only [map_neg]
  linarith only [hn',hs (I x X) Y,hs (I x Y) X]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

theorem deformed_apply (hj : IsComplexField J) (hn : NijenhuisZero J)
    (hw : IsPositiveForm J ωg) (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (x : M) (X Y : E) :
    deformed ωg J φ x ![X,Y] = potentialForm φ (inFrame J) (atCenter ωg) x X Y := by
  let z := extChartAt I₀ x x
  have hu : ContDiffAt ℝ 2 (localPotential E φ x) z :=
    (potential_smoothOn hφ x (by simp [mfld_simps] :
      (extChartAt I₀ x).target ⊆ (chartAt E x).target)).contDiffAt (extChartAt_target_mem_nhds x)
  have hJ := ((hj.1 x).contDiffAt (extChartAt_target_mem_nhds x)).differentiableAt (by simp)
  have hi : ∀ᶠ y in 𝓝 z, ∀ V, inFrame J x y (inFrame J x y V) = -V := by
    filter_upwards [extChartAt_target_mem_nhds x] with y hy
    exact frame_square hj x hy
  have he := ddc_invariant hJ hi hu X Y (hn x X Y)
  change background ωg x ![X,Y] + (1/2:ℝ) * mextDeriv (dC J φ) x ![X,Y] = _
  rw [potentialForm_apply,background_at_center hw,ddC_chart hj hφ,complexHessian,type11]
  rw [show extChartAt I₀ x x = chartAt E x x from rfl] at he
  rw [he]
  ring

end MAKH.KahlerMass

