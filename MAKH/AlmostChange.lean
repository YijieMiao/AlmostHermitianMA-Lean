module

public import MAKH.AlmostComparison
public import MAKH.StrongLocal
public import MAKH.LeviLimitAH

@[expose] public section

/-! Moving from one center chart to another. All comparisons of tangent
vectors below occur at equal base points in the overlap. -/

noncomputable section
open Bundle Filter Topology Matrix Metric Set
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Riemannian MAKH.Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M}

def changeChart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M] (p q : M) : E → E :=
  extChartAt 𝓘(ℝ,E) q ∘ (extChartAt 𝓘(ℝ,E) p).symm

variable (p q : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target)
    (hq : (extChartAt 𝓘(ℝ,E) p).symm z ∈ (chartAt E q).source)

include hz hq

theorem change_smooth : ContDiffAt ℝ ∞ (changeChart E p q) z := by
  have hs := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hz).contMDiffAt
    (by simp [mfld_simps])
  exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) hq).comp z hs).contDiffAt

omit [IsManifold 𝓘(ℝ, E) ∞ M] hz in
theorem change_target : changeChart E p q z ∈ (extChartAt 𝓘(ℝ,E) q).target :=
  (extChartAt 𝓘(ℝ,E) q).map_source (by simpa [mfld_simps] using hq)

theorem change_near :
    ∀ᶠ y in 𝓝 z, y ∈ (extChartAt 𝓘(ℝ,E) p).target ∧
      (extChartAt 𝓘(ℝ,E) p).symm y ∈ (chartAt E q).source := by
  have hs := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hz).contMDiffAt
    (by simp [mfld_simps])
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  filter_upwards [ho.mem_nhds hz,hs.continuousAt ((chartAt E q).open_source.mem_nhds hq)] with t ht hs
  exact ⟨ht,hs⟩

theorem change_inverse :
    (extChartAt 𝓘(ℝ,E) q).symm ∘ changeChart E p q =ᶠ[𝓝 z]
      (extChartAt 𝓘(ℝ,E) p).symm := by
  filter_upwards [change_near p q hz hq] with t ht
  exact (extChartAt 𝓘(ℝ,E) q).left_inv (by simpa [mfld_simps] using ht.2)

theorem tangent_change (X : E) :
    (chartTangent q (changeChart E p q z) (fderiv ℝ (changeChart E p q) z X) : E) =
      (chartTangent p z X : E) := by
  have hs := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) q
    (change_target p q hq)).contMDiffAt (by simp [mfld_simps])
  have hd := (contMDiffAt_iff_contDiffAt.mpr (change_smooth p q hz hq)).mdifferentiableAt
    (by simp)
  have he := (change_inverse p q hz hq).mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp z (hs.mdifferentiableAt (by simp)) hd, mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he X

theorem change_injective : Function.Injective (fderiv ℝ (changeChart E p q) z) := by
  intro x y h
  apply (chartTangent_invertible p hz).injective
  rw [← tangent_change p q hz hq,← tangent_change p q hz hq,h]

theorem change_intertwines (J : EndField E M) (X : E) :
    fderiv ℝ (changeChart E p q) z (inFrame J p z X) =
      inFrame J q (changeChart E p q z) (fderiv ℝ (changeChart E p q) z X) := by
  have ht := change_target p q hq
  apply (chartTangent_invertible q ht).injective
  rw [frame_intertwines J q ht]
  let j : M → E → E := fun x v => J x v
  change (chartTangent q _ (fderiv ℝ (changeChart E p q) z (inFrame J p z X)) : E) =
    j ((extChartAt 𝓘(ℝ,E) q).symm (changeChart E p q z))
      (chartTangent q _ (fderiv ℝ (changeChart E p q) z X))
  have he := (change_inverse p q hz hq).self_of_nhds
  rw [Function.comp_apply] at he
  rw [tangent_change p q hz hq,tangent_change p q hz hq,he,frame_intertwines J p hz]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem change_form (ωg : TwoField E M) (X Y : E) :
    inFrameForm ωg p z X Y =
    inFrameForm ωg q (changeChart E p q z) (fderiv ℝ (changeChart E p q) z X)
      (fderiv ℝ (changeChart E p q) z Y) := by
  let w : M → E → E → ℝ := fun x v u => ωg x v u
  change w _ (chartTangent p z X) (chartTangent p z Y) =
    w ((extChartAt 𝓘(ℝ,E) q).symm (changeChart E p q z))
      (chartTangent q _ (fderiv ℝ (changeChart E p q) z X))
      (chartTangent q _ (fderiv ℝ (changeChart E p q) z Y))
  have he := (change_inverse p q hz hq).self_of_nhds
  rw [Function.comp_apply] at he
  rw [tangent_change p q hz hq,tangent_change p q hz hq,he]


omit hz hq [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem germ_hessian {u v : E → ℝ} (I : E → E →L[ℝ] E) (he : u =ᶠ[𝓝 z] v)
    (X Y : E) : Chart.complexHessian I u z X Y = Chart.complexHessian I v z X Y := by
  have h : Chart.dc I u =ᶠ[𝓝 z] Chart.dc I v := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with t ht
    rw [Chart.dc, Chart.dc,ht]
  simp only [Chart.complexHessian,Chart.type11,Chart.ddc,h.fderiv_eq]

theorem change_potential {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ)
    (hJ : IsComplexField J) (ωg : TwoField E M) (X Y : E) :
    localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z X Y =
      localForm (inFrame J q) (inFrameForm ωg q) (localPotential E φ q) (changeChart E p q z)
        (fderiv ℝ (changeChart E p q) z X) (fderiv ℝ (changeChart E p q) z Y) := by
  have ht := change_target p q hq
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) q).target := by
    simpa [mfld_simps] using (chartAt E q).open_target
  have hc : ContDiffAt ℝ 2 (localPotential E φ q) (changeChart E p q z) :=
    ho.contDiffOn_iff.mp (potential_smoothOn hφ q (by simp [mfld_simps])) ht
  have hj := (ho.contDiffOn_iff.mp (hJ.1 q) ht).differentiableAt (by simp)
  have he : localPotential E φ p =ᶠ[𝓝 z] (localPotential E φ q ∘ changeChart E p q) :=
    (change_inverse p q hz hq).symm.fun_comp φ
  rw [localForm_apply,localForm_apply,change_form p q hz hq, germ_hessian _ he]
  apply congrArg (_ + ·)
  exact Chart.complexHessian_transition ((change_smooth p q hz hq).of_le (by simp)) hc hj
    ((change_near p q hz hq).mono fun _ h => change_intertwines p q h.1 h.2 J) X Y

end MAKH.AH
