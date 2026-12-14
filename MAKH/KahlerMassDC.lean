module

public import MAKH.LeviLimitAH
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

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
set_option maxHeartbeats 2000000


/-- First real differential of a potential in the convention of MA. -/
def dC (J : EndField E M) (φ : M → ℝ) : RoughForm I₀ M ℝ 1 :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0:Fin 1)
    (-((mvfderiv I₀ φ x).comp (J x)))

theorem dC_chart {p : M} {z : E} (hz : z ∈ (extChartAt I₀ p).target)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (J : EndField E M) :
    (dC J φ).inChartAt p z = ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1)
      (Chart.dc (inFrame J p) (localPotential E φ p) z) := by
  have hf : MDifferentiableAt 𝓘(ℝ,E) I₀ (extChartAt I₀ p).symm z :=
    ((contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt
      (extChartAt_target_mem_nhds' hz)).mdifferentiableAt (by simp)
  have he (X : E) : mvfderiv I₀ φ ((extChartAt I₀ p).symm z) (chartTangent p z X) =
      fderiv ℝ (localPotential E φ p) z X := by
    have h := mvfderiv_comp_apply z (hφ.mdifferentiable (by simp) _) hf X
    rw [mvfderiv_eq_fderiv] at h
    exact h.symm
  ext V
  rw [RoughForm.inChartAt_apply,mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
  change -mvfderiv I₀ φ ((extChartAt I₀ p).symm z)
    (J _ (chartTangent p z (V 0))) =
      -fderiv ℝ (localPotential E φ p) z (inFrame J p z (V 0))
  rw [← frame_intertwines J p hz,he]

theorem dC_smooth {r : WithTop ℕ∞} (hj : IsComplexField J)
    (hφ : ContMDiff I₀ 𝓘(ℝ) (r+1) φ) (hr : 1 ≤ r) (hr' : r ≤ ∞) :
    IsSmoothForm I₀ r (dC J φ) := by
  apply IsSmoothForm.of_contDiffWithinAt_inChartAt_self
  intro p
  let z := extChartAt I₀ p p
  have hz : z ∈ (extChartAt I₀ p).target := mem_extChartAt_target p
  have hu : ContDiffAt ℝ (r+1) (localPotential E φ p) z := by
    exact ((hφ _).comp z (((contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt
      (extChartAt_target_mem_nhds' hz)).of_le (by simpa using add_le_add_left hr' 1))).contDiffAt
  have hJ : ContDiffAt ℝ r (inFrame J p) z :=
    ((hj.1 p).contDiffAt (extChartAt_target_mem_nhds' hz)).of_le hr'
  have hd : ContDiffAt ℝ r (Chart.dc (inFrame J p) (localPotential E φ p)) z :=
    ((hu.fderiv_right le_rfl).clm_comp hJ).neg
  have ha := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ)
    (0:Fin 1)).contDiff.contDiffAt.comp z hd
  apply ContDiffAt.contDiffWithinAt
  apply ha.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' hz] with y hy
  exact dC_chart hy (hφ.of_le (show (1:WithTop ℕ∞)+1 ≤ r+1 from add_le_add_left hr _)) J

theorem ddC_chart (hj : IsComplexField J) (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    (p : M) (X Y : E) :
    mextDeriv (dC J φ) p ![X,Y] =
      Chart.ddc (inFrame J p) (localPotential E φ p) (chartAt E p p) X Y := by
  let z := extChartAt I₀ p p
  have hz : z ∈ (extChartAt I₀ p).target := mem_extChartAt_target p
  have hu : ContDiffAt ℝ 2 (localPotential E φ p) z :=
    (potential_smoothOn hφ p (by simp [mfld_simps] :
      (extChartAt I₀ p).target ⊆ (chartAt E p).target)).contDiffAt (extChartAt_target_mem_nhds' hz)
  have hJ := ((hj.1 p).contDiffAt (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have he : (dC J φ).inChartAt p =ᶠ[𝓝 z] fun y =>
      ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1)
        (Chart.dc (inFrame J p) (localPotential E φ p) y) := by
    filter_upwards [extChartAt_target_mem_nhds' hz] with y hy
    exact dC_chart hy hφ J
  have h := (dC_smooth (r:=1) hj hφ le_rfl (by simp)).inChartAt_mextDeriv_eq_extDeriv p
    (mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds' hz))
  unfold z at h hu hJ he
  rw [RoughForm.inChartAt_extChartAt_self,he.extDeriv_eq] at h
  erw [h,Chart.ddc_eq_extDeriv hu hJ]
  congr 1
  funext i
  fin_cases i <;> rfl

end MAKH.KahlerMass



