module

public import MAKH.CTWHolderChartComp

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ≥0}

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {ι : Type*} {p : ι → M} {K : ι → Set E}
local notation "I₀" => 𝓘(ℝ,E)

/-- A cover-wise Hölder Hessian remains Hölder in any chart.
The neighborhood is independent of the function and its constants. -/
theorem holder_chart (hK : CoordinateCover p K) (hα : 0 < α) (hα' : α < 1) (x : M) :
    ∃ U ∈ 𝓝 (chartAt E x x), ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 f →
      (∀ i, ∃ L, HolderOnWith L α (fderiv ℝ (fderiv ℝ (localPotential E f (p i))))
        (interior (K i))) →
      ∃ L, HolderOnWith L α (fderiv ℝ (fderiv ℝ (localPotential E f x))) U := by
  obtain ⟨i,hi,hix⟩ := hK.2.2.2 x
  let z := chartAt E x x
  let T := changeChart E x (p i)
  have hz : z ∈ (extChartAt I₀ x).target := by
    simp [mfld_simps,z]
  have hp : (extChartAt I₀ x).symm z ∈ (chartAt E (p i)).source := by
    change (chartAt E x).symm (chartAt E x x) ∈ _
    rwa [(chartAt E x).left_inv (mem_chart_source E x)]
  have he : T z ∈ interior (K i) := by
    change chartAt E (p i) ((chartAt E x).symm (chartAt E x x)) ∈ _
    rwa [(chartAt E x).left_inv (mem_chart_source E x)]
  have hc : ContinuousAt T z := (change_smooth x (p i) hz hp).continuousAt
  have hs := (change_near x (p i) hz hp).and
    (hc.eventually (isOpen_interior.eventually_mem he))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let U := closedBall z r
  have hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y :=
    fun y hy => change_smooth x (p i) (hr' hy).1.1 (hr' hy).1.2
  refine ⟨U,closedBall_mem_nhds _ hr,?_⟩
  intro f hf hH
  obtain ⟨L,hL⟩ := hH i
  let F := localPotential E f (p i)
  have hF : ∀ y ∈ U, ContDiffAt ℝ 2 F (T y) := by
    have ho : IsOpen (extChartAt I₀ (p i)).target := by
      simpa [mfld_simps] using (chartAt E (p i)).open_target
    intro y hy
    exact ho.contDiffOn_iff.mp (potential_smoothOn hf (p i) (by simp [mfld_simps]))
      (change_target x (p i) (hr' hy).1.2)
  obtain ⟨C,hC⟩ := holder_chart_comp (isCompact_closedBall _ _) (convex_closedBall _ _)
    hα hα'.le hT hF (hL.mono (image_subset_iff.mpr fun _ hy => (hr' hy).2))
  have heq (y) (hy : y ∈ U) : fderiv ℝ (fderiv ℝ (localPotential E f x)) y =
      fderiv ℝ (fderiv ℝ (F ∘ T)) y := by
    have he' : localPotential E f x =ᶠ[𝓝 y] (F ∘ T) :=
      (change_inverse x (p i) (hr' hy).1.1 (hr' hy).1.2).symm.fun_comp f
    exact (he'.fderiv (𝕜:=ℝ)).fderiv_eq
  refine ⟨C,HolderOnWith.of_dist_le ?_⟩
  intro y hy w hw
  rw [heq y hy,heq w hw]
  exact hC.dist_le hy hw

end MAKH.CTW
