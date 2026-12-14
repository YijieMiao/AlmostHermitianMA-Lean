module

public import MAKH.CTWSolveContinuous

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Manifold ContDiff
namespace MAKH.CTW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem local_param_smooth (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (hx : L.symm x ∈ (extChartAt I₀ p).target) :
    ContMDiffAt 𝓘(ℝ,F₀) I₀ ∞ (fun z => (extChartAt I₀ p).symm (L.symm z)) x := by
  have hy : L.symm x ∈ (chartAt E p).target := by simpa [mfld_simps] using hx
  have hh : ContMDiffAt I₀ I₀ ∞ (chartAt E p).symm (L.symm x) :=
    (contMDiffOn_chart_symm (L.symm x) hy).contMDiffAt ((chartAt E p).open_target.mem_nhds hy)
  exact hh.comp x (L.symm.toContinuousLinearMap.contMDiff x)

/-- Realize a smooth coordinate test germ by a smooth scalar on the entire
manifold. The chart need not be centred at the testing point. -/
theorem local_test_germ (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (hx : L.symm x ∈ (extChartAt I₀ p).target) {u : F₀ → ℝ} (h : ContDiff ℝ ∞ u) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, (fun z => v ((extChartAt I₀ p).symm (L.symm z))) =ᶠ[𝓝 x] u := by
  let q := fun z => (extChartAt I₀ p).symm (L.symm z)
  have hy : q x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt I₀ p).map_target hx
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I₀) (q x)).mem_iff.mp
    ((chartAt E p).open_source.mem_nhds hy)
  let f := u ∘ L ∘ chartAt E p
  have hf : ContMDiffOn I₀ 𝓘(ℝ) ∞ f (chartAt E p).source :=
    h.contMDiff.comp_contMDiffOn (L.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      contMDiffOn_chart)
  have hv : ContMDiff I₀ 𝓘(ℝ) ∞ (fun z => b z • f z) := by
    refine contMDiff_of_tsupport fun z hz => ?_
    have hs := hb (tsupport_smul_subset_left b f hz)
    exact b.contMDiffAt.smul ((hf z hs).contMDiffAt ((chartAt E p).open_source.mem_nhds hs))
  refine ⟨⟨_,hv⟩,?_⟩
  have hq : ContinuousAt q x := (local_param_smooth p L x hx).continuousAt
  have hxt : L.symm x ∈ (chartAt E p).target := by simpa [mfld_simps] using hx
  filter_upwards [hq.eventually b.eventuallyEq_one,
    L.symm.continuous.continuousAt.eventually ((chartAt E p).open_target.eventually_mem hxt)]
    with z hz hz'
  change b (q z) = 1 at hz
  change b (q z) • u (L ((chartAt E p) ((chartAt E p).symm (L.symm z)))) = u z
  rw [hz, one_smul, (chartAt E p).right_inv hz', L.apply_symm_apply]

end MAKH.CTW
