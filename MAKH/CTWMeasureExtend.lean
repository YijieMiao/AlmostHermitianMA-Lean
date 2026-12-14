module

public import MAKH.CTWSolveTransport

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace MAKH.CTW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

/-- Compactly supported tests pull back to smooth global functions after
division by the chart volume density. The extension vanishes on a whole
neighbourhood of each point outside the chart. -/
theorem extend_chart_test (p : M) (L : E ≃L[ℝ] F₀) (V : Opens F₀)
    (ht : MapsTo L.symm V (extChartAt I₀ p).target) (φ : 𝓓(V, ℝ)) (c : ℝ) :
    ∃ ψ : C^∞⟮I₀,M; ℝ⟯, (∀ q ∉ (chartAt E p).source, ψ q = 0) ∧
      ∀ q ∈ (chartAt E p).source,
        chartVolumeDensity (I := I₀) p q * ψ q = c * φ (L (extChartAt I₀ p q)) := by
  let a := extChartAt I₀ p
  let S := (chartAt E p).source
  let K := (a.symm ∘ L.symm) '' tsupport φ
  let d := chartVolumeDensity (I := I₀) p
  let f : M → ℝ := fun q ↦ c * φ (L (a q)) / d q
  have hS : S = a.source := by simp [S,a]
  have hK : IsCompact K :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I:=I₀) p).comp L.symm.continuous.continuousOn
        (ht.mono_left φ.tsupport_subset))
  have hs : K ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hS]
    exact a.map_target (ht (φ.tsupport_subset hz))
  have hpos (q : M) (hq : q ∈ S) : 0 < d q :=
    chartVolumeDensity_pos p (by simpa [S] using hq)
  have h : ContMDiff I₀ 𝓘(ℝ) ∞ (S.indicator f) := by
    intro q
    by_cases hq : q ∈ S
    · have : IsManifold I₀ (∞ + 1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
      have hd : ContMDiffOn I₀ 𝓘(ℝ) ∞ d S := by
        simpa [d,S] using (contMDiffOn_chartVolumeDensity (I:=I₀) (n:=∞) p)
      have he : ContMDiffAt I₀ 𝓘(ℝ,F₀) ∞ (L ∘ a) q :=
        L.contDiff.contMDiff.contMDiffAt.comp q (contMDiffAt_extChartAt' hq)
      have hf : ContMDiffAt I₀ 𝓘(ℝ) ∞ f q :=
        (contMDiffAt_const.mul (φ.contDiff.contMDiff.contMDiffAt.comp q he)).div₀
          (hd.contMDiffAt ((chartAt E p).open_source.mem_nhds hq)) (hpos q hq).ne'
      apply hf.congr_of_eventuallyEq
      filter_upwards [(chartAt E p).open_source.mem_nhds hq] with r hr
      exact indicator_of_mem hr _
    · apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show q ∈ Kᶜ from mt (@hs q) hq)]
        with r hr
      by_cases h : r ∈ S
      · have hn : L (a r) ∉ tsupport φ := by
          intro hm
          exact hr ⟨_,hm,by rw [Function.comp_apply,L.symm_apply_apply,a.left_inv (hS ▸ h)]⟩
        rw [indicator_of_mem h]
        simp [f,image_eq_zero_of_notMem_tsupport hn]
      · exact indicator_of_notMem h _
  refine ⟨⟨S.indicator f,h⟩,fun q hq ↦ indicator_of_notMem hq _,?_⟩
  intro q hq
  change d q * S.indicator f q = c * φ (L (a q))
  rw [indicator_of_mem hq]
  exact mul_div_cancel₀ _ (hpos q hq).ne'

end MAKH.CTW
