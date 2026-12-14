module

public import MAKH.KahlerMassHolomorphic

@[expose] public section
noncomputable section

open Bundle Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J : EndField E M}

local notation "I₀" => 𝓘(ℝ,E)

/-- Local charts from the actual manifold into a normed space, stated
through complex linearity of their manifold differential. No condition
on the real coordinate representatives of J occurs in these chart data. -/
theorem nijenhuis_zero_of_atlas (hj : IsComplexField J)
    (h : ∀ p : M, ∃ (F : M → V) (j₀ : V →L[ℝ] V),
      Function.Injective (mvfderiv I₀ F p) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ 𝓘(ℝ,V) 2 F q ∧
        ∀ X, mvfderiv I₀ F q (J q X) = j₀ (mvfderiv I₀ F q X)) :
    NijenhuisZero J := by
  apply nijenhuis_zero_of_holomorphic (V:=V) hj
  intro p
  obtain ⟨F,j₀,hi,hf⟩ := h p
  let e := extChartAt I₀ p
  have hd (z) (hz : z ∈ e.target) : ContMDiffAt I₀ I₀ 2 e.symm z :=
    (contMDiffOn_extChartAt_symm (n:=2) p).contMDiffAt (extChartAt_target_mem_nhds' hz)
  have hp : e p ∈ e.target := mem_of_mem_nhds (extChartAt_target_mem_nhds (I:=I₀) p)
  have he : e.symm (e p) = p := extChartAt_to_inv p
  have hc : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [he] using (hd (e p) hp).continuousAt.tendsto
  have hD (z) (hz : z ∈ e.target) (hu : ContMDiffAt I₀ 𝓘(ℝ,V) 2 F (e.symm z)) (X : E) :
      fderiv ℝ (F ∘ e.symm) z X = mvfderiv I₀ F (e.symm z) (chartTangent p z X) := by
    have h₁ := mvfderiv_comp_apply z (hu.mdifferentiableAt (by simp))
      ((hd z hz).mdifferentiableAt (by simp)) X
    rw [mvfderiv_eq_fderiv] at h₁
    exact h₁
  have hu := (hc.eventually hf).self_of_nhds.1
  refine ⟨F ∘ e.symm,j₀,contMDiffAt_iff_contDiffAt.mp (hu.comp _ (hd _ hp)),?_,?_⟩
  · have hi' : Function.Injective (mvfderiv I₀ F (e.symm (e p))) := by rw [he]; exact hi
    intro X Y hh
    change fderiv ℝ (F ∘ e.symm) (e p) X = fderiv ℝ (F ∘ e.symm) (e p) Y at hh
    rw [hD _ hp hu, hD _ hp hu] at hh
    exact (chartTangent_invertible p hp).injective (hi' hh)
  · filter_upwards [hc.eventually hf,extChartAt_target_mem_nhds (I:=I₀) p] with z hz ht
    intro X
    rw [hD z ht hz.1,hD z ht hz.1,frame_intertwines J p ht]
    exact hz.2 _

end MAKH.KahlerMass
