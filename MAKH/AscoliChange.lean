module

public import MAKH.AscoliChart

@[expose] public section

/-! Transport of derivative convergence from a finite atlas to each center
chart. A second derivative does not transform like a tensor. Both terms
in the second order chain rule occur below. -/

noncomputable section
open Filter Topology ContinuousLinearMap Set
open scoped Manifold ContDiff

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {F : E → E} {u : ℕ → E → ℝ} {v : E → ℝ}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- Stability of first and second derivatives under a fixed C²
precomposition. Equality of functions is only needed as germs at x. -/
theorem derivatives_change_limit {w : ℕ → E → ℝ} {z : E → ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hu : ∀ i, ContDiffAt ℝ 2 (u i) (F x))
    (hv : ContDiffAt ℝ 2 v (F x))
    (hw : ∀ i, w i =ᶠ[𝓝 x] u i ∘ F) (hz : z =ᶠ[𝓝 x] v ∘ F)
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (u i) (F x)) atTop (𝓝 (fderiv ℝ v (F x))))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) (F x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) (F x)))) :
    Tendsto (fun i ↦ fderiv ℝ (w i) x) atTop (𝓝 (fderiv ℝ z x)) ∧
    Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (w i)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ z) x)) := by
  let A := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  let T (j : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) :=
    (compL ℝ E E ℝ j.1).comp H + ((compL ℝ E E ℝ).flip A).comp (j.2.comp A)
  have hT : Continuous T := by
    unfold T
    exact (((compL ℝ E E ℝ).continuous.comp continuous_fst).clm_comp continuous_const).add
      (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const))
  have hA : Continuous (fun l : E →L[ℝ] ℝ ↦ l.comp A) :=
    continuous_id.clm_comp continuous_const
  have dF := hF.differentiableAt (by simp)
  have ddF := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have he {f g : E → ℝ} (hf : ContDiffAt ℝ 2 f (F x)) (hg : g =ᶠ[𝓝 x] f ∘ F) :
      fderiv ℝ g x = (fderiv ℝ f (F x)).comp A ∧
      fderiv ℝ (fderiv ℝ g) x = T (fderiv ℝ f (F x),fderiv ℝ (fderiv ℝ f) (F x)) := by
    have ddf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one
    have eg : fderiv ℝ g =ᶠ[𝓝 x]
        (fun t ↦ ((fderiv ℝ f ∘ F) t).comp (fderiv ℝ F t)) := by
      filter_upwards [hg.fderiv (𝕜 := ℝ),hF.eventually (by simp),
        dF.continuousAt.tendsto.eventually (hf.eventually (by simp))] with t ht hF' hf'
      rw [ht,fderiv_comp t (hf'.differentiableAt (by simp)) (hF'.differentiableAt (by simp))]
      rfl
    refine ⟨eg.self_of_nhds,?_⟩
    rw [eg.fderiv_eq,fderiv_clm_comp (ddf.comp x dF) ddF,fderiv_comp x ddf dF]
    rfl
  constructor
  · simp_rw [fun i ↦ (he (hu i) (hw i)).1,(he hv hz).1]
    exact (hA.tendsto _).comp h₁
  · simp_rw [fun i ↦ (he (hu i) (hw i)).2,(he hv hz).2]
    exact (hT.tendsto _).comp (h₁.prodMk_nhds h₂)

end MAKH.Chart

namespace MAKH.AH

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}

/-- Derivative convergence at every chart center from convergence only on
the chosen cover. No uniform comparison of the entire atlas is needed. -/
theorem ChartConvergence.center (h : ChartConvergence p K φ ψ)
    (hK : CoordinateCover p K) (hs : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (φ i))
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) (x : M) :
    Tendsto (fun i ↦ fderiv ℝ (localPotential E (φ i) x) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (localPotential E ψ x) (chartAt E x x))) ∧
    Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x)) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (localPotential E ψ x)) (chartAt E x x))) := by
  obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
  have hz := mem_extChartAt_target (I := 𝓘(ℝ,E)) x
  have hsrc : (extChartAt 𝓘(ℝ,E) x).symm (extChartAt 𝓘(ℝ,E) x x) ∈ (chartAt E (p a)).source := by
    simpa [mfld_simps] using ha
  have ht : changeChart E x (p a) (extChartAt 𝓘(ℝ,E) x x) ∈ interior (K a) := by
    simpa [changeChart,mfld_simps] using hx
  have hd : ContDiffAt ℝ 2 (changeChart E x (p a)) (extChartAt 𝓘(ℝ,E) x x) :=
    (change_smooth x (p a) hz hsrc).of_le (by simp)
  have he (w : M → ℝ) : localPotential E w x =ᶠ[𝓝 (extChartAt 𝓘(ℝ,E) x x)]
      (localPotential E w (p a) ∘ changeChart E x (p a)) :=
    (change_inverse x (p a) hz hsrc).symm.fun_comp w
  have hc {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 w) :=
    isOpen_interior.contDiffOn_iff.mp
      (potential_smoothOn hw (p a) (interior_subset.trans (hK.2.2.1 a))) ht
  exact Chart.derivatives_change_limit (u := fun i ↦ localPotential E (φ i) (p a))
    (w := fun i ↦ localPotential E (φ i) x) hd (fun i ↦ hc (hs i)) (hc hv)
    (fun i ↦ he _) (he _) ((h.2 a).1.tendsto_at ht) ((h.2 a).2.tendsto_at ht)

end MAKH.AH
