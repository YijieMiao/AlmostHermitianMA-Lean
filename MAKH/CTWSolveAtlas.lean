module

public import MAKH.CTWSolveSmooth
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold ENNReal

namespace MAKH.CTW
open SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [BorelSpace M] in
/-- A locally smooth representative of an almost-everywhere class on a
compact manifold glues uniquely on every open overlap. -/
theorem smooth_of_local {μ : Measure M} [μ.IsOpenPosMeasure] (f : M → ℝ)
    (h : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ g : M → ℝ,
      ContMDiffOn I₀ 𝓘(ℝ) ∞ g U ∧ f =ᵐ[μ.restrict U] g) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, f =ᵐ[μ] v := by
  choose U ho hm g hg ha using h
  let G := fun y => g y y
  have he (p : M) : EqOn G (g p) (U p) := by
    intro y hy
    exact Measure.eqOn_open_of_ae_eq (μ:=μ) (f:=g y) (g:=g p)
      ((EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (ha y))).trans (ae_restrict_of_ae_restrict_of_subset inter_subset_right (ha p)))
      ((ho y).inter (ho p)) ((hg y).continuousOn.mono inter_subset_left)
      ((hg p).continuousOn.mono inter_subset_right) ⟨hm y,hy⟩
  have hs : ContMDiff I₀ 𝓘(ℝ) ∞ G := by
    intro p
    have hn := (ho p).mem_nhds (hm p)
    exact ((hg p p (hm p)).contMDiffAt hn).congr_of_eventuallyEq
      ((show ∀ᶠ q in 𝓝 p, q ∈ U p from hn).mono fun _ hq => he p hq)
  have hcov : univ ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p,hm p⟩
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨⟨G,hs⟩,?_⟩
  have ha' : ∀ᵐ y ∂μ, ∀ p : s, y ∈ U p → f y = g p y :=
    ae_all_iff.mpr fun p => ae_imp_of_ae_restrict (ha p)
  filter_upwards [ha'] with y hy
  obtain ⟨p,hp,hy'⟩ := mem_iUnion₂.mp (hc (mem_univ y))
  exact (hy ⟨p,hp⟩ hy').trans (he p hy').symm

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "μ₀" => riemannianVolume I₀ M
local notation "F₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Transfer an almost-everywhere identity from the coordinate ball to
Riemannian volume, including the Haar normalizing factor of the chosen frame. -/
theorem local_smooth_of_chart (u : SobolevH1 I₀ M) (p : M) (L : E ≃L[ℝ] F₀)
    (hL : QuasiMeasurePreserving L (Module.finBasis ℝ E).addHaar volume)
    {Ω : Set F₀} (ho : IsOpen Ω) (hp : L (extChartAt I₀ p p) ∈ Ω)
    (ht : MapsTo L.symm Ω (extChartAt I₀ p).target)
    {g : F₀ → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (he : (fun y => toLp u ((extChartAt I₀ p).symm (L.symm y))) =ᵐ[volume.restrict Ω] g) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ v : M → ℝ,
      ContMDiffOn I₀ 𝓘(ℝ) ∞ v U ∧ toLp u =ᵐ[(μ₀).restrict U] v := by
  let B := L ⁻¹' Ω
  have hb : IsOpen B := ho.preimage L.continuous
  have hbt : B ⊆ (extChartAt I₀ p).target := by
    intro y hy
    simpa only [L.symm_apply_apply] using ht (show L y ∈ Ω from hy)
  let U := (extChartAt I₀ p).source ∩ (extChartAt I₀ p) ⁻¹' B
  have hU : IsOpen U := by
    unfold U
    rw [extChartAt_source]
    exact (chartAt E p).isOpen_inter_preimage hb
  let v := g ∘ L ∘ (chartAt E p)
  have hv : ContMDiffOn I₀ 𝓘(ℝ) ∞ v U := by
    apply hg.contMDiffOn.comp _ (show MapsTo (L ∘ (chartAt E p)) U Ω from fun _ hx => hx.2)
    exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart.mono (by unfold U; rw [extChartAt_source]; exact inter_subset_left))
  refine ⟨U,hU,⟨mem_extChartAt_source p,hp⟩,v,hv,?_⟩
  let q := fun x => ‖toLp u x - v x‖ₑ
  have hq : AEMeasurable q ((μ₀).restrict U) :=
    (((Lp.aestronglyMeasurable (toLp u)).aemeasurable.restrict).sub (hv.continuousOn.aemeasurable hU.measurableSet)).eNorm
  have hz : (∫⁻ x in U, q x ∂μ₀) = 0 := by
    unfold U
    rw [setLIntegral_riemannianVolume_inter_preimage p hb hbt]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem hb.measurableSet,
      ae_restrict_of_ae (hL.ae (ae_imp_of_ae_restrict he))] with y hy h
    have he' := h hy
    simp only [L.symm_apply_apply] at he'
    have hv' : v ((extChartAt I₀ p).symm y) = g (L y) := by
      change g (L (extChartAt I₀ p ((extChartAt I₀ p).symm y))) = _
      rw [(extChartAt I₀ p).right_inv (hbt hy)]
    simp only [q,he',hv',sub_self,eNorm_zero,mul_zero]
  filter_upwards [(lintegral_eq_zero_iff' hq).mp hz] with x hx
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)

end MAKH.CTW
