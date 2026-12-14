module

public import MAKH.Almost

@[expose] public section

noncomputable section

open MAKH.AH MAKH.Intrinsic MAKH.Riemannian Bundle Module Set Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace MAKH.GeoPath

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {χ : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)

def chiPair (j : EndField E M) (χ : TwoField E M) : TwoField E M :=
  fun p ↦ ((compL ℝ _ _ ℝ).flip (j p)).comp (χ p)

omit [IsManifold I₀ ∞ M] in
theorem chi_bounded (hj : IsComplexField j) (hχ : IsPositiveForm j χ) (p : M) :
    Bornology.IsVonNBounded ℝ {v | chiPair j χ p v v < 1} := by
  obtain ⟨T,hT⟩ := exists_metric_frame (j p) (hj.2 p) (χ p) (hχ.2.1 p)
    (hχ.2.2.1 p) (hχ.2.2.2 p)
  refine ((NormedSpace.isVonNBounded_ball ℝ (TangentSpace I₀ p) 1).image
    T.toContinuousLinearMap).subset ?_
  rintro v hv
  obtain ⟨X,rfl⟩ := T.surjective v
  refine ⟨X,?_,rfl⟩
  change χ p (T X) (j p (T X)) < 1 at hv
  rw [hT,real_inner_self_eq_norm_sq] at hv
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith

omit [FiniteDimensional ℝ E] in
theorem chi_smooth (hj : IsComplexField j) (hχ : IsPositiveForm j χ) :
    ContMDiff I₀ ((I₀).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (E := fun p : M ↦
        TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ) p (chiPair j χ p)) := by
  intro p
  rw [contMDiffAt_section_iff,contMDiffAt_iff_source]
  have hr : range I₀ = univ := by simp [mfld_simps]
  rw [hr,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt]
  let a := extChartAt I₀ p
  have ho : IsOpen a.target := by simpa [a,mfld_simps] using (chartAt E p).open_target
  have hd : ContDiffOn ℝ ∞ (MAKH.Chart.metricOfForm (inFrameForm χ p) (inFrame j p))
      a.target := by
    exact ((compL ℝ E E ℝ).flip.contDiff.comp_contDiffOn (hj.1 p)).clm_comp (hχ.1 p)
  apply (ho.contDiffOn_iff.mp hd (mem_extChartAt_target p)).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I := I₀) p] with z hz
  have hs : a.symm z ∈ (chartAt E p).source := by simpa [a] using a.map_target hz
  have ht : a.symm z ∈ (trivializationAt E (TangentSpace I₀) p).baseSet := by simpa using hs
  have he : (trivializationAt E (TangentSpace I₀) p).symmL ℝ (a.symm z) =
      chartTangent p z := by
    rw [TangentBundle.symmL_trivializationAt hs,
      mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
    change mfderiv I₀ I₀ a.symm (a (a.symm z)) = _
    rw [a.right_inv hz]
    rfl
  have hid (W : E) : (trivializationAt E (TangentSpace I₀) p).symm (a.symm z) W =
      chartTangent p z W := by
    rw [← Trivialization.symmL_apply (R:=ℝ) _ ht, he]
  ext X Y
  simp only [Function.comp_apply,hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ ht ht (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_coe,id_eq,hid]
  change χ _ (chartTangent p z X) (j _ (chartTangent p z Y)) =
    χ _ (chartTangent p z X) (chartTangent p z (inFrame j p z Y))
  rw [frame_intertwines j p hz]

/-- The smooth Riemannian metric induced by an arbitrary positive real
(1,1) form on an almost complex manifold. -/
def chiMetric (hj : IsComplexField j) (hχ : IsPositiveForm j χ) :
    ContMDiffRiemannianMetric I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x) where
  inner := chiPair j χ
  symm p X Y := by
    change χ p X (j p Y) = χ p Y (j p X)
    rw [hχ.2.1, form_J_left (j p) (hj.2 p) (χ p) (hχ.2.2.1 p),neg_neg]
  pos := hχ.2.2.2
  isVonNBounded := chi_bounded hj hχ
  contMDiff := chi_smooth hj hχ

end MAKH.GeoPath
