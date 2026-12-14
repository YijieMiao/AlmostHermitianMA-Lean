module

public import MAKH.TraceForwardJet

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- First derivatives transform by the derivative of the inverse chart. -/
theorem chart_deriv {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M)
    {z : V} (hz : z ∈ (extChartAt I₀ p).target) (X : V) :
    fderiv ℝ (localPotential V φ p) z X =
      mvfderiv I₀ φ ((extChartAt I₀ p).symm z) (chartTangent p z X) := by
  let q := (extChartAt I₀ p).symm z
  let F := changeChart V p q
  have hq : (extChartAt I₀ p).symm z ∈ (chartAt V q).source := mem_chart_source V q
  have hu : ContDiffAt ℝ 2 (localPotential V φ q) (F z) :=
    (chartAt V q).open_target.contDiffOn_iff.mp (potential_smoothOn hφ q subset_rfl)
      (mem_chart_target V q)
  have he : localPotential V φ p =ᶠ[𝓝 z] localPotential V φ q ∘ F :=
    (change_inverse p q hz hq).symm.fun_comp φ
  have hA (u) : fderiv ℝ F z u = (chartTangent p z u : V) := change_center_fderiv p z hz u
  rw [he.fderiv_eq,fderiv_comp z (hu.differentiableAt (by simp))
    ((change_smooth p q hz hq).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,hA]
  exact (chart_jet hφ (chartTangent p z X)).1.symm.trans (along_geodesic hφ _).1

/-- Bounds in both directions on each compact chart set, including the connection. -/
theorem chart_bounds (p : M) {K : Set V} (hK : IsCompact K)
    (hsub : K ⊆ (extChartAt I₀ p).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖Chart.christoffel (chartMetric p) z‖ ≤ C ∧
      (∀ X : V, ‖X‖ = 1 → ‖chartTangent p z X‖ ≤ C) ∧
      (∀ X : V, ‖chartTangent p z X‖ = 1 → ‖X‖ ≤ C) := by
  let S := K ×ˢ sphere (0:V) 1
  let N (t : V × V) := Real.sqrt (chartMetric p t.1 t.2 t.2)
  have hg := chartMetric_isChartMetric (E:=V) p
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (f:=Chart.christoffel (chartMetric p)) (hg.christoffel_smooth.continuousOn.mono hsub)
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hn : ContinuousOn N S := by
    have hgc : ContinuousOn (fun t : V × V => chartMetric p t.1) S :=
      hg.2.1.continuousOn.comp continuous_fst.continuousOn fun _ ht => hsub ht.1
    exact ((hgc.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn).sqrt
  have hpos (t) (ht : t ∈ S) : N t ≠ 0 := by
    apply (Real.sqrt_pos.mpr (hg.2.2.2 _ (hsub ht.1) _ ?_)).ne'
    exact norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ht.2]; norm_num)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hn
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn (hn.inv₀ hpos)
  let C := max 1 (max A (max B D))
  refine ⟨C,lt_max_of_lt_left zero_lt_one,fun z hz ↦ ⟨(hA z hz).trans
    ((le_max_left _ _).trans (le_max_right _ _)),?_,?_⟩⟩
  · intro X hX
    have h := hB (z,X) ⟨hz,mem_sphere_zero_iff_norm.mpr hX⟩
    simp only [N,chart_norm,Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  intro X hX
  have hne : X ≠ 0 := by intro hh; rw [hh,map_zero,norm_zero] at hX;exact zero_ne_one hX
  have hu : ‖X‖⁻¹ • X ∈ sphere (0:V) 1 := by simp [norm_smul,hne]
  have h := hD (z,‖X‖⁻¹ • X) ⟨hz,hu⟩
  simp only [N,chart_norm,Pi.inv_apply] at h
  rw [map_smul,norm_smul,hX,mul_one] at h
  simp only [norm_inv,inv_inv,Real.norm_of_nonneg (norm_nonneg _)] at h
  exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end MAKH.TraceForward
