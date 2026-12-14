module

public import MAKH.MaxBaseDrift
public import MAKH.TwoPointTransfer

@[expose] public section
noncomputable section
open Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)


set_option maxHeartbeats 1000000 in
theorem driftMap_smooth (J : EndField E M) (hJ : IsComplexField J) (p : M) :
    ContDiffOn ℝ ∞ (fun z : E => Chart.driftMap
      (Chart.christoffel (chartMetric p) z) (inFrame J p) z) (extChartAt I₀ p).target := by
  let G := Chart.christoffel (chartMetric (E:=E) p)
  let j := inFrame J p
  have hg := chartMetric_isChartMetric (E:=E) p
  apply contDiffOn_clm_apply.mpr
  intro X
  apply contDiffOn_clm_apply.mpr
  intro Y
  rw [hg.1.contDiffOn_iff]
  intro z hz
  have hΓ : ContDiffAt ℝ ∞ G z :=
    hg.1.contDiffOn_iff.mp hg.christoffel_smooth hz
  have hj : ContDiffAt ℝ ∞ j z := hg.1.contDiffOn_iff.mp (hJ.1 p) hz
  have hd := hj.fderiv_right (m:=∞) (by simp)
  have hc (u v : E → E) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
      ContDiffAt ℝ ∞ (fun y => Chart.covJ (G y) j y (u y) (v y)) z :=
    (((hd.clm_apply hu).clm_apply hv).add
      ((hΓ.clm_apply hu).clm_apply (hj.clm_apply hv))).sub
      (hj.clm_apply ((hΓ.clm_apply hu).clm_apply hv))
  exact (hc (fun y => j y X) (fun _ => Y) (hj.clm_apply contDiffAt_const) contDiffAt_const).sub
    (hc (fun _ => X) (fun y => j y Y) contDiffAt_const (hj.clm_apply contDiffAt_const))

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M]
    [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem chart_norm (p : M) (z X : E) :
    √(chartMetric p z X X) = ‖chartTangent p z X‖ := by
  rw [chartMetric_apply,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1800000 in
theorem ratio_bound (J : EndField E M) (hJ : IsComplexField J) (p : M) {S : Set E}
    (hS : IsCompact S) (hs : S ⊆ (extChartAt I₀ p).target) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z ∈ S, ∀ X Y : E,
      ‖chartTangent p z (Chart.driftMap (Chart.christoffel (chartMetric p) z)
        (inFrame J p) z X Y)‖ ≤ H * ‖chartTangent p z X‖ * ‖chartTangent p z Y‖ := by
  let D (z : E) := Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  let K := S ×ˢ (sphere (0:E) 1 ×ˢ sphere (0:E) 1)
  let g := chartMetric (E:=E) p
  let N (z X : E) := √(g z X X)
  let F (t : E × E × E) := N t.1 (D t.1 t.2.1 t.2.2) / (N t.1 t.2.1 * N t.1 t.2.2)
  have hg := chartMetric_isChartMetric (E:=E) p
  have hn (z) (hz : z ∈ S) (v : E) (hv : v ∈ sphere (0:E) 1) : 0 < N z v := by
    refine Real.sqrt_pos.mpr (hg.2.2.2 _ (hs hz) _ ?_)
    exact norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)
  have hgc : ContinuousOn (fun t : E × E × E => g t.1) K :=
    hg.2.1.continuousOn.comp continuous_fst.continuousOn fun _ ht => hs ht.1
  have hdc : ContinuousOn (fun t : E × E × E => D t.1) K :=
    (driftMap_smooth J hJ p).continuousOn.comp continuous_fst.continuousOn
      fun _ ht => hs ht.1
  have h1 : ContinuousOn (fun t : E × E × E => t.2.1) K :=
    (continuous_fst.comp continuous_snd).continuousOn
  have h2 : ContinuousOn (fun t : E × E × E => t.2.2) K :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hN (q : E × E × E → E) (hq : ContinuousOn q K) :
      ContinuousOn (fun t => N t.1 (q t)) K :=
    ((hgc.clm_apply hq).clm_apply hq).sqrt
  have hc : ContinuousOn F K :=
    (hN _ ((hdc.clm_apply h1).clm_apply h2)).div
      ((hN _ h1).mul (hN _ h2)) fun t ht =>
        (mul_pos (hn _ ht.1 _ ht.2.1) (hn _ ht.1 _ ht.2.2)).ne'
  let _ := FiniteDimensional.proper ℝ E
  have hk : IsCompact K := hS.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  obtain ⟨H,hH⟩ := hk.exists_bound_of_continuousOn hc
  have hh (z) (hz : z ∈ S) (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖chartTangent p z (D z a b)‖ ≤ max 0 H * ‖chartTangent p z a‖ * ‖chartTangent p z b‖ := by
    have ht : (z,a,b) ∈ K := ⟨hz,mem_sphere_zero_iff_norm.mpr ha,mem_sphere_zero_iff_norm.mpr hb⟩
    have hu : F (z,a,b) ≤ max 0 H :=
      (le_abs_self _).trans ((hH _ ht).trans (le_max_right _ _))
    have hv := (div_le_iff₀ (mul_pos (hn _ hz a ht.2.1) (hn _ hz b ht.2.2))).mp hu
    simpa only [N,g,chart_norm,←mul_assoc] using hv
  refine ⟨max 0 H,le_max_left _ _,?_⟩
  intro z hz X Y
  change ‖chartTangent p z (D z X Y)‖ ≤ _
  by_cases hx : X = 0
  · rw [hx,map_zero (D z),_root_.zero_apply,map_zero (chartTangent p z),
      norm_zero,mul_zero,zero_mul]
  by_cases hy : Y = 0
  · rw [hy,map_zero (D z X),map_zero (chartTangent p z),norm_zero,mul_zero]
  obtain ⟨a,ha,hx'⟩ : ∃ a : E, ‖a‖ = 1 ∧ X = ‖X‖ • a := by
    exact ⟨‖X‖⁻¹ • X,by simp [norm_smul,hx],(smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _).symm⟩
  obtain ⟨b,hb,hy'⟩ : ∃ b : E, ‖b‖ = 1 ∧ Y = ‖Y‖ • b := by
    exact ⟨‖Y‖⁻¹ • Y,by simp [norm_smul,hy],(smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) _).symm⟩
  have h := mul_le_mul_of_nonneg_left (hh z hz a b ha hb) (mul_nonneg (norm_nonneg X) (norm_nonneg Y))
  rw [hx',hy']
  simp only [map_smul,_root_.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  linarith only [h]

set_option maxHeartbeats 1200000 in
/-- The tensor norm is controlled in a neighborhood of each chart center. -/
theorem raw_local (J : EndField E M) (hJ : IsComplexField J) (p : M) :
    ∃ (S : Set M) (H : ℝ), IsOpen S ∧ p ∈ S ∧ ∀ x ∈ S, ∀ X Y : TangentSpace I₀ x,
      ‖TwoPoint.raw J x X Y‖ ≤ H * ‖X‖ * ‖Y‖ := by
  let _ := FiniteDimensional.proper ℝ E
  have ho := (chartMetric_isChartMetric (E:=E) p).1
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (mem_extChartAt_target p))
  obtain ⟨H,_,hH⟩ := ratio_bound J hJ p (isCompact_closedBall _ _) hr'
  let V := (chartAt E p).source ∩ (chartAt E p) ⁻¹' ball (chartAt E p p) r
  refine ⟨V,H,(chartAt E p).isOpen_inter_preimage isOpen_ball,
    ⟨mem_chart_source E p,mem_ball_self hr⟩,?_⟩
  intro x hx
  let z := extChartAt I₀ p x
  have hz : z ∈ closedBall (extChartAt I₀ p p) r := ball_subset_closedBall hx.2
  have he : (extChartAt I₀ p).symm z = x :=
    (extChartAt I₀ p).left_inv (by simpa [mfld_simps] using hx.1)
  suffices hh : ∀ X Y : TangentSpace I₀ ((extChartAt I₀ p).symm z),
      ‖TwoPoint.raw J ((extChartAt I₀ p).symm z) X Y‖ ≤ H * ‖X‖ * ‖Y‖ by
    rwa [he] at hh
  intro X Y
  obtain ⟨u,rfl⟩ := (chartTangent_invertible p (hr' hz)).surjective X
  obtain ⟨v,rfl⟩ := (chartTangent_invertible p (hr' hz)).surjective Y
  have eq := driftMap_chart J hJ p z (hr' hz) u v
  dsimp only at eq
  exact (congrArg (fun w : TangentSpace I₀ ((extChartAt I₀ p).symm z) => ‖w‖) eq).trans_le
    (hH z hz u v)

theorem uniform_raw [CompactSpace M] (J : EndField E M) (hJ : IsComplexField J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (x : M) (X Y : TangentSpace I₀ x),
      ‖TwoPoint.raw J x X Y‖ ≤ H*‖X‖*‖Y‖ := by
  choose S C ho hx hc using raw_local J hJ
  have hcov : univ ⊆ ⋃ i, S i := fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover S ho hcov
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  intro x X Y
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hu : C i ≤ max 0 D := (hD (mem_image_of_mem C hi)).trans (le_max_right _ _)
  exact (hc i x hx' X Y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (norm_nonneg _))

end MAKH.GeoPath
