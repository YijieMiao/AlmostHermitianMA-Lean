module

public import MAKH.MollifyMetric
public import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace ENNReal
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "μ₀" => riemannianVolume I₀ M

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private theorem volume_local (hchart : Mollify.ChartDistance E M) (p : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : ℝ, 0 < s ∧ ∀ x ∈ ball p s, ∀ r : ℝ, 0 < r → r ≤ s →
      (μ₀).real (ball x r) ≤ C * r^finrank ℝ E := by
  let c := extChartAt I₀ p
  let D := 2*chartVolumeDensity (I:=I₀) p p
  let ν := (Module.finBasis ℝ E).addHaar
  obtain ⟨_,_,δ,hδ,ht,hd⟩ := exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo
    (I:=I₀) p
  obtain ⟨K,hK,⟨U,hU,hu⟩,_⟩ := hchart p
  have hk : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (chart_source_mem_nhds E p))
  let s := min (a/2) (δ/(2*K))
  have hs : 0 < s := by unfold s; positivity
  have hsa : s ≤ a/2 := min_le_left _ _
  have hsd : s*(2*K) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨(ENNReal.ofReal D).toReal * (K^finrank ℝ E * ν.real (ball 0 1)),
    by positivity,s,hs,?_⟩
  intro x hx r hr hr'
  have hx' := (ha' (ball_subset_ball (show s ≤ a by linarith) hx)).1
  let B := ball (c x) (K*r)
  have hB : B ⊆ ball (c p) δ := by
    intro z hz
    have hcp : dist (c x) (c p) ≤ K*dist x p := hu x hx' p (mem_of_mem_nhds hU)
    apply mem_ball.mpr
    linarith only [dist_triangle z (c x) (c p),mem_ball.mp hz,hcp,hsd,
      mul_lt_mul_of_pos_left (mem_ball.mp hx) hk,mul_le_mul_of_nonneg_left hr' hk.le]
  have hb : ball x r ⊆ c.source ∩ c ⁻¹' B := by
    intro z hz
    have h := ha' (show z ∈ ball p a from mem_ball.mpr
      (by linarith [dist_triangle z x p,mem_ball.mp hz,mem_ball.mp hx]))
    refine ⟨by simpa [c,mfld_simps] using h.2,?_⟩
    exact mem_ball.mpr ((hu z h.1 x hx').trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hz) hk))
  have hm : μ₀ (ball x r) ≤ ENNReal.ofReal D * ν B := by
    apply (measure_mono hb).trans
    have h := setLIntegral_riemannianVolume_inter_preimage (I:=I₀) p
      (show IsOpen B from isOpen_ball) (hB.trans ht) (fun _ => 1)
    simp only [setLIntegral_const,one_mul,mul_one] at h
    rw [h]
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball (fun z hz => ENNReal.ofReal_le_ofReal
      (hd z (hB hz)).2.2.le)
  have hu' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_lt_top.ne) hm
  apply hu'.trans_eq
  rw [ν.addHaar_ball_of_pos _ (mul_pos hk hr),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ (K*r)^finrank ℝ E by positivity),mul_pow]
  unfold Measure.real
  ring

/-- Uniform upper bound for the volume of sufficiently small geodesic balls. -/
theorem volume_growth [Nonempty M] (hchart : Mollify.ChartDistance E M) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ R →
      (μ₀).real (ball x r) ≤ C*r^finrank ℝ E := by
  choose C hC s hs h using volume_local hchart
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => ball x (s x))
    (fun x _ => ball_mem_nhds _ (hs x))
  obtain ⟨x₀,hx₀⟩ := (Set.univ_nonempty : (univ : Set M).Nonempty)
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht hx₀)
  obtain ⟨hyt,_⟩ := mem_iUnion.mp hy
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image t s ⟨y,hyt⟩
  refine ⟨∑ p ∈ t, C p,s z,Finset.sum_nonneg (fun p _ => hC p),hs z,?_⟩
  intro x r hr hr'
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hpt,hx⟩ := mem_iUnion.mp hp
  exact (h p x hx r hr (hr'.trans (hmin p hpt))).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun v _ => hC v) hpt) (by positivity))

end MAKH.TwoPoint


