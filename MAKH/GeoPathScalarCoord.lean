module

public import MAKH.GeoPathParallelCoord

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)


open MAKH.Riemannian

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

/-- Coordinate representation of functions on two tangent vectors at one base point. -/
def inPairChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ)
    (p : M) (v : E × E × E) : ℝ :=
  f ((extChartAt 𝓘(ℝ,E) p).symm v.1)
    (chartTangent p v.1 v.2.1) (chartTangent p v.1 v.2.2)

def SmoothPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ) : Prop :=
  ∀ (p : M) (v : E × E × E), v.1 ∈ (extChartAt 𝓘(ℝ,E) p).target →
    ContDiffAt ℝ 1 (inPairChart E f p) v

omit [FiniteDimensional ℝ E] in
theorem inPairChart_apply (p : M) {x : M} (hx : x ∈ (extChartAt I₀ p).source)
    (X Y : TangentSpace I₀ x) :
    let A := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x
    inPairChart E f p (extChartAt I₀ p x,A X,A Y) = f x X Y := by
  intro A
  have aux {q : M} (U V : TangentSpace I₀ q) (h : q = x) (hU : U = X) (hV : V = Y) :
      f q U V = f x X Y := by subst q; rw [hU,hV]
  exact aux _ _ ((extChartAt I₀ p).left_inv hx) (chart_recovers p hx X) (chart_recovers p hx Y)


theorem pair_fderiv_local (hf : SmoothPair E f) (p : M) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ X Y : E, ‖X‖ ≤ A → ‖Y‖ ≤ A →
      ‖fderiv ℝ (inPairChart E f p) (extChartAt I₀ p x,X,Y)‖ ≤ C := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I:=I₀) p)
  let K := closedBall (extChartAt I₀ p p) (r/2)
  let L := closedBall (0:E) A
  have hK : IsCompact (K ×ˢ L ×ˢ L) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hs : ContinuousOn (fderiv ℝ (inPairChart E f p)) (K ×ˢ L ×ˢ L) := by
    intro z hz
    have hx : z.1 ∈ (extChartAt I₀ p).target :=
      hh (closedBall_subset_ball (half_lt_self hr) hz.1)
    exact ((hf p z hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hs
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have h0 := (continuousAt_extChartAt (I:=I₀) p).eventually
    (closedBall_mem_nhds (extChartAt I₀ p p) (half_pos hr))
  filter_upwards [h0] with x hx
  intro X Y hX hY
  exact (hC (extChartAt I₀ p x,X,Y) ⟨hx,mem_closedBall_zero_iff.mpr hX,mem_closedBall_zero_iff.mpr hY⟩).trans
    (le_max_right _ _)

variable
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

set_option maxHeartbeats 1200000 in
theorem coord_bounds (p : M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in 𝓝 p, x ∈ (extChartAt I₀ p).source ∧
      ‖(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x‖ ≤ A ∧
      ‖localConnection E p x‖ ≤ A := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
    (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨C,hC,h⟩ := eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I₀ x) p
  let D := ‖localConnection E p p‖ + 1
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  have hd : ‖localConnection E p p‖ < D := lt_add_one _
  have hcc : ContinuousAt (localConnection E p : M → E →L[ℝ] E →L[ℝ] E) p := localConnection_cont p
  have hc := (continuous_norm (E:=E →L[ℝ] E →L[ℝ] E)).continuousAt.comp hcc
  change ContinuousAt (fun x ↦ ‖localConnection E p x‖) p at hc
  filter_upwards [h,hc.eventually (gt_mem_nhds hd),
    extChartAt_source_mem_nhds (I:=I₀) p] with x hx hy hz
  exact ⟨hz, hx.le.trans (le_max_left _ _), le_trans (le_of_lt hy) (le_max_right _ _)⟩

end MAKH.GeoPath
