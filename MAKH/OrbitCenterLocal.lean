module

public import MAKH.OrbitCenterUniform

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

theorem local_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → V → W} {x : M}
    (hs : ∀ᶠ p : M × V in 𝓝 (x,0),
      ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞ (Function.uncurry f) p) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ y ∈ ball x δ, ∀ v : V, ‖v‖ < δ →
      ‖f y v‖ ≤ K ∧ ‖f y v - f y 0‖ ≤ K * ‖v‖ := by
  let D := fun p : M × V => fderiv ℝ (f p.1) p.2
  have hd : ContinuousAt D (x,0) := (smooth_fiber_derivative hs.self_of_nhds).continuousAt
  let K := 1 + max ‖f x 0‖ ‖D (x,0)‖
  have h1 : ‖f x 0‖ < K := by unfold K; linarith [le_max_left ‖f x 0‖ ‖D (x,0)‖]
  have h2 : ‖D (x,0)‖ < K := by unfold K; linarith [le_max_right ‖f x 0‖ ‖D (x,0)‖]
  have hh : ∀ᶠ p : M × V in 𝓝 (x,0), ‖f p.1 p.2‖ ≤ K ∧ ‖D p‖ ≤ K ∧
      DifferentiableAt ℝ (f p.1) p.2 := by
    filter_upwards [hs,hd.norm.eventually (gt_mem_nhds h2),
      hs.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds h1)] with p hp ha hb
    have hl : ContMDiffAt 𝓘(ℝ,V) (I.prod 𝓘(ℝ,V)) ∞ (fun t => (p.1,t)) p.2 :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hu := (hp.comp p.2 hl).contDiffAt
    exact ⟨le_of_lt hb,le_of_lt ha,hu.differentiableAt (by simp)⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,K,hδ,(norm_nonneg _).trans_lt h1,?_⟩
  intro y hy v hv
  have he (w) (hw : w ∈ ball (0:V) δ) := @hδ' (y,w)
    (by rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hy) (mem_ball.mp hw))
  have hv' := mem_ball_zero_iff.mpr hv
  refine ⟨(he _ hv').1,?_⟩
  simpa using (convex_ball (0:V) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (he w hw).2.2) (fun w hw => (he w hw).2.1) (mem_ball_self hδ) hv'

end MAKH.OrbitCenter
