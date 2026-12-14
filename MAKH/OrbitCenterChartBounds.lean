module

public import MAKH.OrbitCenterChart
public import MAKH.OrbitCenterLocal
public import MAKH.OrbitCenterMixed

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
variable [IsRiemannianManifold I M] [CompactSpace M] {R : ℝ} {e : AtlasFrame I M}

omit [CompactSpace M] in
theorem doubleExp_dist (e : AtlasFrame I M) (y : M) (a : FrameSpace E × FrameSpace E) :
    dist y (doubleExp e y a) ≤ 2 * ‖a‖ := by
  let z := out e y a.1
  have h (x : M) (v : FrameSpace E) : dist x (out e x v) ≤ ‖v‖ :=
    (dist_riemannianExp_le (I:=I) x (e x v)).trans_eq ((e x).norm_map v)
  have hl := (dist_triangle y z (out e z a.2)).trans (add_le_add (h y a.1) (h z a.2))
  rw [two_mul]
  exact hl.trans (add_le_add (norm_fst_le a) (norm_snd_le a))

theorem chart_bounds_local (hR : 0 < R) (hn : ∀ x : M, IsNormalDomain I M x (ball 0 R))
    (x : M) :
    ∃ (e : AtlasFrame I M) (δ K : ℝ), 0 < δ ∧ 0 < K ∧ 2*δ ≤ R ∧
      ∀ y ∈ ball x δ, AtlasSmooth e (ball y δ) ∧ RegularChange (transition e R y) δ K := by
  obtain ⟨S,ho,hx,e,hs⟩ := local_isometry (I:=I) x
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hsmall (y : M) (hy : y ∈ ball x (a/2)) : ball y (a/2) ⊆ S := by
    refine fun z hz => ha' (mem_ball.mpr ?_)
    exact (dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz,mem_ball.mp hy])
  let f := transition e R
  have hdiff (y : M) (hy : y ∈ ball x (a/2)) (u : FrameSpace E × FrameSpace E)
      (hu : ‖u‖ < min (a/2) (R/2)) :
      ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) 𝓘(ℝ,FrameSpace E) ∞
        (Function.uncurry f) (y,u) := by
    apply transition_smooth hs hn (hsmall y hy (mem_ball_self (half_pos ha)))
    · apply hsmall y hy
      rw [mem_ball,dist_comm]
      exact (dist_riemannianExp_le (I:=I) y (e y u.1)).trans_lt (by
        rw [LinearIsometryEquiv.norm_map]
        exact (norm_fst_le u).trans_lt (lt_min_iff.mp hu).1)
    · exact (doubleExp_dist e y u).trans_lt (by linarith [(lt_min_iff.mp hu).2])
  let D := fun y => fderiv ℝ (fderiv ℝ (f y))
  have hD : ∀ᶠ p : M × (FrameSpace E × FrameSpace E) in 𝓝 (x,0),
      ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) 𝓘(ℝ,(FrameSpace E × FrameSpace E) →L[ℝ] (FrameSpace E × FrameSpace E) →L[ℝ] FrameSpace E) ∞ (Function.uncurry D) p := by
    have ho' := (isOpen_ball (x:=x) (ε:=a/2)).prod
      (isOpen_ball (x:=(0:FrameSpace E × FrameSpace E)) (ε:=min (a/2) (R/2)))
    filter_upwards [ho'.mem_nhds (show (x,0) ∈ _ from
      ⟨mem_ball_self (half_pos ha),mem_ball_self (by positivity)⟩)] with p hp
    exact smooth_fiber_derivative (smooth_fiber_derivative (hdiff p.1 hp.1 p.2
      (mem_ball_zero_iff.mp hp.2)))
  obtain ⟨d,K,hd,hK,hb⟩ := local_bound (f:=D) hD
  let δ := min d (min (a/2) (R/2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ d := min_le_left _ _
  have hs' : δ ≤ min (a/2) (R/2) := min_le_right _ _
  have hδa := hs'.trans (min_le_left _ _)
  have hδR := hs'.trans (min_le_right _ _)
  refine ⟨e,δ,K,hδ,hK,by linarith,?_⟩
  intro y hy
  have hy' := ball_subset_ball hδa hy
  refine ⟨fun z hz => hs z (hsmall y hy' (ball_subset_ball hδa hz)),?_,?_⟩
  · intro v hv
    have h0 (z : M) : out e z 0 = z := by simp [out]
    have hv' : e y v ∈ ball 0 R := by simpa using hv.trans (by linarith : δ < R)
    simp only [transition,doubleExp,back,h0,and_self]
    rw [out,(hn y).riemannianLog_riemannianExp hv',LinearIsometryEquiv.symm_apply_apply]
  intro u hu
  have he := hdiff y hy' u (hu.trans_le hs')
  have hl : ContMDiffAt 𝓘(ℝ,FrameSpace E × FrameSpace E)
      (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) ∞ (fun v => (y,v)) u :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have ht := (he.comp u hl).contDiffAt
  exact ⟨ht,hb y (ball_subset_ball hd' hy) u (hu.trans_le hd')⟩

end MAKH.OrbitCenter
