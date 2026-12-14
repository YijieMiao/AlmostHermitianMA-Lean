module
public import MAKH.MaxBaseLocal

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]


/-- The two derivatives of the re-centered exponential in orthonormal
coordinates are controlled by D, uniformly in the base point. -/
def NormalChange (D : ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  let y := riemannianExp I M x v
  ∃ (e : FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I x)
    (j : FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y)
    (Q : FrameSpace E → FrameSpace E),
    let w := e.symm v
    ContDiffAt ℝ ∞ Q w ∧ Q w = 0 ∧ ‖fderiv ℝ Q w‖ ≤ D ∧
      ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ D ∧
      ∀ᶠ t in 𝓝 w, riemannianExp I M x (e t) = riemannianExp I M y (j (Q t))

set_option maxHeartbeats 2400000 in
theorem change_local {r : ℝ} (hr : 0 < r) (hn : ∀ y : M, IsNormalDomain I M y (ball 0 r))
    (x : M) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ y ∈ ball x δ, ∀ v : TangentSpace I y, ‖v‖ ≤ δ →
      NormalChange (I:=I) D y v := by
  obtain ⟨S,f,g,ho,hx,hf⟩ := normal_frame_maps hn x
  let Q (p : M × FrameSpace E) (w : FrameSpace E) := g (f p.1 p.2) (f p.1 w)
  let z₀ : M × FrameSpace E := (x,0)
  have h0 : f x 0 = x := by
    obtain ⟨e,he,_⟩ := (hf x hx).1
    rw [he,Function.comp_apply,map_zero,riemannianExp_zero]
  have hfc := (hf x hx).2.1 0
  have hg := (hf _ hx).2.2 x (by simpa using hr)
  have hQ : ContMDiffAt ((I.prod 𝓘(ℝ,FrameSpace E)).prod 𝓘(ℝ,FrameSpace E))
      𝓘(ℝ,FrameSpace E) ∞ (Function.uncurry Q) (z₀,0) := by
    have hp : ContMDiffAt ((I.prod 𝓘(ℝ,FrameSpace E)).prod 𝓘(ℝ,FrameSpace E))
        (I.prod 𝓘(ℝ,FrameSpace E)) ∞
        (fun p : (M × FrameSpace E) × FrameSpace E => (p.1.1,p.2)) (z₀,0) :=
      (contMDiffAt_fst.comp (z₀,0) contMDiffAt_fst).prodMk contMDiffAt_snd
    have hk : ContMDiffAt ((I.prod 𝓘(ℝ,FrameSpace E)).prod 𝓘(ℝ,FrameSpace E))
        (I.prod I) ∞ (fun p : (M × FrameSpace E) × FrameSpace E =>
          (f p.1.1 p.1.2,f p.1.1 p.2)) (z₀,0) :=
      (hfc.comp (z₀,0) contMDiffAt_fst).prodMk (hfc.comp (z₀,0) hp)
    exact hg.comp_of_eq hk (Prod.ext h0 h0)
  have h₁ := smooth_fiber_derivative hQ
  have h₂ := smooth_fiber_derivative h₁
  let a (p : M × FrameSpace E) := ‖fderiv ℝ (Q p) p.2‖
  let b (p : M × FrameSpace E) := ‖fderiv ℝ (fderiv ℝ (Q p)) p.2‖
  have hd : ContinuousAt (fun p : M × FrameSpace E => (p,p.2)) z₀ := by fun_prop
  have ha : ContinuousAt a z₀ := (h₁.continuousAt.comp (f:=fun p : M × FrameSpace E => (p,p.2)) hd).norm
  have hb : ContinuousAt b z₀ := (h₂.continuousAt.comp (f:=fun p : M × FrameSpace E => (p,p.2)) hd).norm
  let D := 1 + max (a z₀) (b z₀)
  have ha' : a z₀ < D := by unfold D; linarith [le_max_left (a z₀) (b z₀)]
  have hb' : b z₀ < D := by unfold D; linarith [le_max_right (a z₀) (b z₀)]
  have hh : ∀ᶠ p in 𝓝 z₀, p.1 ∈ S ∧ f p.1 p.2 ∈ S ∧ a p ≤ D ∧ b p ≤ D := by
    have hfx : Function.uncurry f z₀ ∈ S := by change f x 0 ∈ S; rwa [h0]
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds hx),
      hfc.continuousAt.preimage_mem_nhds (ho.mem_nhds hfx),
      ha.eventually (gt_mem_nhds ha'),hb.eventually (gt_mem_nhds hb')] with p hy hz hu hv
    exact ⟨hy,hz,le_of_lt hu,le_of_lt hv⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ/2,D,half_pos hδ,le_add_of_nonneg_right
    ((norm_nonneg _).trans (le_max_left (a z₀) (b z₀))),?_⟩
  intro y hy v hv
  have hp : ∀ w : FrameSpace E, ‖w‖ ≤ δ/2 → y ∈ S ∧ f y w ∈ S ∧
      a (y,w) ≤ D ∧ b (y,w) ≤ D := by
    intro w hw
    apply @hδ' (y,w)
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_ball.mp hy).trans (half_lt_self hδ))
      (by simpa [z₀] using hw.trans_lt (half_lt_self hδ))
  have hy' := (hp 0 (by rw [norm_zero]; exact (half_pos hδ).le)).1
  obtain ⟨e,he,_⟩ := (hf y hy').1
  let w := e.symm v
  obtain ⟨_,hz,hu,hv'⟩ := hp w (by simpa [w] using hv)
  let z := riemannianExp I M y v
  have hfw : f y w = z := by simp [he,w,z]
  rw [hfw] at hz
  obtain ⟨j,_,hj⟩ := (hf z hz).1
  have hqc : ContDiffAt ℝ ∞ (Q (y,w)) w := by
    have hl : ContMDiffAt 𝓘(ℝ,FrameSpace E) (I.prod 𝓘(ℝ,FrameSpace E)) ∞
        (fun t => (y,t)) w := contMDiffAt_const.prodMk contMDiffAt_id
    have hff := ((hf y hy').2.1 w).comp w hl
    exact (((hf z hz).2.2 z (by simpa using hr)).comp_of_eq
      ((contMDiffAt_const (c:=f y w)).prodMk hff) (Prod.ext hfw hfw)).contDiffAt
  refine ⟨e,j,Q (y,w),hqc,?_,hu,hv',?_⟩
  · change g (f y w) (f y w) = 0
    rw [hfw,hj,Function.comp_apply,(hn z).riemannianLog_self,map_zero]
  have hcont : ContinuousAt (f y) w :=
    ((hf y hy').2.1 w).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  filter_upwards [hcont.preimage_mem_nhds
    (show ball z r ∈ 𝓝 (f y w) by rw [hfw]; exact ball_mem_nhds _ hr)] with t ht
  change riemannianExp I M y (e t) = riemannianExp I M z (j (g (f y w) (f y t)))
  rw [hfw,hj,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,
    riemannianExp_riemannianLog ((hn z).mem_image_riemannianExp_ball subset_rfl
      (show dist z (f y t) < r from (dist_comm _ _).trans_lt (mem_ball.mp ht)))]
  rw [he,Function.comp_apply]

/-- A uniform estimate for true normal-coordinate changes. Both constants
are chosen before the potential, the weight, and the gauge. -/
theorem uniform_normal_change :
    ∃ ρ D : ℝ, 0 < ρ ∧ 1 ≤ D ∧ ∀ x : M, ∀ v : TangentSpace I x, ‖v‖ ≤ ρ →
      NormalChange (I:=I) D x v := by
  obtain ⟨r,hr,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  choose δ C hδ hC h using change_local hr hn
  have hcov : univ ⊆ ⋃ i, ball i (δ i) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hδ x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ s, t < δ i :=
    (eventually_all_finset s).mpr fun i _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hδ i))
  obtain ⟨ρ,hρ',hρ⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨ρ,max 1 D,hρ,le_max_left _ _,?_⟩
  intro x v hv
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hu : C i ≤ max 1 D := (hD (mem_image_of_mem C hi)).trans (le_max_right _ _)
  obtain ⟨e,j,Q,hd,h0,ha,hb,he⟩ := h i x hx v (hv.trans (hρ' i hi).le)
  exact ⟨e,j,Q,hd,h0,ha.trans hu,hb.trans hu,he⟩

end MAKH.Profile
