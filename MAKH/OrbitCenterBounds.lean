module

public import MAKH.OrbitCenterChartBounds
public import MAKH.OrbitCenterTransfer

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

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable [IsRiemannianManifold I M] [CompactSpace M] {R δ : ℝ} {e : AtlasFrame I M}

/-- Reset the isometry to identity over the selected centre. -/
def based (e : AtlasFrame I M) (x : M) : Frame (I:=I) x :=
  fun X => (e x).symm.trans (e (riemannianExp I M x X))

theorem based_smooth {x : M} (he : AtlasSmooth e (ball x δ)) :
    SmoothFrame δ (based e x) := by
  constructor
  · intro v
    have hh := congrArg (fun y => (⟨y,e y ((e x).symm v)⟩ : TangentBundle I M))
      (riemannianExp_zero (I:=I) x)
    simp only [LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh
  intro X hX v
  have hy : riemannianExp I M x X ∈ ball x δ := by
    rw [mem_ball,dist_comm]
    exact (dist_riemannianExp_le (I:=I) x X).trans_lt hX
  have hf : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) I ∞
      (fun z => riemannianExp I M x z.1) (X,v) :=
    (exp_smooth x X).comp (X,v) contDiffAt_fst.contMDiffAt
  have hg : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) 𝓘(ℝ,FrameSpace E) ∞
      (fun z => (e x).symm z.2) (X,v) :=
    ((e x).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      (X,v) contDiffAt_snd).contMDiffAt
  exact (he _ hy ((e x).symm v)).comp (X,v) (hf.prodMk hg)

omit [CompactSpace M] in
theorem based_eq (hn : ∀ x : M, IsNormalDomain I M x (ball 0 R))
    (hr : 2*δ ≤ R) (e : AtlasFrame I M) (x : M)
    (φ : M → ℝ) (z : FrameSpace E × FrameSpace E) (hz : ‖z‖ < δ) :
    endpoint φ (based e x) (e x z.1,e x z.2) = base (I:=I) φ x (e x (transition e R x z)) := by
  have hd : dist x (doubleExp e x z) < R := (doubleExp_dist e x z).trans_lt (by linarith)
  have hp := riemannianExp_riemannianLog ((hn x).mem_image_riemannianExp_ball subset_rfl hd)
  unfold base transition back
  rw [LinearIsometryEquiv.apply_symm_apply,hp]
  simp only [endpoint,based,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,doubleExp,out]
  rfl

/-- Uniform geometric radius and mixed jet coefficient. For each test
direction X the one functional g is independent of the displacement v,
and so disappears when integrated against a centered field. -/
theorem uniform_mixed_frames :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F ∧
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ G A ρ : ℝ, ρ ≤ δ →
      ‖fderiv ℝ (base (I:=I) φ x) 0‖ ≤ G →
      (∀ v, ‖v‖ < ρ → ‖Jet.d2 (base (I:=I) φ x) v‖ ≤ A) →
      ∀ X : TangentSpace I x, ‖X‖ = 1 → ∃ g : TangentSpace I x →L[ℝ] ℝ,
      ∀ v : TangentSpace I x, ‖v‖ < ρ → ∀ W : TangentSpace I x,
        |Jet.d2 (endpoint φ F) (0,v) (X,-X) (0,W) - g W| ≤ (2*A+G)*K*‖v‖*‖W‖ := by
  obtain ⟨R,hR,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  choose e d k hd hk hr hc using chart_bounds_local hR hn
  have hcov : univ ⊆ ⋃ i, ball i (d i) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hd x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ s, t < d i :=
    (eventually_all_finset s).mpr fun i _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hd i))
  obtain ⟨δ,hδ',hδ⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨K,hK⟩ := (s.finite_toSet.image k).bddAbove
  refine ⟨δ,max 1 K,hδ,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨ha,hf⟩ := hc i x hx
  have hle : k i ≤ max 1 K := (hK (mem_image_of_mem k hi)).trans (le_max_right _ _)
  have hd' := (hδ' i hi).le
  have hh : SmoothFrame δ (based (e i) x) :=
    based_smooth (fun y hy => ha y (ball_subset_ball hd' hy))
  have hp : RegularChange (transition (e i) R x) (d i) (max 1 K) := by
    refine ⟨hf.1,?_⟩
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hf.2 z hz
    exact ⟨h₁,h₂.trans hle,h₃.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  refine ⟨based (e i) x,hh,?_⟩
  intro φ hφ G A ρ hρ hg hH X hX
  exact mixed_transfer (e i x) hp (base_smooth hφ x)
    (fun v => endpoint_smooth hh hφ 0 (by simpa using (show 0 < δ from hδ)) v)
    (based_eq hn (hr i) (e i) x φ) (hρ.trans hd') hg hH X hX

end MAKH.OrbitCenter
