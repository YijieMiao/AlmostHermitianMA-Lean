module

public import MAKH.OrbitCenterCovLocal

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


open CovariantDerivative
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable [IsRiemannianManifold I M] [CompactSpace M]

/-- The same frame controls the mixed derivative and has uniformly bounded
connection in every unit direction. -/
theorem uniform_cov_frames :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F ∧
      (∀ X Z : TangentSpace I x, ‖X‖ = 1 → ‖Z‖ = 1 →
        ‖alongCurve (leviCivitaConnection I M) (maximalGeodesic I M x X)
          (fun t : ℝ => F (t • X) Z) 0‖ ≤ K) ∧
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ G A ρ : ℝ, ρ ≤ δ →
      ‖fderiv ℝ (base (I:=I) φ x) 0‖ ≤ G →
      (∀ v, ‖v‖ < ρ → ‖Jet.d2 (base (I:=I) φ x) v‖ ≤ A) →
      ∀ X : TangentSpace I x, ‖X‖ = 1 → ∃ g : TangentSpace I x →L[ℝ] ℝ,
      ∀ v : TangentSpace I x, ‖v‖ < ρ → ∀ W : TangentSpace I x,
        |Jet.d2 (endpoint φ F) (0,v) (X,-X) (0,W) - g W| ≤ (2*A+G)*K*‖v‖*‖W‖ := by
  obtain ⟨R,hR,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  choose e d k hd hk hr hc using chart_bounds_local hR hn
  have hbw (i : M) : ∃ C : ℝ, ∀ y ∈ ball i (d i/2), connectionWeight (e i) y ≤ C := by
    have hw := weight_cont (hc i i (mem_ball_self (hd i))).1 isOpen_ball
    obtain ⟨C,hC⟩ := (isCompact_closedBall i (d i/2)).bddAbove_image
      (hw.mono (closedBall_subset_ball (half_lt_self (hd i))))
    exact ⟨C,fun _ hy => hC (mem_image_of_mem _ (ball_subset_closedBall hy))⟩
  choose c hb using hbw
  let k' := fun i => max (k i) (c i)
  have hcov : univ ⊆ ⋃ i, ball i (d i/2) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hd x))⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ s, t < d i :=
    (eventually_all_finset s).mpr fun i _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hd i))
  obtain ⟨δ,hδ',hδ⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨K,hK⟩ := (s.finite_toSet.image k').bddAbove
  refine ⟨δ,max 1 K,hδ,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨ha,hf⟩ := hc i x (ball_subset_ball (half_le_self (hd i).le) hx)
  have hk' : k' i ≤ max 1 K := (hK (mem_image_of_mem k' hi)).trans (le_max_right _ _)
  have hle : k i ≤ max 1 K := (le_max_left _ _).trans hk'
  have hd' := (hδ' i hi).le
  have hh : SmoothFrame δ (based (e i) x) :=
    based_smooth (fun y hy => ha y (ball_subset_ball hd' hy))
  have hp : RegularChange (transition (e i) R x) (d i) (max 1 K) := by
    refine ⟨hf.1,?_⟩
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hf.2 z hz
    exact ⟨h₁,h₂.trans hle,h₃.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  refine ⟨based (e i) x,hh,?_,?_⟩
  · intro X Z hX hZ
    exact (based_cov ha (mem_ball_self (hd i)) X Z hX hZ).trans
      ((hb i x hx).trans ((le_max_right _ _).trans hk'))
  intro φ hφ G A ρ hρ hg hH X hX
  exact mixed_transfer (e i x) hp (base_smooth hφ x)
    (fun v => endpoint_smooth hh hφ 0 (by simpa using (show 0 < δ from hδ)) v)
    (based_eq hn (hr i) (e i) x φ) (hρ.trans hd') hg hH X hX

end MAKH.OrbitCenter
