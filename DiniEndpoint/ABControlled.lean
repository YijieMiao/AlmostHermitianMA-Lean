module

public import MAKH.OrbitCenterBounds
public import DiniEndpoint.ABLift

/-! Keeping the frame derivative at the origin. A single displacement
does not give a cancellation by averaging. Its coefficient pairs with
the difference of the two gradients. -/
@[expose] public section
noncomputable section

open Filter Topology Set Metric ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB
open OrbitCenter
open Profile

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ρ δ K G A : ℝ} {F : V × V → V} {u : W → ℝ} {U : W × W → ℝ}


theorem zero_transfer (e : V ≃ₗᵢ[ℝ] W) (hf : RegularChange F δ K)
    (hu : ContDiff ℝ ∞ u) (hU : ContDiffAt ℝ ∞ U 0)
    (he : ∀ z : V × V, ‖z‖ < δ → U (e z.1,e z.2) = u (e (F z)))
    (hd : 0 < δ) (X : W) (hX : ‖X‖ = 1) :
    |Jet.d2 U 0 (X,-X) (0,X)| ≤ ‖fderiv ℝ u 0‖ * K := by
  let T := (e : V →L[ℝ] W)
  let P := (T.comp (fst ℝ V V)).prod (T.comp (snd ℝ V V))
  let a := e.symm X
  have hP : P (a,-a) = (X,-X) := by simp [P,T,a]
  have hQ : P (0,a) = (0,X) := by simp [P,T,a]
  have he' : (u ∘ e) ∘ F =ᶠ[𝓝 0] U ∘ P := by
    filter_upwards [continuousAt_id.norm.eventually
      (gt_mem_nhds (show ‖(0:V × V)‖ < δ by simpa using hd))] with z hz
    exact (he z hz).symm
  have hsm : ContDiffAt ℝ 2 U (P 0) := by rw [map_zero]; exact hU.of_le (by simp)
  have h₀ := hf.2 0 (by simpa using hd)
  have h : Jet.d2 ((u ∘ e) ∘ F) 0 (a,-a) (0,a) = Jet.d2 U 0 (X,-X) (0,X) := by
    rw [show Jet.d2 ((u ∘ e) ∘ F) 0 = Jet.d2 (U ∘ P) 0 from
      (he'.fderiv (𝕜:=ℝ)).fderiv_eq,d2_linear P hsm,map_zero,hP,hQ]
  have hz : ‖(0:V)‖ < δ := by simpa using hd
  have hm : F 0 = 0 := (hf.1 0 hz).1
  rw [← h,mixed_chain (u:=u ∘ e) h₀.1 (hu.comp e.toContinuousLinearEquiv.contDiff),
    (axes hf hz a a).2,hm,map_zero,zero_apply,add_zero,← Real.norm_eq_abs]
  apply (le_opNorm _ _).trans
  rw [(frame_bounds e hu 0).1,map_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (le_opNorm _ _).trans
  rw [show ‖((0:V),a)‖ = 1 by simp [a,hX],mul_one]
  apply (le_opNorm _ _).trans
  rw [show ‖(a,-a)‖ = 1 by simp [Prod.norm_def,a,hX],mul_one]
  exact h₀.2.1

open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical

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


/-- The same choice of frame controls both errors, uniformly in the centre. -/
theorem controlled_frames :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F ∧
      (∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ X : TangentSpace I x, ‖X‖ = 1 →
        |Jet.d2 (endpoint φ F) 0 (X,-X) (0,X)| ≤ ‖fderiv ℝ (base (I:=I) φ x) 0‖ * K) ∧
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
  refine ⟨based (e i) x,hh,?_,?_⟩
  · intro φ hφ X hX
    exact zero_transfer (e i x) hp (base_smooth hφ x)
      (endpoint_smooth hh hφ 0 (by simpa using (show 0 < δ from hδ)) 0)
      (based_eq hn (hr i) (e i) x φ) (hd i) X hX
  intro φ hφ G A ρ hρ hg hH X hX
  exact mixed_transfer (e i x) hp (base_smooth hφ x)
    (fun v => endpoint_smooth hh hφ 0 (by simpa using (show 0 < δ from hδ)) v)
    (based_eq hn (hr i) (e i) x φ) (hρ.trans hd') hg hH X hX

end MAKH.AB
