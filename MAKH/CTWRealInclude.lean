module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealGraph

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

open scoped Manifold
open Bundle MAKH.Chart MAKH.AH MAKH.Intrinsic MAKH.Mollify
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
theorem include_c2 (hd : ChartDistance E M) (ha : α ≤ 1) (S : X →L[ℝ] C(M,ℝ))
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x)) :
    ∃ L : X →L[ℝ] (space M α), ∀ x, ev M α (L x) = S x := by
  have hh (z : X) : MemHolder α (S z) := by
    let f := S z
    have hf := hu z
    have hl : LocallyLipschitz f := by
      intro x
      obtain ⟨K,hK,⟨U,hU,hfor⟩,_⟩ := hd x
      let c := chartAt E x
      have hcx : x ∈ c.source := mem_chart_source E x
      have hci : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := x)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hcx))
      have hf' : ContDiffAt ℝ 1 (f ∘ c.symm) (c x) :=
        (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp _ (hci.of_le (by simp)))).of_le (by norm_num)
      obtain ⟨A,V,hV,hA⟩ := hf'.exists_lipschitzOnWith
      have hc : ContinuousAt c x := c.continuousAt hcx
      refine ⟨⟨A*K, mul_nonneg A.coe_nonneg (by linarith)⟩, U ∩ c.source ∩ c ⁻¹' V,
        inter_mem (inter_mem hU (c.open_source.mem_nhds hcx)) (hc.preimage_mem_nhds hV), ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      rintro y ⟨⟨hy,hy'⟩,hyv⟩ z ⟨⟨hz,hz'⟩,hzv⟩
      have h := hA.dist_le_mul (c y) hyv (c z) hzv
      simp only [Function.comp_apply, c.left_inv hy', c.left_inv hz'] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (hfor y hy z hz) A.coe_nonneg).trans_eq
        (mul_assoc _ _ _).symm)
    obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      isCompact_univ hl.locallyLipschitzOn
    exact (holderWith_one.mpr (lipschitzOnWith_univ.mp hA)).memHolder.of_le ha
  obtain ⟨L,hL⟩ := bounded_lift (fun z => S z) (fun z => (S z).continuous) hh
    (fun p => ⟨(ContinuousMap.evalCLM ℝ p).comp S,fun _ => rfl⟩)
  exact ⟨L, fun z => ContinuousMap.ext (hL z)⟩

end MAKH.CTW.HSpace
