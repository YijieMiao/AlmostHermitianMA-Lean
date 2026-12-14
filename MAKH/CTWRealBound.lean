module

public import MAKH.CTWContinueFinal
public import MAKH.CTWInvariant

@[expose] public section

noncomputable section

open Bundle Set Metric Filter Topology
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A compact lower-order term can be removed on an arbitrary linear
class, even if the class is not closed or dense. The kernel is tested
in the ambient complete space, where the normalized sequence converges. -/
theorem remove_compact_term (P : X → Prop)
    (hsub : ∀ x y, P x → P y → P (x - y)) (hsm : ∀ (r : ℝ) x, P x → P (r • x))
    (N : X →L[ℝ] Y) (T : X →L[ℝ] Z) (hT : IsCompactOperator T)
    (h0 : ∀ x, N x = 0 → x = 0)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x, P x → ‖x‖ ≤ K * (‖N x‖ + ‖T x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P x → ‖x‖ ≤ C * ‖N x‖ := by
  obtain ⟨K,hK,h⟩ := hest
  by_contra! bad
  have hex (i : ℕ) : ∃ x : X, P x ∧ ‖x‖ = 1 ∧ ‖N x‖ ≤ 1 / ((i:ℝ)+1) := by
    obtain ⟨x,hx,h'⟩ := bad ((i:ℝ)+1) (by positivity)
    have hn : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h'
    refine ⟨‖x‖⁻¹ • x, hsm _ _ hx, ?_, ?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),inv_mul_cancel₀ hn.ne']
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_le_iff₀ hn,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact h'.le
  choose x hp hu hx using hex
  have ht : Tendsto (fun i ↦ N (x i)) atTop (𝓝 0) :=
    squeeze_zero_norm hx tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s,hs,hi⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  have hmem (i : ℕ) : T (x i) ∈ s :=
    hi ⟨x i, by simp [mem_closedBall,hu],rfl⟩
  obtain ⟨z,_,φ,hφ,hl⟩ := hs.tendsto_subseq hmem
  have hn := ht.comp hφ.tendsto_atTop
  have hc : CauchySeq (x ∘ φ) := by
    have h₁ := cauchySeq_iff_tendsto_dist_atTop_0.mp hn.cauchySeq
    have h₂ := cauchySeq_iff_tendsto_dist_atTop_0.mp hl.cauchySeq
    have h₃ := (h₁.add h₂).const_mul K
    rw [zero_add,mul_zero] at h₃
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) h₃
    simp only [Function.comp_apply,dist_eq_norm,← map_sub]
    exact h _ (hsub _ _ (hp _) (hp _))
  obtain ⟨u,hu'⟩ := cauchySeq_tendsto_of_complete hc
  have he : N u = 0 := tendsto_nhds_unique (N.continuous.continuousAt.tendsto.comp hu') hn
  rw [h0 _ he] at hu'
  have h₁ : ‖(0:X)‖ = 1 := tendsto_nhds_unique hu'.norm
    (by simpa only [Function.comp_apply,hu] using (tendsto_const_nhds (x := (1:ℝ))))
  exact zero_ne_one ((norm_zero (E := X)).symm.trans h₁)

end MAKH.CTW
