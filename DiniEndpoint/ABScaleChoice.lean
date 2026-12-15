module

public import DiniEndpoint.ABSharpSeries

/-! Choosing one outer radius and amplitude for the entire sequence. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace MAKH.ABSharp

theorem choose_scales {T r r₀ C L K : ℝ} {Ω : ℝ → ℝ}
    (hT : 0 < T) (hr : 0 < r) (hr₀ : 0 < r₀) (hL : 1 ≤ L) (hK : 0 < K)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hz : Ω 0 = 0) :
    ∃ R ∈ Ioc 0 (min T r₀), ∃ ε > 0,
      (∀ i, ε*Ω (radius R i) ∈ Icc 0 1) ∧
      (∀ i, L * weight Ω R ε i ≤ min r (1/16)) ∧
      (∀ i, L * (ε*Ω (radius R i)) ≤ min r (1/16)) ∧
      5*C*L^2 * ε * Ω R * (1+16*R/9) ≤ K ∧
      5*C*L^2 * ε * (2+16*R/9) ≤ 1 := by
  let b := min r (1/16)
  have hb : 0 < b := lt_min hr (by norm_num)
  have hL' := zero_le_one.trans hL
  have h₁ : ∀ᶠ R : ℝ in 𝓝[>] 0, L * (16*R/9) < b :=
    (show Continuous (fun R : ℝ => L * (16*R/9)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hb))
  obtain ⟨R,hR,hB⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (lt_min hT hr₀))).and h₁).exists
  have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, L * (ε*Ω R) < b :=
    (show Continuous (fun ε : ℝ => L * (ε*Ω R)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hb))
  have h₃ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 5*C*L^2 * ε * Ω R * (1+16*R/9) < K :=
    (show Continuous (fun ε : ℝ => 5*C*L^2 * ε * Ω R * (1+16*R/9))
      by fun_prop).continuousWithinAt.eventually (gt_mem_nhds (by simpa using hK))
  have h₄ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 5*C*L^2 * ε * (2+16*R/9) < 1 :=
    (show Continuous (fun ε : ℝ => 5*C*L^2 * ε * (2+16*R/9))
      by fun_prop).continuousWithinAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨ε,hε,hε₂,hε₃,hε₄⟩ :=
    (eventually_mem_nhdsWithin.and (h₂.and (h₃.and h₄))).exists
  have hmem : R ∈ Icc 0 r₀ := ⟨hR.1.le,hR.2.trans (min_le_right _ _)⟩
  have hrad (i : ℕ) : radius R i ∈ Icc 0 r₀ :=
    ⟨(radius_pos hR.1 i).le,(radius_mem hR.1 i).2.trans hmem.2⟩
  have hδ (i : ℕ) : L * (ε * Ω (radius R i)) ≤ b :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm (hrad i) hmem
      (radius_mem hR.1 i).2) (le_of_lt hε)) hL').trans hε₂.le
  have hδ' (i : ℕ) : ε * Ω (radius R i) ∈ Icc 0 1 := by
    have hp := mul_nonneg (le_of_lt hε) (hz.symm.le.trans
      (hm (left_mem_Icc.mpr hr₀.le) (hrad i) (hrad i).1))
    exact ⟨hp,(le_mul_of_one_le_left hp hL).trans ((hδ i).trans
      ((min_le_right _ _).trans (by norm_num)))⟩
  refine ⟨R,hR,ε,hε,hδ',?_,hδ,hε₃.le,hε₄.le⟩
  intro i
  have hi := Finset.single_le_sum (f:=weight Ω R ε) (s:=Finset.range (i+1))
    (fun j _ => (weight_bounds hR.1 hδ' j).1) (Finset.self_mem_range_succ i)
  exact (mul_le_mul_of_nonneg_left (hi.trans (total_weight hR.1 hδ' _)) hL').trans hB.le

end MAKH.ABSharp
