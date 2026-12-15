module

public import DiniEndpoint.ABLocalBound
public import MAKH.TwoPointLocal

/-! Global Lipschitz estimates after extension by zero. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Mollify

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {o : M} {R : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

/-- Comparison with a *fixed* chart, for pairs lying in a compact subset. -/
theorem compact_chart_lip (hd : ChartDistance E M)
    {S : Set M} (hc : IsCompact S) (hs : S ⊆ (chartAt E o).source) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (chartAt E o x) (chartAt E o y) ≤ L * dist x y := by
  have hl : LocallyLipschitzOn S (chartAt E o) := by
    intro x hx
    obtain ⟨K,hK,⟨U,hU,hfor⟩,_⟩ := hd x
    let c := chartAt E x
    have hcx := mem_chart_source E x
    have hv := (chartAt E o).open_source.mem_nhds (hs hx)
    have h₁ : ContMDiffAt I₀ I₀ ∞ c.symm (c x) :=
      (contMDiffOn_chart_symm (I:=I₀) (x:=x)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hcx))
    have h₂ : ContMDiffAt I₀ I₀ ∞ (chartAt E o) (c.symm (c x)) := by
      rw [c.left_inv hcx]
      exact (contMDiffOn_chart (I:=I₀) (n:=∞) (x:=o)).contMDiffAt hv
    have hf' : ContDiffAt ℝ 1 (chartAt E o ∘ c.symm) (c x) :=
      (contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)).of_le (by simp)
    obtain ⟨A,V,hV,hA⟩ := hf'.exists_lipschitzOnWith
    have h : ContinuousAt c x := c.continuousAt hcx
    refine ⟨⟨A*K,mul_nonneg A.coe_nonneg (zero_le_one.trans hK)⟩,U ∩ c.source ∩ c ⁻¹' V,
      mem_nhdsWithin_of_mem_nhds (inter_mem (inter_mem hU (c.open_source.mem_nhds hcx))
        (h.preimage_mem_nhds hV)),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    rintro y ⟨⟨hy,hy'⟩,hyv⟩ z ⟨⟨hz,hz'⟩,hzv⟩
    have he := hA.dist_le_mul (c y) hyv (c z) hzv
    simp only [Function.comp_apply, c.left_inv hy', c.left_inv hz'] at he
    exact he.trans ((mul_le_mul_of_nonneg_left (hfor y hy z hz) A.coe_nonneg).trans_eq
      (mul_assoc _ _ _).symm)
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  exact ⟨A,A.coe_nonneg,hA.dist_le_mul⟩

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- The constant works for all functions supported in the same chart ball,
including pairs lying on opposite sides of its boundary. -/
theorem extension_lip {V : Type*} [NormedAddCommGroup V]
    (hd : ChartDistance E M) (hf : Fits E o R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : M → V, ∀ L : ℝ, 0 ≤ L →
      (∀ x, ‖f x‖ ≤ L) →
      (∀ x, x ∉ (chartAt E o).symm '' closedBall (chartAt E o o) R → f x = 0) →
      (∀ x ∈ (chartAt E o).source, ∀ y ∈ (chartAt E o).source,
        dist (f x) (f y) ≤ L * dist (chartAt E o x) (chartAt E o y)) →
      ∀ x y, dist (f x) (f y) ≤ D * L * dist x y := by
  let c := chartAt E o
  let K := c.symm '' closedBall (c o) R
  have hc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hf)
  have hs : K ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (hf hz)
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open c.open_source hs
  obtain ⟨A,hA,hA'⟩ := compact_chart_lip hd isClosed_cthickening.isCompact hsub
  refine ⟨max A (2/δ),hA.trans (le_max_left _ _),?_⟩
  intro f L hL hbound hzero hl x y
  rcases le_or_gt (dist x y) δ with h|h
  · by_cases hmem : x ∈ K ∨ y ∈ K
    · have hm : x ∈ cthickening δ K ∧ y ∈ cthickening δ K := by
        rcases hmem with hx|hy
        · exact ⟨self_subset_cthickening K hx,mem_cthickening_of_dist_le y x δ K hx
            ((dist_comm y x).le.trans h)⟩
        · exact ⟨mem_cthickening_of_dist_le x y δ K hy h,self_subset_cthickening K hy⟩
      refine (hl x (hsub hm.1) y (hsub hm.2)).trans ?_
      rw [mul_comm (max _ _) L,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hA' _ hm.1 _ hm.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) hL
    · push Not at hmem
      rw [hzero x hmem.1,hzero y hmem.2,dist_self]
      exact mul_nonneg (mul_nonneg (hA.trans (le_max_left _ _)) hL) dist_nonneg
  · have hδ' : 2 ≤ max A (2/δ) * dist x y := by
      exact ((div_le_iff₀ hδ).mp (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left h.le (hA.trans (le_max_left _ _)))
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hbound x) (hbound y)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hδ' hL]))


/-- A fixed compactly supported smooth profile rescaled by the factor ρ². -/
def profile (o : M) (f : E → ℝ) (ρ : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ (chartAt E o).source then
    ρ^2 * f (ρ⁻¹ • (chartAt E o x - chartAt E o o)) else 0

theorem profile_lipschitz (hd : ChartDistance E M) (hf : Fits E o R)
    {f : E → ℝ} (hs : ContDiff ℝ ∞ f) (hz : ∀ X : E, 1 ≤ ‖X‖ → f X = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ρ ∈ Ioc 0 R, ∀ x y,
      |profile o f ρ x - profile o f ρ y| ≤ D * ρ * dist x y := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:E) 1) (fun X hX => mem_closedBall.mpr (by
      rw [dist_zero_right]; exact le_of_not_gt (fun h => hX (hz X h.le))))
  obtain ⟨A,hA⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hs.continuous
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  have hl : LipschitzWith ⟨A,ha⟩ f :=
    lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp)) (fun x => hA x)
  obtain ⟨D,hD,hd'⟩ := extension_lip (V:=ℝ) hd hf
  let C := max A (B*R)
  have hC : 0 ≤ C := ha.trans (le_max_left _ _)
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro ρ hρ
  have hp := hρ.1
  have h : ∀ x y, dist (profile o f ρ x) (profile o f ρ y) ≤ D * (C*ρ) * dist x y := by
    apply hd' _ _ (mul_nonneg hC hp.le)
    · intro x
      by_cases hx : x ∈ (chartAt E o).source
      · rw [profile,ite_eq_left hx,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)).trans ?_
        have hle := (mul_le_mul_of_nonneg_left hρ.2 hb).trans (le_max_right A _)
        exact (show ρ^2*B = B*ρ*ρ by ring).le.trans (mul_le_mul_of_nonneg_right hle hp.le)
      · rw [profile,ite_eq_right hx,norm_zero]
        exact mul_nonneg hC hp.le
    · intro x hx
      by_cases h : x ∈ (chartAt E o).source
      · have hle : ρ ≤ ‖chartAt E o x-chartAt E o o‖ := by
          by_contra! hlt
          exact hx ⟨_,mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le.trans hρ.2),
            (chartAt E o).left_inv h⟩
        rw [profile,ite_eq_left h,hz _ (by rw [norm_smul,Real.norm_eq_abs,abs_inv,
          abs_of_pos hp,← div_eq_inv_mul,one_le_div hp];exact hle),mul_zero]
      · rw [profile,ite_eq_right h]
    · intro x hx y hy
      rw [profile,profile,ite_eq_left hx,ite_eq_left hy,Real.dist_eq,← mul_sub,
        abs_mul,abs_of_nonneg (sq_nonneg _),← Real.dist_eq]
      refine (mul_le_mul_of_nonneg_left (hl.dist_le_mul _ _) (sq_nonneg _)).trans ?_
      rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hp,← dist_eq_norm]
      change ρ^2 * (A * (ρ⁻¹ * _)) ≤ _
      calc
        _ = A * ρ * dist (chartAt E o x) (chartAt E o y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) dist_nonneg
  simpa only [Real.dist_eq,← mul_assoc] using h

end MAKH.ABSharp
