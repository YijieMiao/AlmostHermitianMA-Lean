module

public import MAKH.ProfileWeakCost

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {z : α → ℝ} {σ ρ B P κ C : ℝ} {U : E → ℝ} {G : E → E} {A : ℝ → ℝ}

private theorem composition_l2 {V : Type*} [NormedAddCommGroup V]
    {F : E → V} (hf : Continuous F) {v : Lp E 2 μ} (hv : v ∈ feasible μ ρ) :
    MemLp (fun x ↦ F (v x)) 2 μ := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) ρ).bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound (hf.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable) D
  filter_upwards [hv.2] with x hx
  exact hD ⟨v x,by simpa using hx,rfl⟩

/-- Integrate the upper Taylor inequality at the weak limit. The
linear term is a genuine continuous L² functional. -/
theorem integral_taylor (hU : Continuous U) (hG : Continuous G)
    (ht : ∀ a b, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      U b ≤ U a + ⟪G a,b-a⟫ + (C/2)*‖b-a‖^2)
    (v : Lp E 2 μ) (hv : v ∈ feasible μ ρ) :
    ∃ L : Lp E 2 μ →L[ℝ] ℝ, ∀ u ∈ feasible μ ρ,
      (∫ t, U (u t) ∂μ) ≤ (∫ t, U (v t) ∂μ) + (L u - L v) + (C/2)*‖u-v‖^2 := by
  have hg := composition_l2 hG hv
  let g := hg.toLp _
  refine ⟨innerSL ℝ g,fun u hu ↦ ?_⟩
  have hi := (composition_l2 hU hv).integrable (by norm_num)
  have h₁ : Integrable (fun x ↦ ⟪g x,(u-v) x⟫) μ := by
    apply ((Lp.memLp g).norm.integrable_mul (Lp.memLp (u-v)).norm).mono'
      ((Lp.memLp g).aestronglyMeasurable.inner (Lp.memLp (u-v)).aestronglyMeasurable)
    exact Eventually.of_forall fun x ↦ norm_inner_le_norm _ _
  have h₂ := (Lp.memLp (u-v)).norm.integrable_sq
  have he : (∫ t, ‖(u-v) t‖^2 ∂μ) = ‖u-v‖^2 := by
    rw [← real_inner_self_eq_norm_sq (u-v), L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have h₃ : Integrable (fun x ↦ U (v x) + ⟪g x,(u-v) x⟫) μ := hi.add h₁
  rw [← map_sub,innerSL_apply_apply,L2.inner_def,← he,← integral_const_mul,
    ← integral_add hi h₁,← integral_add h₃ (h₂.const_mul (C/2))]
  apply integral_mono_ae ((composition_l2 hU hu).integrable (by norm_num))
    ((hi.add h₁).add (h₂.const_mul _))
  filter_upwards [hv.2,hu.2,Lp.coeFn_sub u v,hg.coeFn_toLp] with t hvt hut hs ht'
  change U (u t) ≤ U (v t) + ⟪hg.toLp _ t,(u-v) t⟫ + (C/2)*‖(u-v) t‖^2
  rw [ht',hs,Pi.sub_apply]
  exact ht _ _ hvt hut

/-- The weak-compactness argument of §3.1. Lower semicontinuity yields
the sign of the defect. Taylor's inequality and the slope gap force it
to vanish, so the profiles converge in norm and attain the quotient. -/
theorem attain_l2_weak (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hU : Continuous U) (hG : Continuous G)
    (ht : ∀ a b, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      U b ≤ U a + ⟪G a,b-a⟫ + (C/2)*‖b-a‖^2)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → κ * (t-s) ≤ A t - A s)
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P)
    (hmax : ∀ u ∈ feasible (E:=E) μ ρ, (∫ x, U (u x) ∂μ) ≤ A (cost μ z B u))
    (u : ℕ → Lp E 2 μ) (hu : ∀ i, u i ∈ feasible μ ρ)
    (hp : Tendsto (fun i ↦ cost μ z B (u i)) atTop (𝓝 P))
    (hn : Tendsto (fun i ↦ ∫ x, U (u i x) ∂μ) atTop (𝓝 (A P))) :
    ∃ v ∈ feasible (E:=E) μ ρ, ∃ p : ℕ → ℕ, StrictMono p ∧
      Tendsto (u ∘ p) atTop (𝓝 v) ∧ cost μ z B v = P ∧ 0 < cost μ z B v ∧
      (∫ x, U (v x) ∂μ) = A (cost μ z B v) := by
  obtain ⟨v,hv,p,hp',hw,_,hl,hd⟩ := feasible_weak_limit hz hσ hs hρ hB u hu hp
  obtain ⟨L,hL⟩ := integral_taylor hU hG ht v hv
  have hle := le_of_tendsto_of_tendsto' (hn.comp hp'.tendsto_atTop)
    ((((hw L).sub_const (L v)).const_add (∫ x, U (v x) ∂μ)).add (hd.const_mul (C/2)))
      (fun i ↦ hL _ (hu (p i)))
  rw [sub_self,add_zero] at hle
  have hcost : 0 ≤ cost μ z B v :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (cost_bounds hz (Lp.memLp v) hσ hs hB).1
  have hlim : P ≤ (1+B)*ρ^2 := by
    apply le_of_tendsto hp
    refine Eventually.of_forall fun i ↦ (cost_bounds hz (Lp.memLp (u i)) hσ hs hB).2.1.trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have he : (∫ x, ‖u i x‖^2 ∂μ) ≤ ∫ _ : α, ρ^2 ∂μ := by
      apply integral_mono_ae (Lp.memLp (u i)).norm.integrable_sq (integrable_const _)
      filter_upwards [(hu i).2] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    simpa using he
  have heq := hl.eq_or_lt.resolve_right (by
    intro h
    have hlt : C/2 * ((P-cost μ z B v)/(1+B)) < κ*(P-cost μ z B v) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 1+B)]
      nlinarith only [mul_lt_mul_of_pos_right hgap (sub_pos.mpr h)]
    linarith only [hlt,hle,hmax v hv,ha _ _ hcost hl hlim])
  rw [heq,sub_self,zero_div] at hd hle
  rw [mul_zero,add_zero] at hle
  refine ⟨v,hv,p,hp',?_,heq,heq.symm ▸ hP,le_antisymm (hmax v hv) (heq.symm ▸ hle)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hd.sqrt

end MAKH.Profile
