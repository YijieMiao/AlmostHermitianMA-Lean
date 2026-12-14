module
public import MAKH.MaxBaseFinal

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff
namespace MAKH.Profile
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : V} {F : V → V} {f g : V → ℝ} {α β D C L : ℝ}

private theorem scale_norm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (a : ℝ) (x : D) :
    ‖a • x‖ = |a| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]

theorem recenter_second (hf : ContDiffAt ℝ 2 f (F x)) (hF : ContDiffAt ℝ 2 F x)
    (a b : V) :
    Jet.d2 (f ∘ F) x a b =
      fderiv ℝ f (F x) (fderiv ℝ (fderiv ℝ F) x a b) +
      Jet.d2 f (F x) (fderiv ℝ F x a) (fderiv ℝ F x b) := by
  have dF := hF.differentiableAt (by simp)
  have ddf := (hf.fderiv_right (m:=1) le_rfl).differentiableAt_one
  have ddF := (hF.fderiv_right (m:=1) le_rfl).differentiableAt_one
  have he : fderiv ℝ (f ∘ F) =ᶠ[𝓝 x]
      (fun t => ((fderiv ℝ f ∘ F) t).comp (fderiv ℝ F t)) := by
    filter_upwards [hF.eventually (by simp),
      dF.continuousAt.tendsto.eventually (hf.eventually (by simp))] with t h₁ h₂
    exact fderiv_comp t (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  unfold Jet.d2
  rw [he.fderiv_eq,fderiv_clm_comp (ddf.comp x dF) ddF,fderiv_comp x ddf dF]
  simp [add_comm]

theorem dependent_affine (hf : ContDiffAt ℝ 2 f x) (he : g =ᶠ[𝓝 x] fun t => α • f t + β) :
    fderiv ℝ g x = α • fderiv ℝ f x ∧ Jet.d2 g x = α • Jet.d2 f x := by
  have hh : fderiv ℝ g =ᶠ[𝓝 x] α • fderiv ℝ f := by
    filter_upwards [he.fderiv (𝕜:=ℝ),hf.eventually (by simp)] with t ht hu
    rw [ht,fderiv_add_const]
    exact fderiv_const_smul (hu.differentiableAt (by simp)) α
  exact ⟨hh.self_of_nhds,hh.fderiv_eq.trans
    (fderiv_const_smul ((hf.fderiv_right (m:=1) le_rfl).differentiableAt_one) α)⟩

set_option maxHeartbeats 900000 in
theorem recenter_bounds (hf : ContDiffAt ℝ 2 f (F x)) (hF : ContDiffAt ℝ 2 F x)
    (h1 : ‖fderiv ℝ F x‖ ≤ D) (h2 : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ D)
    (hl : ‖fderiv ℝ f (F x)‖ ≤ L) (hc : ‖Jet.d2 f (F x)‖ ≤ C)
    (ha : |α| ≤ 2) (he : g =ᶠ[𝓝 x] fun t => α • (f ∘ F) t + β) :
    ‖fderiv ℝ g x‖ ≤ 2 * (L*D) ∧ ‖Jet.d2 g x‖ ≤ 2 * (L*D + C*D*D) := by
  have hl' := (norm_nonneg (fderiv ℝ f (F x))).trans hl
  have hc' := (norm_nonneg (Jet.d2 f (F x))).trans hc
  have hd' := (norm_nonneg (fderiv ℝ F x)).trans h1
  obtain ⟨h₁,h₂⟩ := dependent_affine (hf.comp x hF) he
  rw [h₁,h₂,scale_norm α (fderiv ℝ (f ∘ F) x),scale_norm α (Jet.d2 (f ∘ F) x)]
  constructor
  · apply mul_le_mul ha _ (norm_nonneg _) (by norm_num)
    rw [fderiv_comp x (hf.differentiableAt (by simp)) (hF.differentiableAt (by simp))]
    exact ((fderiv ℝ f (F x)).opNorm_comp_le _).trans
      (mul_le_mul hl h1 (norm_nonneg _) hl')
  apply mul_le_mul ha _ (norm_nonneg (Jet.d2 (f ∘ F) x)) (by norm_num)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  rw [recenter_second hf hF]
  have hm : ‖fderiv ℝ F x a‖ ≤ D*‖a‖ :=
    ((fderiv ℝ F x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hn : ‖fderiv ℝ F x b‖ ≤ D*‖b‖ :=
    ((fderiv ℝ F x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  have hb : ‖fderiv ℝ (fderiv ℝ F) x a b‖ ≤ D*‖a‖*‖b‖ :=
    ((fderiv ℝ (fderiv ℝ F) x).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _))
  have hu := ((fderiv ℝ f (F x)).le_opNorm _).trans (mul_le_mul hl hb (norm_nonneg _) hl')
  have hv := ((Jet.d2 f (F x)).le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul hc hm (norm_nonneg _) hc') hn (norm_nonneg _) (by positivity))
  linarith only [hu,hv]

end MAKH.Profile
