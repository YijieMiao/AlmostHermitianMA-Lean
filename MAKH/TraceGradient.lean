module

public import MAKH.MaxBaseTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Distance

@[expose] public section
noncomputable section
open Bundle Metric Set TauCeti.Manifold
open scoped RealInnerProductSpace Manifold ContDiff NNReal
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 900000 in
private theorem energy_deriv {φ : M → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    (x : M) (X : TangentSpace I₀ x) :
    mvfderiv I₀ (fun z => ‖mgradient I₀ φ z‖^2) x X =
      2*hessian I₀ φ x X (mgradient I₀ φ x) := by
  let _ : IsManifold I₀ (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hg := (contMDiff_mgradient (n:=1) (by rwa [one_add_one_eq_two] :
    ContMDiff I₀ 𝓘(ℝ) (1+1) φ) x).mdifferentiableAt (by simp)
  let V : (y : M) → TangentSpace I₀ y := fun _ => X
  have hd := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    V (σ:=mgradient I₀ φ) (τ:=mgradient I₀ φ) hg hg
  simp only [real_inner_self_eq_norm_sq,V] at hd
  rw [hd,hessian_def,real_inner_comm (mgradient I₀ φ x),two_mul]

variable [IsRiemannianManifold 𝓘(ℝ,E) M]
set_option maxHeartbeats 1200000 in
private theorem lip_regularized {φ : M → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {H : ℝ} (hH : 0 < H)
    (hb : ∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖)
    {ε : ℝ} (he : 0 < ε) :
    LipschitzWith ⟨H,hH.le⟩ (fun z => √(‖mgradient I₀ φ z‖^2 + ε^2)) := by
  let _ : IsManifold I₀ (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  let P (z : M) := ‖mgradient I₀ φ z‖^2
  let r (s : ℝ) := √(s+ε^2)
  have hp : ContMDiff I₀ 𝓘(ℝ) 1 P :=
    contMDiff_norm_sq_mgradient (n:=1) (by rwa [one_add_one_eq_two])
  have hpos (x : M) : 0 < P x + ε^2 := by unfold P; positivity
  have hr : ContMDiff I₀ 𝓘(ℝ) 1 (r ∘ P) := by
    intro x
    have h : ContDiffAt ℝ 1 r (P x) :=
      (contDiffAt_id.add contDiffAt_const).sqrt (hpos x).ne'
    exact h.contMDiffAt.comp x (hp x)
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le hr
    (show (⟨H,hH.le⟩ : ℝ≥0) ≠ 0 from fun h => hH.ne' (congrArg NNReal.toReal h))
  intro x X
  have hr' : HasDerivAt r (1 / (2 * r (P x))) (P x) :=
    ((hasDerivAt_id' (P x)).add_const (ε^2)).sqrt (hpos x).ne'
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I₀ (r ∘ P) x X‖ ≤ H*‖X‖
  rw [TauCeti.mvfderiv_scalar_comp ((hp x).mdifferentiableAt (by simp)) hr'.differentiableAt,
    hr'.deriv,smul_apply,smul_eq_mul]
  have hrp : 0 < r (P x) := Real.sqrt_pos.mpr (hpos x)
  have hle : ‖mgradient I₀ φ x‖ ≤ r (P x) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  unfold P
  rw [energy_deriv hf x X,Real.norm_eq_abs,abs_mul,abs_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hrp)),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 1 / (2 * r (P x)) * (2 * |hessian I₀ φ x X (mgradient I₀ φ x)|) ≤ _
  field_simp
  exact (hb x X _).trans ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ H*‖X‖)).trans_eq (by ring))

variable [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1000000 in
/-- The gradient bound in the converse of Lemma 4.1. Regularizing the norm
avoids differentiating it at critical points. No density bound is used. -/
theorem gradient_diameter {φ : M → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖)
    (x : M) : ‖mvfderiv I₀ φ x‖ ≤ H * diam (univ : Set M) := by
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hz : mgradient I₀ φ p = 0 := by
    rw [mgradient_eq_zero_iff,TauCeti.mvfderiv_eq_zero_iff,
      TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm]
    apply IsLocalMax.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun y => by
      simp only [Function.comp_apply,extChartAt_to_inv]
      exact hm (mem_univ _)
  rw [← norm_mgradient_eq_norm_mvfderiv]
  let D := diam (univ : Set M)
  have hD : 0 ≤ D := diam_nonneg
  apply le_of_forall_pos_le_add
  intro δ hd
  let ε := δ / (1+D)
  have he : 0 < ε := by unfold ε; positivity
  have h := lip_regularized hf (add_pos_of_nonneg_of_pos hH he)
    (fun y U V => (hb y U V).trans (by gcongr; linarith)) he
  have h' := h.dist_le_mul x p
  simp only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,
      Real.sqrt_sq he.le,Real.dist_eq] at h'
  have ha := ((le_abs_self _).trans h').trans (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p)) (add_nonneg hH he.le))
  have heq : ε * (1+D) = δ := div_mul_cancel₀ _ (by positivity)
  have hr : ‖mgradient I₀ φ x‖ ≤ √(‖mgradient I₀ φ x‖^2+ε^2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  change _ ≤ H * D + δ
  change _ ≤ (H+ε)*D at ha
  linarith only [ha,hr,heq]

theorem trace_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : M → ℝ) (H : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ → 0 ≤ H →
      (∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖) →
      ∀ x, ‖mvfderiv I₀ φ x‖ ≤ C*(1+H) := by
  have hd := diam_nonneg (s:=(univ : Set M))
  refine ⟨1+diam (univ : Set M), by positivity, ?_⟩
  intro φ H hf hH hb x
  exact (gradient_diameter hf hH hb x).trans (by nlinarith)

end MAKH.TwoPoint
