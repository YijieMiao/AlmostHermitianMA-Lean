module

public import MAKH.CTWSolveWeak
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

@[expose] public section

noncomputable section

open Bundle MeasureTheory TauCeti.Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace MAKH.CTW

open SobolevH1 PreSobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => TauCeti.riemannianVolume I₀ M

/-- The first-order term `du(W)` for every continuous vector field on the
compact manifold extends to a bounded map H¹ → L². -/
theorem drift_extension (W : ∀ x : M, TangentSpace I₀ x)
    (hW : Continuous fun x => (⟨x,W x⟩ : TangentBundle I₀ M)) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      ∀ u : C^∞⟮I₀, M; ℝ⟯, b (ofSmooth u) =ᵐ[μ₀]
        fun p => ⟪mgradient I₀ u p,W p⟫_ℝ := by
  have hw : Continuous fun x => ‖W x‖ := by
    have h := Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x)
      (b:=id) hW hW
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  let w : C(M,ℝ) := ⟨_,hw⟩
  have hs (u : C^∞⟮I₀, M; ℝ⟯) : Continuous fun x => ⟪mgradient I₀ u x,W x⟫_ℝ := by
    have : IsManifold I₀ (0 + 1) M := by rwa [zero_add]
    have : IsContMDiffRiemannianBundle I₀ 0 E (fun x : M ↦ TangentSpace I₀ x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    exact Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x) (b:=id)
      (contMDiff_mgradient (n:=0) (u.contMDiff.of_le (by simp))).continuous hW
  let D : PreSobolevH1 I₀ M →ₗ[ℝ] C(M,ℝ) :=
    { toFun := fun u => ⟨_,hs (ofPreSobolevH1 u)⟩
      map_add' := by
        intro u v
        obtain ⟨u,rfl⟩ := toPreSobolevH1.surjective u
        obtain ⟨v,rfl⟩ := toPreSobolevH1.surjective v
        have hu := (u.contMDiff.of_le (m:=1) (by simp)).mdifferentiable one_ne_zero
        have hv := (v.contMDiff.of_le (m:=1) (by simp)).mdifferentiable one_ne_zero
        ext p
        simp only [map_add,ofPreSobolevH1_toPreSobolevH1,ContinuousMap.add_apply,
          ContinuousMap.coe_mk,ContMDiffMap.coe_add,mgradient_add hu hv,Pi.add_apply,
          inner_add_left]
      map_smul' := by
        intro c u
        ext p
        simp only [map_smul,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
          ContMDiffMap.coe_smul,mgradient_smul,Pi.smul_apply,inner_smul_left,
          conj_trivial,RingHom.id_apply,smul_eq_mul] }
  let T := (ContinuousMap.toLp 2 μ₀ ℝ).toLinearMap.comp D
  have hT : ∀ u, ‖T u‖ ≤ ‖w‖ * ‖u‖ := by
    intro u
    obtain ⟨u,rfl⟩ := toPreSobolevH1.surjective u
    have hb := norm_toLp_norm_mgradient_le u
    rw [ofSmooth_apply,UniformSpace.Completion.norm_coe] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀ (D (toPreSobolevH1 u)),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀
        (⟨fun p => ‖mgradient I₀ u p‖,
          continuous_norm_mgradient (u.contMDiff.of_le (by simp))⟩ : C(M,ℝ))] with p h₁ h₂
    change ‖ContinuousMap.toLp 2 μ₀ ℝ (D (toPreSobolevH1 u)) p‖ ≤ _
    rw [h₁,h₂]
    simp only [D,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,ofPreSobolevH1_toPreSobolevH1]
    change ‖⟪mgradient I₀ u p,W p⟫_ℝ‖ ≤ ‖w‖ * ‖‖mgradient I₀ u p‖‖
    rw [norm_norm, mul_comm ‖w‖]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (w.norm_coe_le_norm p)))
      (norm_nonneg _))
  refine ⟨(T.mkContinuous ‖w‖ hT).fromCompletion,fun u => ?_⟩
  rw [ofSmooth_apply,ContinuousLinearMap.fromCompletion_apply_coe]
  have h := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀ (D (toPreSobolevH1 u))
  simp only [D,LinearMap.coe_mk,AddHom.coe_mk,ofPreSobolevH1_toPreSobolevH1] at h
  change ContinuousMap.toLp 2 μ₀ ℝ (D (toPreSobolevH1 u)) =ᵐ[μ₀] _
  simp only [D,LinearMap.coe_mk,AddHom.coe_mk,ofPreSobolevH1_toPreSobolevH1]
  exact h

end MAKH.CTW
