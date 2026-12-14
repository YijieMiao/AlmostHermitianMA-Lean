module

public import MAKH.UnitaryRadial

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- At each point the connection correction is skew and its commutator
cancels the covariant derivative of J. No input bound on ∇J is needed. -/
theorem corrected_metric [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : M, (∀ v, ‖nablaJ J x v‖ ≤ B * ‖v‖) ∧
      ∀ v : TangentSpace I₀ x,
        let D := nablaJ J x v
        let C := (1/2:ℝ) • D.comp (J x)
        (∀ X, D (J x X) = -J x (D X)) ∧
        (∀ X Y, ⟪D X,Y⟫ = -⟪X,D Y⟫) ∧
        (∀ X Y, ⟪C X,Y⟫ = -⟪X,C Y⟫) ∧
        (∀ X, C (J x X) - J x (C X) = -D X) := by
  obtain ⟨B,K,ρ,hB,_,hρ,h⟩ := uniform_J_paths hJ hw hm
  refine ⟨B,hB,?_⟩
  intro x
  have hz : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hsmall (w : TangentSpace I₀ x) (hw' : ‖w‖ < ρ) :
      ‖nablaJ J x w‖ ≤ B * ‖w‖ ∧
      (∀ X, nablaJ J x w (J x X) = -J x (nablaJ J x w X)) ∧
      (∀ X Y, ⟪nablaJ J x w X,Y⟫ = -⟪X,nablaJ J x w Y⟫) := by
    obtain ⟨P,A,D,_,_,ha0,hd0,_,hAD⟩ := h x w hw'
    have hj t ht := (hAD t ht).2.2.2.1
    have ho t ht := (hAD t ht).2.2.2.2.1
    have ha t ht := (hAD t ht).2.2.2.2.2.1
    have hb := (hAD 0 hz).2.2.2.2.2.2.1
    rw [← ha0,← hd0]
    exact ⟨hb,MAKH.Transport.derivative_anticommutes ha hj 0 hz,
      MAKH.Transport.derivative_skew ha hj ho 0 hz⟩
  constructor
  · intro v
    let c := ρ / (‖v‖ + 1)
    have hc : 0 < c := by unfold c;positivity
    have hv : ‖c • v‖ < ρ := by
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_lt_mul_of_pos_left (lt_add_one _) hc).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hb := (hsmall _ hv).1
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro X
    have hh := ((nablaJ J x (c • v)).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [map_smul,_root_.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg hc.le,
      mul_left_comm B,mul_assoc c] at hh
    exact le_of_mul_le_mul_left hh hc
  · intro v D C
    let c := ρ / (‖v‖ + 1)
    have hc : 0 < c := by unfold c;positivity
    have hv : ‖c • v‖ < ρ := by
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_lt_mul_of_pos_left (lt_add_one _) hc).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    obtain ⟨_,hanti,hskew⟩ := hsmall _ hv
    have ha (X) : D (J x X) = -J x (D X) := by
      have he := hanti X
      rw [map_smul,_root_.smul_apply,_root_.smul_apply,map_smul,← smul_neg] at he
      exact smul_right_injective _ hc.ne' he
    have hs (X Y) : ⟪D X,Y⟫ = -⟪X,D Y⟫ := by
      have he := hskew X Y
      rw [map_smul,_root_.smul_apply,_root_.smul_apply,real_inner_smul_left,
        real_inner_smul_right,← mul_neg] at he
      exact mul_left_cancel₀ hc.ne' he
    have ho (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,
        map_neg,hw.2.1,neg_neg]
    have he : C = -MAKH.Transport.generator (J x) D := by
      unfold C MAKH.Transport.generator
      rw [neg_div,neg_smul,neg_neg]
    refine ⟨ha,hs,?_,?_⟩
    · intro X Y
      rw [he,_root_.neg_apply,_root_.neg_apply,inner_neg_left,inner_neg_right,
        MAKH.Transport.generator_skew (Intrinsic.inner_J_skew (J x) (hJ.2 x) ho) hs ha]
    · intro X
      rw [he,_root_.neg_apply,_root_.neg_apply,map_neg,neg_sub_neg,← neg_sub,
        MAKH.Transport.commutator (hJ.2 x) ha]

end MAKH.GeoPath


