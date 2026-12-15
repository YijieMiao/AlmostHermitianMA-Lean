module

public import DiniEndpoint.ABLLRLocal
public import DiniEndpoint.ABLLNormalJets

/-! Compact uniform control of the curvature derivatives in the exchanged diagonal. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Cov

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}


def CurvatureSlope (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (C : ℝ) : Prop :=
  ∀ (x : M) (A X Y : Field I x), ‖A.val x‖ ≤ 1 → ‖X.val x‖ ≤ 1 → ‖Y.val x‖ ≤ 1 →
    ∀ D : ℝ, 0 ≤ D → ‖(cov A X).val x‖ ≤ D → ‖(cov A Y).val x‖ ≤ D →
    ‖(cov A (curvature X Y Y)).val x‖ ≤ C*(1+D)

theorem CurvatureSlope.mono {C D : ℝ} (h : CurvatureSlope I M C) (hd : C ≤ D) :
    CurvatureSlope I M D := by
  intro x A X Y ha hx hy d h0 hX hY
  exact (h x A X Y ha hx hy d h0 hX hY).trans (by gcongr)

theorem cov_curvature_swap (A X Y Z : Field I x) :
    (cov A (curvature Y X Z)).val x = -(cov A (curvature X Y Z)).val x := by
  have h : (curvature Y X Z).val = (-1:ℝ) • (curvature X Y Z).val := by
    funext y
    simp only [curvature,Pi.smul_apply,neg_one_smul]
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm y (Y.val y)]
    rfl
  have he := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const
    (-1:ℝ) (curvature X Y Z).md (mem_univ x)
  rw [← h,neg_one_smul] at he
  simp only [cov,he,neg_apply]

end MAKH.AB.Cov

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.AB.Cov
open MAKH.GeoPath MAKH.Riemannian

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M]
    [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem directional_unit_bound {x : M} (W : TangentSpace I₀ x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Z : TangentSpace I₀ x, ‖Z‖ ≤ 1 → ‖inner ℝ W Z‖ ≤ c) :
    ‖W‖ ≤ c := by
  by_cases hn : ‖W‖ = 0
  · exact hn.le.trans hc
  have he : ‖‖W‖⁻¹ • W‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  have hz := h _ he
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hn,
    one_mul,norm_norm] at hz
  exact hz

theorem along_zero {x : M} (A X : Field I₀ x) :
    let γ := maximalGeodesic I₀ M x (A.val x)
    MDifferentiableAt 𝓘(ℝ) (I₀).tangent
        (fun s => TotalSpace.mk' E (γ s) (X.val (γ s))) 0 ∧
    ‖alongCurve (leviCivitaConnection I₀ M) γ (fun s => X.val (γ s)) 0‖ = ‖(cov A X).val x‖ ∧
    ‖X.val (γ 0)‖ = ‖X.val x‖ := by
  intro γ
  have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ 0 :=
    (geodesic_smooth (A.val x)).mdifferentiableAt (by simp)
  have h0 : γ 0 = x := maximalGeodesic_zero _ _
  have hX : MDifferentiableAt I₀ (I₀).tangent
      (fun z : M => (⟨z,X.val z⟩ : TangentBundle I₀ M)) (γ 0) := by rw [h0]; exact X.md
  refine ⟨hX.comp 0 hγ,?_,congrArg (fun p => ‖X.val p‖) h0⟩
  rw [alongCurve_pullback _ γ X.val (hasMFDerivAt_curveVelocity hγ) hX]
  have he (p : M) (V : TangentSpace I₀ p) (hp : p = x) (hv : V = A.val x) :
      ‖leviCivitaConnection I₀ M X.val p V‖ = ‖(cov A X).val x‖ := by
    subst p
    subst V
    rfl
  exact he _ _ h0 (curveVelocity_maximalGeodesic_zero _ _)

theorem curvature_slope [IsRiemannianManifold I₀ M] [CompactSpace M] :
    ∃ C : ℝ, 0 < C ∧ CurvatureSlope I₀ M C := by
  obtain ⟨C,hC,hs⟩ := triple_slope_uniform (smooth_secPair (E:=E) (M:=M))
  refine ⟨C,hC,?_⟩
  intro x A X Y ha hx hy D hD hX hY
  obtain ⟨N⟩ := Largest.normal_exists (I:=I₀) x
  apply directional_unit_bound _ (by positivity)
  intro W hW
  let Z := normalField N W
  let γ := maximalGeodesic I₀ M x (A.val x)
  have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ 0 :=
    (geodesic_smooth (A.val x)).mdifferentiableAt (by simp)
  have h0 : γ 0 = x := maximalGeodesic_zero _ _
  have hv : ‖curveVelocity I₀ γ 0‖ ≤ 1 := by
    have he (p : M) (V : TangentSpace I₀ p) (hp : p = x) (hv : V = A.val x) :
        ‖V‖ ≤ 1 := by subst p; subst V; exact ha
    exact he _ _ h0 (curveVelocity_maximalGeodesic_zero _ _)
  obtain ⟨hx1,hx2,hx3⟩ := along_zero A X
  obtain ⟨hy1,hy2,hy3⟩ := along_zero A Y
  obtain ⟨hz1,hz2,hz3⟩ := along_zero A Z
  have hz : (cov A Z).val x = 0 := normal_parallel N W A
  have hw : Z.val x = W := N.center W
  rw [hz,norm_zero] at hz2
  rw [hw] at hz3
  have hh := hs x γ 0 h0 hγ (fun t => X.val (γ t)) (fun t => Y.val (γ t))
    (fun t => Z.val (γ t)) hx1 hy1 hz1 D hD hv (hx2.trans_le hX) (hy2.trans_le hY)
    (hz2.trans_le hD) (hx3.trans_le hx) (hy3.trans_le hy) (hz3.trans_le hW)
  let f := pairing (curvature X Y Y) Z
  change ‖deriv (f.val ∘ γ) 0‖ ≤ _ at hh
  rw [(scalar_geodesic f.smooth (A.val x)).1] at hh
  change ‖(diff A (pairing (curvature X Y Y) Z)).val x‖ ≤ _ at hh
  rw [diff_pairing] at hh
  simpa only [pairing,hz,hw,inner_zero_right,add_zero] using hh

end MAKH.AB.Cov
