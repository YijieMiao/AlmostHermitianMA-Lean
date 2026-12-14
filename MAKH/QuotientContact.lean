module
public import MAKH.QuotientCore

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real
namespace MAKH.TwoPoint
open MAKH.Profile MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

/-- MA (2.7) and (2.8) in the original quotient formulation, with the
same parallel transport at both orders. The estimate is valid for any
twice differentiable local cost which matches the positive global cost. -/
theorem quotient_variation :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧
    ∀ {K S : ℝ} {φ : M → ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
    0 ≤ K → ContMDiff I₀ 𝓘(ℝ) 2 φ →
    (∀ r, 0 < r → 0 < Ψ r) → (∀ r ∈ Ioo 0 S, Ψ r = ψ r) →
    let L := optimalSlope φ (weight K φ) Ψ
    let r := dist x y
    let D := φ y - φ x
    let l := rate K (φ x)
    let c := 1+l*D
    let p := P ψ r
    let q := Q ψ r
    let h := p*D/r
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    quotient φ (weight K φ) Ψ x y = L → 0 < r → r < R → r < S →
    ContDiffAt ℝ 2 ψ r → 0 ≤ p → p ≤ 1 →
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y) (e : TangentSpace I₀ x),
      ‖e‖ = 1 ∧
      (∃ (ρ : ℝ) (V : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ ρ x y t)),
        r < ρ ∧ (∀ p : M, IsNormalDomain I₀ M p (ball 0 ρ)) ∧
        Transport (x:=x) (I:=I₀) (segment I₀ ρ x y) V ∧
        (∀ Z, V 0 Z = Z) ∧ (∀ Z, V 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, V t (r • e) = curveVelocity I₀ (segment I₀ ρ x y) t) ∧
      (∀ X, mvfderiv I₀ φ x X = h/c * ⟪e,X⟫) ∧
      (∀ Y, mvfderiv I₀ φ y Y = h * ⟪U e,Y⟫) ∧
      ∀ X Y, let δ := ⟪U e,Y⟫ - ⟪e,X⟫
             let dx := mvfderiv I₀ φ x X
             hessian I₀ φ y Y Y - c * hessian I₀ φ x X X ≤
               D / r^2 * (p * ‖U.symm Y-X‖^2 + (q-p) * δ^2 +
                2*p*l*r * dx * δ + (l^2-strength K*l) * r^2 * dx^2) +
                A*D * (‖X‖^2 + ‖Y‖^2) := by
  obtain ⟨B,R,hB,hR,_,hcost⟩ := uniform_cost (I:=I₀) (M:=M)
  refine ⟨4*B,R,by positivity,hR,?_⟩
  intro K S φ Ψ ψ x y hK hφ hΨ he L r D l c p q h hL hg hxy hr hrR hrS hψ hp hp'
  obtain ⟨hD,_,hmax⟩ := quotient_contact (fun _ => Real.exp_pos _) hΨ he ⟨hr,hrS⟩ hg hxy
  have hψp : 0 < ψ r := (hΨ r hr).trans_eq (he r ⟨hr,hrS⟩)
  have hD' : 0 < D := (mul_pos (mul_pos hL (Real.exp_pos _)) hψp).trans_eq hD.symm
  have hl : 0 < l := mul_pos (threshold_pos hK) (Real.exp_pos _)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨U,e,hu,htr,hvar⟩ := hcost x y hr hrR
  have hstep (X : TangentSpace I₀ x) (Y : TangentSpace I₀ y) :
      let δ := ⟪U e,Y⟫ - ⟪e,X⟫
      let dx := mvfderiv I₀ φ x X
      mvfderiv I₀ φ y Y - c * dx = h * δ ∧
      hessian I₀ φ y Y Y - c * hessian I₀ φ x X X ≤
        D / r^2 * (p * ‖U.symm Y-X‖^2 + (q-p) * δ^2 +
          2*p*l*r * dx * δ + (l^2-strength K*l) * r^2 * dx^2) +
          4*B*D * (‖X‖^2 + ‖Y‖^2) := by
    have hh := hvar φ (Φ K) ψ (b:=strength K) (l:=l) (D:=D) (p:=p) (q:=q)
      hφ hrS hL.le ((Φ_smooth K).contDiffAt.of_le (by simp)) hψ
      (by rw [Φ_deriv]) (Φ_second K _) rfl rfl hp hψp hD hmax X (U.symm Y)
    have he' : ⟪e,U.symm Y⟫ = ⟪U e,Y⟫ := by
      rw [← U.inner_map_map e (U.symm Y),U.apply_symm_apply]
    obtain ⟨hx,hxx⟩ := along_geodesic hφ X
    obtain ⟨hy,hyy⟩ := along_geodesic hφ Y
    dsimp only at hh ⊢
    rw [U.apply_symm_apply,hx,hy,hxx,hyy,he',U.symm.norm_map] at hh
    refine ⟨hh.1,hh.2.trans (add_le_add le_rfl ?_)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right hp' hB.le]) hD'.le) (by positivity)
  refine ⟨hD,hD',U,e,hu,htr,?_,?_,fun X Y => (hstep X Y).2⟩
  · intro X
    have hx := (hstep X 0).1
    rw [map_zero,inner_zero_right] at hx
    rw [div_mul_eq_mul_div,eq_div_iff hc.ne']
    linarith only [hx]
  · intro Y
    have hy := (hstep 0 Y).1
    rw [map_zero,mul_zero,sub_zero,inner_zero_right,sub_zero] at hy
    exact hy

end MAKH.TwoPoint
