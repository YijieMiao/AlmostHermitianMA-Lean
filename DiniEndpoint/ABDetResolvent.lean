module

public import DiniEndpoint.ABDetManifold

/-! The resolvent Hessian and cancellation of the determinant rows. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
open MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {f u w : M → ℝ} {x : M} {t l : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "H" => TauCeti.Manifold.hessian I₀

theorem resolvent_hessian (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hw : ContMDiff I₀ 𝓘(ℝ) 2 w) (X : TangentSpace I₀ x) (t : ℝ) :
    ContMDiff I₀ 𝓘(ℝ) 2 (fun p => f p+(u p-w p)/t) ∧
    H (fun p => f p+(u p-w p)/t) x X X = H f x X X + (H u x X X-H w x X X)/t := by
  have he : (fun p => f p+(u p-w p)/t) = f + t⁻¹ • (u + (-1:ℝ) • w) := by
    ext y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hw' : ContMDiff I₀ 𝓘(ℝ) 2 ((-1:ℝ) • w) := (contMDiff_const (c:=(-1:ℝ)) (I' := 𝓘(ℝ))).smul hw
  have hu' : ContMDiff I₀ 𝓘(ℝ) 2 (t⁻¹ • (u + (-1:ℝ) • w)) := (contMDiff_const (c:=t⁻¹) (I' := 𝓘(ℝ))).smul (hu.add hw')
  rw [he]
  refine ⟨hf.add hu',?_⟩
  rw [hessian_add I₀ hf hu',hessian_smul I₀ _ (hu.add hw'),hessian_add I₀ hu hw',
    hessian_smul I₀ _ hw]
  ring

variable (P : DiagonalGauge n J ωg u (fun p => f p+(u p-w p)/t) x)

theorem DiagonalGauge.resolvent (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hw : ContMDiff I₀ 𝓘(ℝ) 2 w) (X : TangentSpace I₀ x) (hl : 0 < l) (hx : H u x X X = l) :
    (∑ i, (P.g i)⁻¹ * (deriv (deriv (P.curve X)) 0 i i).re) =
      l * (∑ i, (P.g i)⁻¹ * G l (P.g i) P.g (deriv (P.curve X) 0 i)) +
      H f x X X + (l - H w x X X)/t := by
  obtain ⟨h₁,h₂⟩ := resolvent_hessian hf hu hw X t
  rw [(P.geodesic h₁ X hl).2,h₂,hx,add_assoc]

/-- The log-support estimate with the two frame errors left visible.
The determinant differentiation and cancellation use the actual equation. -/
theorem DiagonalGauge.log_support {κ : Type*} [Fintype κ]
    (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hw : ContMDiff I₀ 𝓘(ℝ) 2 w) (X : TangentSpace I₀ x) (hl : 0 < l) (hx : H u x X X = l)
    {ε C β μ driftV : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {a : κ → ℝ} (ha : ∀ k, a k ≤ l) (z : κ → ℝ) (v : Fin n → ℂ)
    (d : Fin n → κ → ℂ) (ξ : Fin n → ℂ) (T : Fin n → ℝ)
    (hz : ∑ k, z k ^ 2 = 1) (hv : ∑ j, ‖v j‖^2 = 1)
    (hA : ∑ j, P.g j * ‖v j‖^2 = 1 + (l + (∑ k, a k * z k ^ 2) + driftV)/2)
    (hsmall : 3/2 + driftV/2 ≤ ε*l)
    (herr : ∀ i, ‖ξ i - rowTerm z v (d i) (deriv (P.curve X) 0 i)‖ ≤ C*l)
    (hcomm : ∀ i, ((deriv (deriv (P.curve X)) 0 i i).re - T i)/l ≤
      ε * (‖ξ i‖^2/l^2 + U l a (d i)) + β/ε)
    (hf' : -μ/t ≤ H f x X X) :
    let W := fun i => ‖ξ i‖^2/l^2;
    -4*ε * (∑ i, (P.g i)⁻¹ * W i) - l⁻¹ * (∑ i, W i) - ((C : ℝ)^2 + β)/ε * (∑ i, (P.g i)⁻¹) +
      (1 - H w x X X/l - μ/l)/t ≤ ∑ i, (P.g i)⁻¹ * (T i/l + U l a (d i) - W i) := by
  intro W
  have h₁ := P.resolvent hf hu hw X hl hx
  have h₂ := third_derivatives hl hε hε' ha P.pos z v d (deriv (P.curve X) 0) ξ hz hv hA hsmall herr
  have h₃ :
      (∑ i, (P.g i)⁻¹ * (T i/l + U l a (d i) - W i)) ≥
      (∑ i, (P.g i)⁻¹ * ((1-ε)*U l a (d i) + G l (P.g i) P.g (deriv (P.curve X) 0 i) - (1+ε)*W i)) +
      (∑ i, (P.g i)⁻¹ * (deriv (deriv (P.curve X)) 0 i i).re)/l -
      (∑ i, (P.g i)⁻¹ * G l (P.g i) P.g (deriv (P.curve X) 0 i)) - β/ε * (∑ i, (P.g i)⁻¹) := by
    rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (hcomm i) (inv_nonneg.mpr (P.pos i).le)
    unfold W
    simp only [div_eq_mul_inv] at hi ⊢
    linarith only [hi]
  have h₄ := div_le_div_of_nonneg_right hf' hl.le
  rw [h₁,add_div,add_div,mul_div_cancel_left₀ _ hl.ne'] at h₃
  dsimp only at h₂
  unfold W at h₃ ⊢
  have h₅ := congrArg (fun y => y / t) (div_self hl.ne')
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ ⊢
  linarith only [h₂,h₃,h₄,h₅]

end MAKH.AB
