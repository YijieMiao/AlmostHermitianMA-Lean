module
public import DiniEndpoint.ABDetOperator

/-! Chain rules for the linearized operator in the tangent fibre. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M} {C P κ A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg u F x)

variable {f g : TangentSpace 𝓘(ℝ,E) x → ℝ}



theorem L_congr (he : f =ᶠ[𝓝 0] g) : Q.L f = Q.L g := by
  simp only [L,op,Jet.d2,(he.fderiv (𝕜:=ℝ)).fderiv_eq,he.fderiv_eq]

theorem L_add (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    Q.L (fun a => f a + g a) = Q.L f + Q.L g := by
  have he : fderiv ℝ (f+g) =ᶠ[𝓝 0] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  have h1 := (hf.fderiv_right (show (1:ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have h2 := (hg.fderiv_right (show (1:ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  change Q.L (f+g) = _
  rw [L,L,L,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [op,Jet.d2,he.fderiv_eq,fderiv_add h1 h2,he.self_of_nhds,Pi.add_apply,_root_.add_apply]
  ring

theorem L_affine (hf : ContDiffAt ℝ 2 f 0) (p c : ℝ) :
    Q.L (fun a => p*f a + c) = p*Q.L f := by
  have he := Profile.dependent_affine (α:=p) (β:=c) (g:=fun a => p*f a+c) hf (EventuallyEq.refl _ _)
  rw [L,L,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [op,he.1,he.2,_root_.smul_apply,smul_eq_mul]
  ring

theorem L_const_mul (hf : ContDiffAt ℝ 2 f 0) (p : ℝ) :
    Q.L (fun a => p*f a) = p*Q.L f := by simpa using Q.L_affine hf p 0

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem energy_affine (hf : ContDiffAt ℝ 2 f 0) (p c : ℝ) :
    Q.energy (fun a => p*f a + c) = p^2 * Q.energy f := by
  have he := Profile.dependent_affine (α:=p) (β:=c) (g:=fun a => p*f a+c) hf (EventuallyEq.refl _ _)
  rw [energy,energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [W,he.1,_root_.smul_apply,smul_eq_mul]
  ring

theorem L_exp (hf : ContDiffAt ℝ 2 f 0) :
    Q.L (fun a => Real.exp (f a)) = Real.exp (f 0) * (Q.L f + Q.energy f) := by
  have he : fderiv ℝ (fun a => Real.exp (f a)) =ᶠ[𝓝 0] (fun a => Real.exp (f a)) • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact fderiv_exp (hy.differentiableAt (by simp))
  have h1 := (hf.fderiv_right (show (1:ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have h₂ := ((hf.differentiableAt (by simp)).hasFDerivAt.exp.smul h1.hasFDerivAt).fderiv
  rw [L,L,energy,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [op,W,Jet.d2,he.fderiv_eq,h₂,fderiv_exp (hf.differentiableAt (by simp)),
    _root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem L_exp_mul (hf : ContDiffAt ℝ 2 f 0) (p : ℝ) :
    Q.L (fun a => Real.exp (p*f a)) =
      p*Real.exp (p*f 0)*Q.L f + p^2 * Real.exp (p*f 0)*Q.energy f := by
  have he : Q.energy (fun a => p*f a) = p^2 * Q.energy f := by simpa using Q.energy_affine hf p 0
  rw [Q.L_exp (contDiffAt_const.mul hf),Q.L_const_mul hf,he]
  ring

end DiagonalGauge
end MAKH.AB
