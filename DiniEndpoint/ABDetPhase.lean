module
public import DiniEndpoint.ABDetChain
public import DiniEndpoint.ABDetSpeed
public import DiniEndpoint.ABAUXWeight

/-! The two scalar weights and the reciprocal inequality. -/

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

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
local notation "b" => base (I:=I₀)
local notation "ph" => Auxiliary.phase E

theorem phase_base (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (P κ A D₀ : ℝ) :
    ContDiffAt ℝ 2 (b (ph P κ A D₀ u) x) 0 := by
  let v := b u x
  let q := b (speed E u) x
  change ContDiffAt ℝ 2 (fun a => κ * q a / P + Real.exp (A*(D₀-v a))) 0
  have hv : ContDiffAt ℝ 2 v 0 := ((base_smooth hu x).contDiffAt).of_le (by simp)
  have hq : ContDiffAt ℝ 2 q 0 := ((base_smooth (speed_smooth hu) x).contDiffAt).of_le (by simp)
  exact ((contDiffAt_const.mul hq).div_const P).add (contDiffAt_const.mul (contDiffAt_const.sub hv)).exp

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem phase_split (P κ A D₀ : ℝ) (u : M → ℝ) (x : M) :
    b (ph P κ A D₀ u) x = fun a => (κ/P) * b (speed E u) x a +
      Real.exp ((-A)*b u x a + A*D₀) := by
  ext a
  simp only [base,Auxiliary.phase,speed]
  congr 2 <;> ring

theorem d_phase (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (P κ A D₀ : ℝ) (V : Tx) :
    fderiv ℝ (b (ph P κ A D₀ u) x) 0 V =
      (κ/P) * fderiv ℝ (b (speed E u) x) 0 V -
        A * Real.exp (A*(D₀-u x)) * fderiv ℝ (b u x) 0 V := by
  have hv : ContDiffAt ℝ 2 (b u x) 0 := ((base_smooth hu x).contDiffAt).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (b (speed E u) x) 0 := ((base_smooth (speed_smooth hu) x).contDiffAt).of_le (by simp)
  let l := fun a => (-A)*b u x a + A*D₀
  have hl : ContDiffAt ℝ 2 l 0 := (contDiffAt_const.mul hv).add contDiffAt_const
  have he := Profile.dependent_affine (α:=-A) (β:=A*D₀) (g:=l) hv (EventuallyEq.refl _ _)
  rw [phase_split]
  change fderiv ℝ ((κ/P) • b (speed E u) x + fun a => Real.exp (l a)) 0 V = _
  rw [fderiv_add (f:=(κ/P) • b (speed E u) x) ((hq.const_smul (κ/P)).differentiableAt (by simp)) (hl.exp.differentiableAt (by simp)),
    fderiv_const_smul_field,fderiv_exp (hl.differentiableAt (by simp)),he.1]
  have h₀ : l 0 = A*(D₀-u x) := by unfold l; rw [base_zero]; ring
  simp only [_root_.add_apply,_root_.smul_apply,Pi.smul_apply,smul_eq_mul,h₀]
  ring

theorem L_h (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (A D₀ : ℝ) :
    let h := Real.exp (A*(D₀-u x))
    Q.L (fun a => Real.exp ((-A)*b u x a + A*D₀)) =
      A*h*(Q.mass-n) + A^2*h*Q.energy (b u x) := by
  intro h
  have hv : ContDiffAt ℝ 2 (b u x) 0 := ((base_smooth hu x).contDiffAt).of_le (by simp)
  rw [Q.L_exp ((contDiffAt_const.mul hv).add contDiffAt_const),Q.L_affine hv,Q.energy_affine hv,
    Q.L_solution hJ hg hu,base_zero,show (-A)*u x + A*D₀ = A*(D₀-u x) by ring]
  unfold h
  ring

theorem phase_lower (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hC : 0 ≤ C) (hR : GeoPath.CurvatureBound I₀ M C) (hQ : Q.controls C)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hF : ContMDiff I₀ 𝓘(ℝ) 2 F) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    {e : ℝ} (he : -e ≤ mvfderiv I₀ F x (mgradient I₀ u x)/P)
    (hκ : 0 ≤ κ) (A D₀ : ℝ) :
    let h := Real.exp (A*(D₀-u x))
    κ*(Q.S/P - speedConstant C*Q.mass - 2*e) + A*h*(Q.mass-n) + A^2*h*Q.energy (b u x) ≤
      Q.L (b (ph P κ A D₀ u) x) := by
  intro h
  have hv : ContDiffAt ℝ 2 (b u x) 0 := ((base_smooth hu x).contDiffAt).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (b (speed E u) x) 0 := ((base_smooth (speed_smooth hu) x).contDiffAt).of_le (by simp)
  rw [phase_split,Q.L_add (contDiffAt_const.mul hq) ((contDiffAt_const.mul hv).add contDiffAt_const).exp,
    Q.L_const_mul hq,Q.L_h hJ hg hu,← add_assoc,div_mul_eq_mul_div,mul_div_assoc]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (Q.L_speed hd hJ hw hg hC hR hQ hu hF hP hdu he) hκ) _) _

private theorem square_pair (a b₁ c d k j : ℝ) :
    2 * (((k*a-j*b₁)^2 + (k*c-j*d)^2)/2) ≤
      4*k^2*((a^2+c^2)/2) + 4*j^2*((b₁^2+d^2)/2) := by
  linarith only [sq_nonneg (k*a+j*b₁),sq_nonneg (k*c+j*d)]

theorem phase_energy (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) (κ A D₀ : ℝ) :
    let h := Real.exp (A*(D₀-u x))
    2*Q.energy (b (ph P κ A D₀ u) x) ≤
      64*κ^2*Q.S/P + 4*A^2*h^2*Q.energy (b u x) := by
  intro h
  simp only [energy,S,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : 2 * Q.W (b (ph P κ A D₀ u) x) i ≤
      4*(κ/P)^2 * Q.W (b (speed E u) x) i + 4*(A*h)^2 * Q.W (b u x) i := by
    simp only [W,d_phase hu,h]
    exact square_pair _ _ _ _ _ _
  have hf := he.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (Q.W_speed hu hP hdu i) (by positivity)) _)
  rw [← mul_assoc,mul_comm 2,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (Q.pos i).le)).trans_eq ?_
  field_simp
  ring

end DiagonalGauge
end MAKH.AB
