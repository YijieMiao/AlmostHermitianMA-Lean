module
public import DiniEndpoint.ABDetPhase

/-! Weighted and unweighted losses in the logarithmic inequality. -/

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
local notation "base₀" => base (I:=I₀)
local notation "ph" => Auxiliary.phase E

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] [IsRiemannianManifold I₀ M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem W_nonnegative (f : Tx → ℝ) (i : Fin n) : 0 ≤ Q.W f i := by unfold W; positivity

theorem unweighted_energy (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) :
    (∑ i, Q.W (base₀ u x) i) ≤ 2*P := by
  obtain ⟨b,hb,hb'⟩ := Q.adapted hd hJ hw hg
  let U := mgradient I₀ u x
  have h := b.sum_inner_mul_inner U U
  rw [real_inner_self_eq_norm_sq,Fintype.sum_sum_type] at h
  simp only [hb',hb,real_inner_comm U,← pow_two,U,inner_mgradient,norm_mgradient_eq_norm_mvfderiv] at h
  simp only [Q.W_base hu,← Finset.sum_div,Finset.sum_add_distrib]
  have hs := pow_le_pow_left₀ (norm_nonneg (mvfderiv I₀ u x)) hdu 2
  rw [mul_pow,Real.sq_sqrt hP.le] at hs
  linarith only [h,hs]

private theorem triple (x y z a b c k j : ℝ) :
    (x^2+a^2)/2 ≤ 3 * (((x+(k*y-j*z))^2+(a+(k*b-j*c))^2)/2) +
      3*k^2*((y^2+b^2)/2) + 3*j^2*((z^2+c^2)/2) := by
  have h (u v w : ℝ) : u^2 ≤ 3*(u+(v-w))^2 + 3*v^2 + 3*w^2 := by
    linarith only [sq_nonneg (u+(v-w)+v),sq_nonneg (u+(v-w)-w),sq_nonneg (v+w)]
  linarith only [h x (k*y) (j*z),h a (k*b) (j*c)]

theorem W_phase (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) (κ A D₀ : ℝ)
    {q : Tx → ℝ} (hq : ContDiffAt ℝ 2 q 0) (i : Fin n) :
    let h := Real.exp (A*(D₀-u x))
    let φ := base₀ (ph P κ A D₀ u) x
    Q.W q i ≤ 3*Q.W (fun a => q a + φ a) i +
      48*κ^2*(Q.rowSize i)^2/P + 3*A^2*h^2*Q.W (base₀ u x) i := by
  intro h φ
  have ht : Q.W q i ≤ 3 * Q.W (q+φ) i +
      3*(κ/P)^2*Q.W (base₀ (speed E u) x) i + 3*(A*h)^2*Q.W (base₀ u x) i := by
    have hφ : ContDiffAt ℝ 2 φ 0 := phase_base hu P κ A D₀
    simp only [W,fderiv_add (hq.differentiableAt (by simp)) (hφ.differentiableAt (by simp)),
      _root_.add_apply]
    unfold φ h
    rw [d_phase hu,d_phase hu]
    exact triple _ _ _ _ _ _ _ _
  have hs : 3*(κ/P)^2*Q.W (base₀ (speed E u) x) i ≤ 48*κ^2*(Q.rowSize i)^2/P := by
    refine (mul_le_mul_of_nonneg_left (Q.W_speed hu hP hdu i) (by positivity : 0 ≤ 3*(κ/P)^2)).trans_eq ?_
    field_simp
    ring
  change _ ≤ 3*Q.W (q+φ) i + _ + _
  linarith only [hs,ht]

private theorem log_row {ε h l C g W Z R U A : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hh : 1 ≤ h) (hl : 0 < l)
    (hg : 0 < g) (hc : g ≤ C*l) (hC : 0 ≤ C)
    (hz : 0 ≤ Z) (hr : 0 ≤ R) (hu : 0 ≤ U) (hW : W ≤ 3*Z + 48*R + 3*A^2*h^2*U) :
    let B := 1000*(1+C)
    4*(ε/h)*(g⁻¹*W) + l⁻¹*W ≤
      B*(g⁻¹*Z) + B*(g⁻¹*R) + B*ε*A^2*h*(g⁻¹*U) + 3*A^2*h^2*U/l := by
  intro B
  have hh' := zero_lt_one.trans_le hh
  have he : ε/h ≤ 1 := (div_le_iff₀ hh').mpr (by linarith)
  have hd : l⁻¹ ≤ C*g⁻¹ := by
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hl hg).mpr (by simpa)
  have h₁ := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*(ε/h)*g⁻¹ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hl.le)
  have h₃ := mul_le_mul_of_nonneg_right he (show 0 ≤ g⁻¹*(3*Z+48*R) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 3*Z+48*R by positivity)
  have h₅ : 4*(ε/h)*g⁻¹*(3*A^2*h^2*U) = 12*ε*A^2*h*(g⁻¹*U) := by field_simp; ring
  rw [mul_add,h₅] at h₁
  unfold B
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ g⁻¹*Z by positivity,show 0 ≤ C*g⁻¹*Z by positivity,
    show 0 ≤ g⁻¹*R by positivity,show 0 ≤ C*g⁻¹*R by positivity,
    show 0 ≤ ε*A^2*h*(g⁻¹*U) by positivity,show 0 ≤ C*ε*A^2*h*(g⁻¹*U) by positivity]

theorem log_energy (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P) (κ A D₀ : ℝ)
    {ε₀ l : ℝ} (hε : 0 ≤ ε₀) (hε' : ε₀ ≤ 1) (hh : 1 ≤ Real.exp (A*(D₀-u x)))
    (hl : 0 < l) (hC : 0 ≤ C) (hg' : ∀ i, Q.g i ≤ C*l)
    {q : Tx → ℝ} (hq : ContDiffAt ℝ 2 q 0) :
    let h := Real.exp (A*(D₀-u x))
    let φ := base₀ (ph P κ A D₀ u) x
    let B := 1000*(1+C)
    4*(ε₀/h)*Q.energy q + l⁻¹*(∑ i, Q.W q i) ≤
      B*Q.energy (fun a => q a + φ a) + B*κ^2*Q.S/P + B*ε₀*A^2*h*Q.energy (base₀ u x) +
      B*A^2*h^2*P/l := by
  intro h φ B
  have hsum := Q.unweighted_energy hd hJ hw hg hu hP hdu
  have he : 3*A^2*h^2*(∑ i, Q.W (base₀ u x) i)/l ≤ B*A^2*h^2*P/l := by
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hsum (by positivity :
      0 ≤ 3*A^2*h^2)).trans ?_) hl.le
    unfold B
    linarith only [show 0 ≤ A^2*h^2*P by positivity,show 0 ≤ C*A^2*h^2*P by positivity]
  refine le_trans ?_ (add_le_add_right he _)
  simp only [energy,S,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let R := κ^2*(Q.rowSize i)^2/P
  have ht : Q.W q i ≤ 3*Q.W (fun a => q a + φ a) i + 48*R + 3*A^2*h^2*Q.W (base₀ u x) i := by
    have h := Q.W_phase hu hP hdu κ A D₀ hq i
    dsimp only at h
    unfold R φ
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  refine (log_row hε hε' hh hl (Q.pos i) (hg' i) hC (Q.W_nonnegative _ _)
    (by unfold R; positivity) (Q.W_nonnegative _ _) ht).trans_eq ?_
  unfold R B h
  ring

end DiagonalGauge
end MAKH.AB
