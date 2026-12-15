module
public import DiniEndpoint.ABDetLiftJets
public import DiniEndpoint.ABDetLiftScalar
public import DiniEndpoint.ABLLLog
public import DiniEndpoint.ABPeak
public import DiniEndpoint.ABAUXPower

/-! The horizontal penalty bound with the scale-independent reciprocal coefficient. -/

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
variable {U m K L R β e D₀ : ℝ} {p : ℕ}
open Auxiliary
local notation "b" => base (I:=I₀)
local notation "ph" => Auxiliary.phase E

theorem lift_penalty {z : Tx} {T : Tx →L[ℝ] Tx}
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hC : 0 ≤ C) (hcurv : GeoPath.CurvatureBound I₀ M C) (hQ : Q.controls C)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hF : ContMDiff I₀ 𝓘(ℝ) 2 F) (hP : 0 < P)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (he : -e ≤ mvfderiv I₀ F x (mgradient I₀ u x)/P)
    (hκ : 0 ≤ κ) (hk : κ ≤ 1/64) (hA : 1 ≤ A)
    (hc : 0 ≤ cap p m (ph P κ A D₀ u x)) (hc' : cap p m (ph P κ A D₀ u x) ≤ U)
    (hh : Real.exp (A*(D₀-u x)) ≤ U)
    (he' : 0 ≤ e) (hb : 0 ≤ L^3*β) (hb' : L^3*β ≤ 1)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hRaw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hT : ‖T‖ ≤ R*‖z‖) :
    let c := fun y => cap p m (ph P κ A D₀ u y)
    Q.lift T (fun a => (K/2)*‖a.2‖^2*b (penaltyAt L β c) x a.1) z ≤
      K*‖z‖^2*penaltyConstant n R C A U*(1+Q.mass+Q.energy (b u x)+e) := by
  intro c
  let φ := b (ph P κ A D₀ u) x
  let d := L^3 * β
  let r := m ^ (1/(p:ℝ))
  let f := fun a => r*Real.exp (-φ a)+d
  have hφ : ContDiffAt ℝ 2 φ 0 := phase_base hu P κ A D₀
  have hf : ContDiffAt ℝ 2 f 0 := (contDiffAt_const.mul hφ.neg.exp).add contDiffAt_const
  have h₀ : c x = r*Real.exp (-φ 0) := by simp only [φ,base_zero,c,cap,r]
  have h₁ : f 0 = c x + d := by rw [h₀]
  have hdf (V : Tx) : fderiv ℝ f 0 V = -(c x)*fderiv ℝ φ 0 V := by
    have h := Profile.dependent_affine (α:=r) (β:=d) (g:=f)
      hφ.neg.exp (EventuallyEq.refl _ _)
    rw [h.1,fderiv_exp (hφ.neg.differentiableAt (by simp)),h₀]
    simp only [fderiv_fun_neg,_root_.smul_apply,smul_eq_mul,_root_.neg_apply]
    ring
  have hLf : Q.L f = c x * (-Q.L φ + Q.energy φ) := by
    have h := Q.L_exp_mul hφ (-1)
    simp only [neg_mul,one_mul,even_two.neg_pow,one_pow] at h
    unfold f
    rw [Q.L_affine hφ.neg.exp,h₀]
    rw [h]
    ring
  have hg' := Q.L_graph hd hJ hw hg hf hdf hc (by rw [h₁]; exact le_add_of_nonneg_right hb)
    hR hRaw hT
  rw [hLf,h₁] at hg'
  have hlow := Q.phase_lower hd hJ hw hg hC hcurv hQ hu hF hP hdu he hκ A D₀
  have hgrad := Q.phase_energy hu hP hdu κ A D₀
  have hscalar := penalty_scalar (R:=R) hC hP hκ hk hA Q.S_nonnegative Q.mass_ge_zero
    (Q.energy_ge_zero _) he' hc hc' (Real.exp_pos _).le hh hb' hlow hgrad
  have hnn := penaltyConstant_nonneg (n:=n) (R:=R) hC (zero_le_one.trans hA) (hc.trans hc')
  change Q.L (fun a => (K/2)*‖z+T a‖^2*f a) ≤ _
  simp only [mul_assoc (K/2)]
  rw [Q.L_const_mul ((sq_graph_smooth z T).mul hf)]
  apply (mul_le_mul_of_nonneg_left (hg'.trans
    (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _))) (by positivity : 0 ≤ K/2)).trans
  have hm := Q.mass_ge_zero
  have hq := Q.energy_ge_zero (b u x)
  linarith only [show 0 ≤ K*‖z‖^2*penaltyConstant n R C A U*(1+Q.mass+Q.energy (b u x)+e)
    by positivity]

end DiagonalGauge
end MAKH.AB
