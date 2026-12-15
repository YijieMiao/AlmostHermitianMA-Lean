module
public import DiniEndpoint.ABDetLift
public import DiniEndpoint.ABDetPhase

/-! Product jets on the horizontal graph and a quadratic estimate. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096


section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {f g : V → ℝ} {z : V} {T : V →L[ℝ] V}

theorem jet_product (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (X : V) :
    Jet.d2 (fun a => f a * g a) 0 X X = f 0 * Jet.d2 g 0 X X + g 0 * Jet.d2 f 0 X X +
      2 * fderiv ℝ f 0 X * fderiv ℝ g 0 X := by
  have he : fderiv ℝ (f*g) =ᶠ[𝓝 0] f • (fderiv ℝ g) + g • (fderiv ℝ f) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hz
    exact fderiv_mul (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.smul
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  have hd' := (hg.differentiableAt (by simp)).hasFDerivAt.smul
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  change Jet.d2 (f*g) 0 X X = _
  rw [Jet.d2,he.fderiv_eq,(hd.add hd').fderiv]
  simp only [Jet.d2,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem sq_graph_smooth (z : V) (T : V →L[ℝ] V) :
    ContDiffAt ℝ 2 (fun a => ‖z + T a‖^2) 0 :=
  (contDiffAt_const.add T.contDiff.contDiffAt).norm_sq ℝ

theorem sq_graph_jets (z : V) (T : V →L[ℝ] V) (X : V) :
    let J := fun a => ‖z + T a‖^2
    fderiv ℝ J 0 X = 2 * ⟪z,T X⟫ ∧ Jet.d2 J 0 X X = 2 * ‖T X‖^2 := by
  intro J
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => z + s • T X) (T X) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (T X)).const_add z)
  have hd : deriv (fun t : ℝ => J (t • X)) = fun t => 2 * ⟪z+t • T X,T X⟫ := by
    funext t
    simpa only [J,map_smul] using (h t).norm_sq.deriv
  obtain ⟨h₁,h₂⟩ := directional_jet (sq_graph_smooth z T) X
  change deriv (fun t : ℝ => J (t • X)) 0 = fderiv ℝ J 0 X at h₁
  change deriv (deriv (fun t : ℝ => J (t • X))) 0 = Jet.d2 J 0 X X at h₂
  rw [← h₁,← h₂,hd]
  have he := ((HasDerivAt.inner ℝ (h 0) (hasDerivAt_const (0:ℝ) (T X))).const_mul 2).deriv
  simp only [zero_smul,add_zero,inner_zero_right,zero_add,real_inner_self_eq_norm_sq] at he ⊢
  exact ⟨trivial,he⟩

theorem cross_graph (z X : V) (t : ℝ) :
    -t * (2*⟪z,X⟫) ≤ ‖z‖^2 * (t^2/2) + 2*‖X‖^2 := by
  have h : -t * ⟪z,X⟫ ≤ |t| *(‖z‖*‖X‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have h₂ := sq_nonneg (|t| *‖z‖ - 2*‖X‖)
  rw [sub_sq,mul_pow,sq_abs] at h₂
  linarith only [h,h₂]

end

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

variable {c R : ℝ}

theorem op_graph {f φ : Tx → ℝ} {z : Tx} {T : Tx →L[ℝ] Tx}
    (hf : ContDiffAt ℝ 2 f 0)
    (hdf : ∀ V, fderiv ℝ f 0 V = -c*fderiv ℝ φ 0 V)
    (hc : 0 ≤ c) (hc' : c ≤ f 0) (hR : 0 ≤ R)
    (hRaw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hT : ‖T‖ ≤ R*‖z‖) (i : Fin n) (hx : ‖Q.col i‖ = 1) (hy : ‖J x (Q.col i)‖ = 1) :
    Q.op (fun a => ‖z+T a‖^2*f a) i ≤
      ‖z‖^2 * (Q.op f i + c*Q.W φ i + (7*f 0*R^2)) := by
  let X := Q.col i
  let Y := J x X
  let B := TwoPoint.raw J x X X
  have ht (V : Tx) (hv : ‖V‖ = 1) : ‖T V‖^2 ≤ R^2*‖z‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((T.le_opNorm V).trans (by rw [hv,mul_one];exact hT)) _
  have hb : ⟪z,T B⟫ ≤ R^2*‖z‖^2 := by
    have hr : ‖B‖ ≤ R := by simpa only [hx,mul_one] using hRaw (Q.col i) (Q.col i)
    have ht' : ‖T B‖ ≤ R*‖z‖*R := (T.le_opNorm B).trans
      (mul_le_mul hT hr (norm_nonneg _) (by positivity))
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ht' (norm_nonneg _)).trans_eq (by ring))
  have hf₀ := hc.trans hc'
  have hcross (V : Tx) (hv : ‖V‖ = 1) :
      ‖T V‖^2*f 0 + (2*⟪z,T V⟫)*fderiv ℝ f 0 V ≤
        ‖z‖^2*(c*(fderiv ℝ φ 0 V)^2/2+3*f 0*R^2) := by
    rw [hdf V]
    linarith only [mul_le_mul_of_nonneg_left (cross_graph z (T V) (fderiv ℝ φ 0 V)) hc,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖T V‖),mul_le_mul_of_nonneg_right (ht V hv) hf₀]
  have hG := sq_graph_smooth z T
  simp only [op,W,jet_product hG hf,fderiv_fun_mul (hG.differentiableAt (by simp))
    (hf.differentiableAt (by simp)),_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    (sq_graph_jets z T _).1,(sq_graph_jets z T _).2,map_zero,add_zero]
  linarith only [hcross X hx,hcross Y hy,mul_le_mul_of_nonneg_left hb hf₀]

theorem L_graph {f φ : Tx → ℝ} {z : Tx} {T : Tx →L[ℝ] Tx}
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hf : ContDiffAt ℝ 2 f 0) (hdf : ∀ V, fderiv ℝ f 0 V = -c*fderiv ℝ φ 0 V)
    (hc : 0 ≤ c) (hc' : c ≤ f 0) (hR : 0 ≤ R)
    (hRaw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hT : ‖T‖ ≤ R*‖z‖) :
    Q.L (fun a => ‖z+T a‖^2*f a) ≤
      ‖z‖^2 * (Q.L f + c*Q.energy φ + 7*f 0*R^2*Q.mass) := by
  simp only [L,energy,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hx := Q.col_norm hd hJ hw hg i
  have hy := (J_norm hJ hw hg (Q.col i)).trans hx
  apply (mul_le_mul_of_nonneg_left (Q.op_graph hf hdf hc hc' hR hRaw hT i hx hy)
    (inv_nonneg.mpr (Q.pos i).le)).trans_eq
  ring

end DiagonalGauge
end MAKH.AB
