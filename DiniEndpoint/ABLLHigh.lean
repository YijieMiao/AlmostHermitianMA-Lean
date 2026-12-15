module
public import DiniEndpoint.ABLLCombined
public import DiniEndpoint.ABDetBochner
public import MAKH.TraceConverseNorm

/-! High scores, the Hessian bound, and the lower bound on the weighted sum of squares. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x


theorem score_lower {p : ℕ} {q W z K : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hq : q ≤ W) (hs : 1/8 ≤ weight p (z/K) q) :
    Real.exp (-W)/8 * K ≤ z := by
  have hz : 0 < z/K := by
    by_contra! h
    rw [weight,max_eq_right h,zero_pow hp.ne',mul_zero] at hs
    norm_num at hs
  rw [weight,max_eq_left hz.le,Real.exp_nat_mul,← mul_pow] at hs
  have he : 1/8 ≤ Real.exp q * (z/K) := by
    by_contra! h
    exact (not_lt_of_ge hs) ((pow_le_of_le_one (by positivity) (by linarith) hp.ne').trans_lt h)
  rw [← le_div_iff₀ hK,Real.exp_neg]
  rw [div_eq_mul_inv,inv_mul_le_iff₀ (Real.exp_pos _)]
  have hb := he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq) hz.le)
  simpa only [one_div] using hb

namespace DiagonalGauge

variable {P R : ℝ}

theorem high_bounds (Q : DiagonalGauge n J ωg u F x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hP : 1 ≤ P) (hl : P ≤ s.l s.k) (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (hR : 0 ≤ R) (hraw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hC : 3+2*R ≤ C) :
    (∀ X Y, |H u x X Y| ≤ C*s.l s.k * ‖X‖ * ‖Y‖) ∧
    (∀ X, |mvfderiv I₀ u x X| ≤ C*s.l s.k * ‖X‖) ∧
    (∀ i, Q.g i ≤ C*s.l s.k) ∧
    (∀ X : Tx, ‖X‖ = 1 → 3/2+mvfderiv I₀ u x (TwoPoint.raw J x X X)/2 ≤ 3/2+√P*R) := by
  obtain ⟨b,hb,hb'⟩ := Q.adapted hd hJ hw hg
  have hP' := zero_le_one.trans hP
  have hL := hP.trans hl
  have hL' := zero_le_one.trans hL
  have hc : 0 ≤ C := by linarith only [hC,hR]
  have htop (X : Tx) (hX : ‖X‖ = 1) : H u x X X ≤ s.l s.k := by
    rw [← moving_center hu N.smooth.1]
    simpa only [hX,one_pow,mul_one] using s.upper X
  have hs : √P ≤ s.l s.k := by
    have h := Real.sq_sqrt hP'
    nlinarith only [h,hP,hl,sq_nonneg (√P - 1)]
  have hR' := mul_le_mul_of_nonneg_right hs hR
  have hC' := mul_le_mul_of_nonneg_right hC hL'
  have hr (X : Tx) (hX : ‖X‖ = 1) :
      |mvfderiv I₀ u x (TwoPoint.raw J x X X)| ≤ 2*√P*R := by
    have h := hraw X X
    rw [hX,mul_one,mul_one] at h
    exact ((mvfderiv I₀ u x).le_opNorm _).trans (mul_le_mul hdu h (norm_nonneg _) (by positivity))
  refine ⟨?_,?_,?_,?_⟩
  · apply (TwoPoint.norm_hessian_iff (mul_nonneg hc hL')).mp
    apply TwoPoint.norm_hessian_of_diagonal (hu.of_le (by simp)) (mul_nonneg hc hL')
    intro X hX
    have hpos := Q.coefficient hJ hw hg (hu.of_le (by simp)) hb hb' X
    have hn : 0 ≤ ∑ j, Q.g j * ‖coordinates b X j‖^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (Q.pos i).le (sq_nonneg _))
    rw [hpos,hX,one_pow] at hn
    have hj : ‖J x X‖ = 1 := (J_norm hJ hw hg X).trans hX
    rw [abs_le]
    constructor <;> linarith only [hL,hC',hR',hn,htop X hX,htop _ hj,
      (abs_le.mp (hr X hX)).2,mul_nonneg hL' hR]
  · intro X
    exact ((mvfderiv I₀ u x).le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (hdu.trans (by linarith only [hC',hs,hL,mul_nonneg hL' hR])) (norm_nonneg _))
  · intro i
    have he := Q.op_solution hJ hg hu i
    rw [Q.op_base hu] at he
    have hx := Q.col_norm hd hJ hw hg i
    have hy := (J_norm hJ hw hg (Q.col i)).trans hx
    linarith only [hL,hC',hR',he,htop _ hx,htop _ hy,
      (abs_le.mp (hr _ hx)).2,mul_nonneg hL' hR]
  · intro X hX
    linarith only [(abs_le.mp (hr _ hX)).2]

theorem S_lower (Q : DiagonalGauge n J ωg u F x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hl : 0 < s.l s.k) (hC : 0 < C) (hg' : ∀ i, Q.g i ≤ C*s.l s.k) :
    s.l s.k/(2*C) ≤ Q.S := by
  obtain ⟨b,hb,hb'⟩ := Q.adapted hd hJ hw hg
  let V := s.e s.k
  let B := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ u) x
  have hv : ‖V‖ = 1 := s.e.orthonormal.1 s.k
  have hcol (Y : Tx) : (s.l s.k * ⟪V,Y⟫)^2 ≤ ‖B Y‖^2 := by
    have hh : s.l s.k * ⟪V,Y⟫ = ⟪B Y,V⟫ := by
      rw [← s.eigen s.k Y,moving_center hu N.smooth.1,hessian_symm x (hu.of_le (by simp) x)]
      rw [hessian_def]
    have he := abs_real_inner_le_norm (B Y) V
    rw [hv,mul_one] at he
    rw [hh,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  have h1 : (s.l s.k)^2 ≤ ∑ i, ‖B (b i)‖^2 := by
    calc
      _ = (s.l s.k)^2 * ⟪V,V⟫ := by rw [real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
      _ = ∑ i, (s.l s.k * ⟪V,b i⟫)^2 := by
        rw [← b.sum_inner_mul_inner,Finset.mul_sum]
        simp only [real_inner_comm V,pow_two]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hcol (b i))
  have h2 : (s.l s.k)^2 ≤ 2*(C*s.l s.k)*Q.S := by
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib] at h1
    rw [S,Finset.mul_sum]
    apply h1.trans
    apply Finset.sum_le_sum
    intro i _
    have he : ‖B (b (.inl i))‖^2 + ‖B (b (.inr i))‖^2 = 2*(Q.rowSize i)^2 := by
      simp only [hb',hb,rowSize,B]
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [he]
    have hi := Q.pos i
    have hq : 1 ≤ C*s.l s.k*(Q.g i)⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hi).mpr (hg' i)
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (Q.rowSize i))]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hl
  linarith only [h2]

end DiagonalGauge
end MAKH.AB
