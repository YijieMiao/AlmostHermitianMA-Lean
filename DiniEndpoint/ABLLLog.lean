module
public import DiniEndpoint.ABLLHigh
public import DiniEndpoint.ABDetChain

/-! Geometric logarithmic estimate and the chain rule for its weighted support. -/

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


namespace DiagonalGauge

variable {P R B : ℝ} [DecidableEq ι]

omit [IsRiemannianManifold I₀ M] [CompactSpace M] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem mass_ge_zero (Q : DiagonalGauge n J ωg u F x) : 0 ≤ Q.mass :=
  Finset.sum_nonneg fun i _ => inv_nonneg.mpr (Q.pos i).le

omit [IsRiemannianManifold I₀ M] [CompactSpace M] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem energy_ge_zero (Q : DiagonalGauge n J ωg u F x) (g : Tx → ℝ) : 0 ≤ Q.energy g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (Q.pos i).le)
    (by unfold W; positivity)

theorem high_log_estimate (Q : DiagonalGauge n J ωg u (fun y => f y+(u y-w y)/t) x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hw' : ContMDiff I₀ 𝓘(ℝ) 2 w)
    (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hP : 1 ≤ P) (hl : P ≤ s.l s.k) (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (hR : 0 ≤ R) (hraw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hC : 3+2*R ≤ C) (hp : Q.controls C)
    (hc : GeoPath.CurvatureBound I₀ M C) (hc' : CurvatureSlope I₀ M C)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hsmall : 3/2 + √P*R ≤ ε*s.l s.k)
    (hf' : -μ/t ≤ H f x (s.e s.k) (s.e s.k)) (hB : highConstant n C ≤ B) :
    let V := s.e s.k
    let l := s.l s.k
    let q := fun a => Real.log (s.support (moving u N.frame) a)
    (∀ i, Q.g i ≤ C*l) ∧ l/(2*C) ≤ Q.S ∧
    -4*ε * Q.energy q - l⁻¹ * (∑ i, Q.W q i) - B/ε * Q.mass +
      (1 - H w x V V/l - μ/l)/t ≤ Q.L q := by
  intro V l q
  have h1 : 1 ≤ C := by linarith
  have hl' := hP.trans hl
  obtain ⟨hH,hdv,hg',hr⟩ := Q.high_bounds hd hJ hw hg hu N s hP hl hdu hR hraw hC
  have her := Q.smallError_of_controls hd hJ hw hg hu N s hl' h1 hp hc hc' hH hdv
  have hsm := (hr (s.e s.k) (s.e.orthonormal.1 _)).trans hsmall
  refine ⟨hg',Q.S_lower hd hJ hw hg hu N s (zero_lt_one.trans_le hl')
    (zero_lt_one.trans_le h1) hg',?_⟩
  exact le_trans (add_le_add_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB hε.le) Q.mass_ge_zero) _) _)
    (Q.log_high hd hJ hw hg hf hu hw' N s hl' hε hε' (zero_le_one.trans h1) hp hc hH hdv her hsm hf')

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem L_weight (Q : DiagonalGauge n J ωg u F x) {g φ : Tx → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hφ : ContDiffAt ℝ 2 φ 0)
    (hg' : 0 < g 0) {K : ℝ} (hK : 0 < K) (p : ℕ) :
    let Y := fun a => weight p (g a / K) (φ a)
    let q := fun a => Real.log (g a)
    Q.L Y = p*Y 0*(Q.L q+Q.L φ) + (p:ℝ)^2*Y 0*Q.energy (fun a => q a + φ a) := by
  intro Y q
  let Z := fun a => q a + φ a
  have hq : ContDiffAt ℝ 2 q 0 := hg.log hg'.ne'
  have hZ : ContDiffAt ℝ 2 Z 0 := hq.add hφ
  have he : Y =ᶠ[𝓝 0] fun a => (K^p)⁻¹ * Real.exp (p * Z a) := by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hg')] with a ha
    have hh : 0 < g a := ha
    unfold Y weight Z q
    rw [max_eq_left (div_pos hh hK).le,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_add, Real.exp_log hh,div_pow,div_eq_mul_inv,mul_pow]
    ring
  rw [Q.L_congr he,Q.L_const_mul ((contDiffAt_const.mul hZ).exp),Q.L_exp_mul hZ,
    he.self_of_nhds]
  unfold Z
  rw [Q.L_add hq hφ]
  ring

end DiagonalGauge
end MAKH.AB
