module
public import DiniEndpoint.ABLLUniform
public import DiniEndpoint.ABLLAbsorb
public import DiniEndpoint.ABDetEnergy

/-! The pointwise differential inequality for the weighted largest eigenvalue. -/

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

variable {K κ A D₀ e ε₀ : ℝ} {p : ℕ}

theorem high_diff (Q : DiagonalGauge n J ωg u (fun y => f y+(u y-w y)/t) x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hgeo : GeoBounds n hw R C B) (hQ : Q.controls C)
    (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hw' : ContMDiff I₀ 𝓘(ℝ) 2 w)
    (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hP : 1 ≤ P) (hl : P ≤ s.l s.k) (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (hK : 0 < K) (hκ : 0 < κ) (hk : κ ≤ 1/64) (hk' : B*κ^2 ≤ κ/4)
    (hε : 0 < ε₀) (hε' : ε₀ ≤ 1/10) (hε'' : B*ε₀ ≤ 1/2)
    (hA : 1 ≤ A) (hA' : B/ε₀+B*κ ≤ A/2) (hp : B ≤ (p:ℝ))
    (hh : 1 ≤ Real.exp (A*(D₀-u x)))
    (hsmall : 3/2 + √P*R ≤ ε₀/Real.exp (A*(D₀-u x))*s.l s.k)
    (herr : let h := Real.exp (A*(D₀-u x))
            n*A*h + B*A^2*h^2*P/s.l s.k ≤ κ*(s.l s.k/(2*C))/P/2)
    (hf' : -μ/t ≤ H f x (s.e s.k) (s.e s.k))
    (he : -e ≤ mvfderiv I₀ (fun y => f y+(u y-w y)/t) x (mgradient I₀ u x)/P) :
    let V := s.e s.k
    let l := s.l s.k
    let φ := base (I:=I₀) (Auxiliary.phase E P κ A D₀ u) x
    let Y := fun a => weight p (s.support (moving u N.frame) a / K) (φ a)
    κ/(8*C)*Y 0*(Q.mass + Q.energy (base (I:=I₀) u x) + l/P) +
      p*Y 0*((1 - H w x V V/l - μ/l)/t - κ*(2*e)) ≤ Q.L Y := by
  intro V l φ Y
  let h := Real.exp (A*(D₀-u x))
  let g := s.support (moving u N.frame)
  let q := fun a => Real.log (g a)
  have hP' := zero_lt_one.trans_le hP
  have hl' : 0 < l := hP'.trans_le hl
  have hC := zero_le_one.trans hgeo.cone
  have hε₁ : ε₀ ≤ 1 := hε'.trans (by norm_num)
  have h₁ : 0 < ε₀/h := div_pos hε (zero_lt_one.trans_le hh)
  have h₂ : ε₀/h ≤ 1 := (div_le_one (zero_lt_one.trans_le hh)).mpr (hε₁.trans hh)
  obtain ⟨hg',hS,hlog⟩ := Q.high_log_estimate hd hJ hw hg hf hu hw' N s hP hl hdu
    hgeo.raw_nonneg (hgeo.raw x) hgeo.large hQ hgeo.curvature hgeo.slope h₁ h₂ hsmall hf' hgeo.high
  have h0 : 0 < g 0 := by unfold g; rw [s.support_zero]; exact hl'
  have hs : ContDiffAt ℝ 2 g 0 := (s.support_smooth (moving_smooth hu N.pos N.smooth)).of_le (by simp)
  have hq : ContDiffAt ℝ 2 q 0 := hs.log h0.ne'
  have hφ : ContDiffAt ℝ 2 φ 0 := phase_base hu P κ A D₀
  have hchain := Q.L_weight hs hφ h0 hK p
  have hF : ContMDiff I₀ 𝓘(ℝ) 2 (fun y => f y+(u y-w y)/t) :=
    hf.add (((hu.of_le (by simp)).sub hw').div_const t)
  have hφ' := Q.phase_lower hd hJ hw hg hC hgeo.curvature hQ hu hF hP' hdu he hκ.le A D₀
  have hgrad := Q.log_energy hd hJ hw hg hu hP' hdu κ A D₀ hε.le hε₁ hh hl' hC hg' hq
  have hY : 0 ≤ Y 0 := by
    unfold Y weight
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_max_right _ _) _)
  have hT := Q.energy_ge_zero (fun a => q a + φ a)
  have hG := Q.energy_ge_zero (base (I:=I₀) u x)
  have hS' := (by positivity : 0 ≤ l/(2*C)).trans hS
  have hM := Q.mass_ge_zero
  apply high_absorption hgeo.bone hgeo.cone hP' hl' hκ.le (hk.trans (by norm_num)) hk'
    hε'' hA hA' hp hh hS hM hG hT hY herr hlog _ _ hchain
  · apply le_trans hgrad
    have hB := hgeo.energy
    gcongr
  · apply le_trans _ hφ'
    have hB := hgeo.speed
    gcongr

end DiagonalGauge
end MAKH.AB
