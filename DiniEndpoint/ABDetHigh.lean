module
public import DiniEndpoint.ABDetOperator
public import DiniEndpoint.ABDetYoung

/-! The lower inequality for the logarithm of the top real eigenvalue. -/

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
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x
namespace DiagonalGauge

def smallError (P : DiagonalGauge n J ωg u F x) (hJ : IsComplexField J)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : NormalAt) (V : Tx) (C l : ℝ) : Prop :=
  let W := normalField N V
  let f := Scalar.of_global hu x
  ∀ i, |errSecond f W (P.fx i)| + |errSecond f W (P.fy hJ i)| +
    |errDrift f W (polar hJ (P.fx i) (P.fx i))| ≤ 300*(C:ℝ)^4*l

def commConstant (C : ℝ) := 4*(C+2)*(C:ℝ)^2 + 150*(C:ℝ)^4
def highConstant (n : ℕ) (C : ℝ) := (2*n*(8*C*C))^2 + commConstant C

private theorem scalar_commute {l a b e r₁ r₂ r₃ : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (hε' : ε ≤ 1)
    (he : 2*a = 4*b + r₁ + r₂ + r₃)
    (hb : 2*b/l ≤ e + 4*(C+2)*(C:ℝ)^2/ε)
    (hr : |r₁|+|r₂|+|r₃| ≤ 300*(C:ℝ)^4*l) :
    a/l ≤ e + commConstant C/ε := by
  have h : (r₁ + r₂ + r₃)/l ≤ 300*(C:ℝ)^4 := (div_le_iff₀ hl).mpr
    ((add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)).trans hr)
  have hs := le_div_self (show 0 ≤ 150*(C:ℝ)^4 by positivity) hε hε'
  unfold commConstant
  rw [add_div]
  rw [show a/l = 2*b/l + (r₁+r₂+r₃)/l/2 by
    rw [div_right_comm _ l 2,← add_div]
    congr 1
    linarith only [he]]
  linarith only [h,hs,hb]

theorem commutation (P : DiagonalGauge n J ωg u F x) (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hl : 1 ≤ s.l s.k) (hε : 0 < ε) (hε' : ε ≤ 1) (hC : 0 ≤ C) (hp : P.controls C)
    (hH : ∀ X Y, |H u x X Y| ≤ C*s.l s.k * ‖X‖ * ‖Y‖)
    (hr : P.smallError hJ hu N (s.e s.k) C (s.l s.k)) (i : Fin n) :
    let V := s.e s.k
    let l := s.l s.k
    let X := P.col i
    let Y := J x X
    let T := fderiv ℝ (moving u N.frame) 0
    ((deriv (deriv (P.curve V)) 0 i i).re - P.principal N V i)/l ≤
      ε * (‖s.xi T X Y‖^2/l^2 + U l s.transverse (s.d T X Y)) + commConstant C/ε := by
  intro V l X Y T
  have hh (i : ι) (Z : Tx) : H u x (s.e i) Z = s.l i * ⟪s.e i,Z⟫ := by
    rw [← moving_center hu N.smooth.1,s.eigen]
  have ha (i : ι) : -(C*s.l s.k) ≤ s.l i := by
    have h := hH (s.e i) (s.e i)
    rw [← moving_center hu N.smooth.1,s.eval,s.e.orthonormal.1,mul_one,mul_one] at h
    exact (abs_le.mp h).1
  let W := normalField N V
  have hv : ‖W.val x‖ ≤ 1 := by unfold W V; rw [normal_center,s.e.orthonormal.1]
  have h₁ := (hp (P.fx i) ⟨.inl (.inl i),rfl⟩ W hv).2.1
  have h₂ := (hp (P.fy hJ i) ⟨.inl (.inr i),rfl⟩ W hv).2.1
  exact scalar_commute (zero_lt_one.trans_le hl) hε hε'
    (P.diagonal_exchange hJ hg hu N V (hh s.k) i)
    (s.mixed_young T X Y _ _ hl hε hC ha h₁ h₂) (hr i)

theorem log_high (P : DiagonalGauge n J ωg u (fun y => f y+(u y-w y)/t) x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hf : ContMDiff I₀ 𝓘(ℝ) 2 f) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hw' : ContMDiff I₀ 𝓘(ℝ) 2 w)
    (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hl : 1 ≤ s.l s.k) (hε : 0 < ε) (hε' : ε ≤ 1) (hC : 0 ≤ C) (hp : P.controls C)
    (hR : GeoPath.CurvatureBound I₀ M C)
    (hH : ∀ X Y, |H u x X Y| ≤ C*s.l s.k * ‖X‖ * ‖Y‖)
    (hdv : ∀ X, |mvfderiv I₀ u x X| ≤ C*s.l s.k * ‖X‖)
    (hr : P.smallError hJ hu N (s.e s.k) C (s.l s.k))
    (hsmall : 3/2 + mvfderiv I₀ u x (TwoPoint.raw J x (s.e s.k) (s.e s.k))/2 ≤ ε*s.l s.k)
    (hf' : -μ/t ≤ H f x (s.e s.k) (s.e s.k)) :
    let V := s.e s.k
    let l := s.l s.k
    let q := fun a => Real.log (s.support (moving u N.frame) a);
    -4*ε * P.energy q - l⁻¹ * (∑ i, P.W q i) - highConstant n C/ε * P.mass +
      (1 - H w x V V/l - μ/l)/t ≤ P.L q := by
  intro V l q
  let T := fderiv ℝ (moving u N.frame) 0
  let Y := fun i => J x (P.col i)
  let d := fun i => s.d T (P.col i) (Y i)
  let ξ := fun i => s.xi T (P.col i) (Y i)
  have hl' := zero_lt_one.trans_le hl
  have hV : ‖V‖ = 1 := s.e.orthonormal.1 _
  have hx : H u x V V = l := by unfold V l; rw [← moving_center hu N.smooth.1,s.eval]
  obtain ⟨b,hb,hb'⟩ := P.adapted hd hJ hw hg
  have hj := J_norm hJ hw hg (x:=x)
  have hz := s.zeta_norm (hJ.2 x) hj
  have hv := (nu_norm b V).trans (by rw [hV,one_pow])
  have hA := P.coefficient hJ hw hg (hu.of_le (by simp)) hb hb' V
  rw [hV,one_pow,hx,← moving_center hu N.smooth.1,s.zeta_eval (hJ.2 x) hj] at hA
  have hA' : ∑ j, P.g j * ‖nu b V j‖^2 =
      1 + (l + (∑ i, s.transverse i * s.zeta (J x) i ^ 2) +
        mvfderiv I₀ u x (TwoPoint.raw J x V V))/2 := by
    simpa only [nu,Complex.norm_conj] using hA
  have herr (i : Fin n) :
      ‖ξ i - rowTerm (s.zeta (J x)) (nu b V) (d i) (deriv (P.curve V) 0 i)‖ ≤ 2*n*(8*C*C)*l := by
    refine (s.row_error (hJ.2 x) hj b hb' T _ _ _
      (P.first_bound hd hJ hw hg hu N hb hb' hC (mul_nonneg hC hl'.le) hR hp hH hdv V hV.le i)).trans_eq ?_
    unfold l
    ring
  have h := P.log_support hf (hu.of_le (by simp)) hw' V hl' hx hε hε'
    (fun k => s.top (k : s.Other)) _ _ d ξ (P.principal N V)
    hz hv hA' hsmall herr (P.commutation hJ hg hu N s hl hε hε' hC hp hH hr) hf'
  have hop (i : Fin n) := P.log_entry hu N s hl' i
  unfold energy L mass highConstant q
  simp only [(hop _).1,(hop _).2]
  exact h

end DiagonalGauge
end MAKH.AB
