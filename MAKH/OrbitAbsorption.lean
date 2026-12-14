module

public import MAKH.OrbitAbsorptionScalar
public import MAKH.OrbitIntrinsic

@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg : TwoField E M}
  {φ : M → ℝ} {x : M} {B C N r L p q a d : ℝ} 

open MAKH.TwoPoint MAKH.OrbitCenter

set_option synthInstance.maxSize 4096

set_option maxHeartbeats 4000000 in
/-- The paired intrinsic second variation is bounded by the difference
of projected forms once the endpoint estimate has been established.
The scalar S can in particular be the integral of endProjected. -/
theorem radial_absorption {h : ℝ → TangentSpace I₀ x}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hφx : φ x ≤ 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N) (hn : ∀ v, ‖nablaJ J x v‖ ≤ N * ‖v‖)
    (hr : 0 < r) (hL : 0 < L) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : -1 ≤ q) (hq' : q ≤ 0)
    (hh : ContinuousOn h Paired.segment) (hsize : ∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r)
    (hc : cost intervalLaw id B h = r^2)
    (ha : 2*(absorptionConstant B C N + 1) ≤ a)
    (hd : 2*(absorptionConstant B C N)^2 ≤ d) (hd' : 0 < d)
    (P : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x X t)) (X : TangentSpace I₀ x)
    (hX : ‖X‖ = 1) (S : ℝ) :
    let w := fun y => profilePhi a d (φ y)
    let W := base (I:=I₀) w x
    let ξ := fderiv ℝ W 0
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    let c := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    let t := |ξ X|+|ξ (J x X)|
    let R := fun Z z => deriv (deriv (φ ∘ Accel.endpoint x Z (P Z) (h z) (H Z z))) 0
    absorptionConstant B C N * (r+L⁻¹) * t^2 ≤ 1 →
    S - 2 - mvfderiv I₀ φ x (raw J x X X) - L*r^2*ξ (raw J x X X) -
      C*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤
      (∫ z, R X z ∂intervalLaw) + (∫ z, R (J x X) z ∂intervalLaw) →
    radialValue x φ w B r p q L h H P X + radialValue x φ w B r p q L h H P (J x X) ≤
      c * projected J φ x X - S := by
  intro w W ξ H c t R hs hR
  have ho (Z : TangentSpace I₀ x) : ‖J x Z‖ = ‖Z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have hsk (Z : TangentSpace I₀ x) : inner ℝ Z (J x Z) = 0 := by
    rw [← hg,hj.2,map_neg]
    linarith only [hw.2.1 x Z Z]
  have hcost := absorption_cost (V:=TangentSpace I₀ x) (j:=J x) (d:=nablaJ J x) (h:=h) (C:=C) hB hN hn hr hp hp' hq hq' hh hsize hc ho hsk
    (hj.2 x) ξ X hX
  let U := base (I:=I₀) φ x
  let l := a * Real.exp (-d*φ x)
  let Y := raw J x X X
  let A := projected J φ x X
  have h₀ : 0 ≤ absorptionConstant B C N := absorption_nonneg hB hC hN
  have h₁ : C ≤ absorptionConstant B C N := by
    unfold absorptionConstant
    dsimp only
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hl : 2*(absorptionConstant B C N + 1) ≤ l := by
    have ha' : 0 ≤ a := (show 0 ≤ 2*(absorptionConstant B C N + 1) by positivity).trans ha
    refine ha.trans (le_mul_of_one_le_right ha' ?_)
    exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd'.le) hφx)
  have hu : ContDiffAt ℝ 2 U 0 := (base_smooth hφ x).contDiffAt.of_le (by simp)
  have hΦ : ContDiffAt ℝ 2 (profilePhi a d) (U 0) :=
    (profilePhi_smooth a d).contDiffAt.of_le (by simp)
  have hl₁ : deriv (profilePhi a d) (U 0) = l := by
    rw [(profilePhi_derivatives a d hd').2.1]
    simp only [U,base_zero,l]
  have hl₂ : deriv (deriv (profilePhi a d)) (U 0) = -d*l := by
    rw [(profilePhi_derivatives a d hd').2.2,hl₁]
  have hsum : hessian I₀ φ x X X + hessian I₀ φ x (J x X) (J x X) = A - 2 - mvfderiv I₀ φ x Y := by
    unfold A projected Y
    rw [hX]
    ring
  have he : Jet.d2 U 0 X X + Jet.d2 U 0 (J x X) (J x X) = 2*(A/2-1)-fderiv ℝ U 0 Y := by
    unfold U
    rw [(central_jet hφ x X).2,(central_jet hφ x (J x X)).2,(central_jet hφ x Y).1,hsum]
    ring
  have hcancel : Jet.d2 W 0 X X + Jet.d2 W 0 (J x X) (J x X) + ξ Y =
      l*(A-2)-d*l*((fderiv ℝ U 0 X)^2+(fderiv ℝ U 0 (J x X))^2) := by
    rw [show l*(A-2) = 2*l*(A/2-1) by ring]
    exact Paired.center_cancel (J:=J x) (A:=A/2) hu hΦ hl₁ hl₂ X Y he
  have hξ (Z : TangentSpace I₀ x) : ξ Z = l*fderiv ℝ U 0 Z :=
    (Paired.weight_chain hu hΦ hl₁ hl₂ Z).1
  have ht : t = |l*fderiv ℝ U 0 X|+|l*fderiv ℝ U 0 (J x X)| := by
    unfold t
    rw [hξ,hξ]
  have hcmp := absorb_twice hC h₁ hr hL hl hd ht hs hsum hcancel hcost hR
  refine le_trans ?_ hcmp
  apply le_of_eq
  unfold radialValue R H ξ W
  dsimp only
  ring

end MAKH.Profile
