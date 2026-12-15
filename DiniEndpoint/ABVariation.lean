module

public import DiniEndpoint.ABPeak

/-!
# The Hessian of the comparison at an interior maximum

The first Taylor polynomial uses a covector field l in the moving frame.
Only the derivative of l and the Hessian of the endpoint enter the
mixed variation. No differentiability of the largest eigenvalue is used.
-/

@[expose] public section
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB
set_option maxHeartbeats 1450000
section Model
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A c : V → ℝ} {l : V → V →L[ℝ] ℝ} {e : V × V → ℝ}
    {K b : ℝ} {a : V × V}

/-- The base summand A includes the support to the weighted maximum
and the term -b v. -/
def plane (K b : ℝ) (A c : V → ℝ) (l : V → V →L[ℝ] ℝ)
    (e : V × V → ℝ) (z : V × V) :=
  A z.1 + b * (e z - l z.1 z.2 - (K/2)*‖z.2‖^2*c z.1)

theorem plane_regular (ha : ContDiffAt ℝ 2 A a.1) (hc : ContDiffAt ℝ 2 c a.1)
    (hl : ContDiffAt ℝ 2 l a.1) (he : ContDiffAt ℝ 2 e a) (K b : ℝ) :
    ContDiffAt ℝ 2 (plane K b A c l e) a :=
  (ha.comp a contDiffAt_fst).add (contDiffAt_const.mul
    ((he.sub ((hl.comp a contDiffAt_fst).clm_apply contDiffAt_snd)).sub
      ((contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ)).mul (hc.comp a contDiffAt_fst))))

theorem vertical_derivative (ha : DifferentiableAt ℝ A a.1) (hc : DifferentiableAt ℝ c a.1)
    (hl : DifferentiableAt ℝ l a.1) (he : DifferentiableAt ℝ e a) (K b : ℝ) (U : V) :
    fderiv ℝ (plane K b A c l e) a (0,U) =
      b * (fderiv ℝ e a (0,U) - l a.1 U - K * inner ℝ a.2 U * c a.1) := by
  have hd := (ha.hasFDerivAt.comp a hasFDerivAt_fst).add
    (((he.hasFDerivAt.sub ((hl.hasFDerivAt.comp a hasFDerivAt_fst).clm_apply
      hasFDerivAt_snd)).sub ((((hasStrictFDerivAt_norm_sq a.2).hasFDerivAt.comp a
        hasFDerivAt_snd).const_mul (K/2)).mul
          (hc.hasFDerivAt.comp a hasFDerivAt_fst))).const_mul b)
  have hde := DFunLike.congr_fun hd.fderiv (0,U)
  change fderiv ℝ (plane K b A c l e) a (0,U) = _ at hde
  rw [hde]
  simp [innerSL_apply_apply]
  ring_nf
  simp

theorem plane_mixed (ha : ContDiffAt ℝ 2 A a.1) (hc : ContDiffAt ℝ 2 c a.1)
    (hl : ContDiffAt ℝ 2 l a.1) (he : ContDiffAt ℝ 2 e a)
    (K b : ℝ) (D : V × V) (U : V) :
    Jet.d2 (plane K b A c l e) a D (0,U) =
      b * (Jet.d2 e a D (0,U) - fderiv ℝ l a.1 D.1 U -
        K * (inner ℝ D.2 U * c a.1 + inner ℝ a.2 U * fderiv ℝ c a.1 D.1)) := by
  have h := plane_regular ha hc hl he K b
  have h₁ := ((h.fderiv_right (m:=1) le_rfl).differentiableAt_one.hasFDerivAt.clm_apply
    (hasFDerivAt_const (0,U) a (𝕜:=ℝ)))
  have he' := ((he.fderiv_right (m:=1) le_rfl).differentiableAt_one.hasFDerivAt.clm_apply
    (hasFDerivAt_const (0,U) a (𝕜:=ℝ)))
  have hl' := ((hl.differentiableAt (by simp)).hasFDerivAt.comp a hasFDerivAt_fst).clm_apply
    (hasFDerivAt_const U a (𝕜:=ℝ))
  have hu : HasFDerivAt (fun y : V × V => inner ℝ y.2 U)
      ((innerSL ℝ U).comp (snd ℝ V V)) a := by
    simp_rw [real_inner_comm U _]
    exact (innerSL ℝ U).hasFDerivAt.comp a hasFDerivAt_snd
  have h₂ := (((he'.sub hl').sub ((hu.const_mul K).mul
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp a hasFDerivAt_fst))).const_mul b)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [he.eventually (by simp),
      continuousAt_fst.eventually (ha.eventually (by simp)),
      continuousAt_fst.eventually (hl.eventually (by simp)),
      continuousAt_fst.eventually (hc.eventually (by simp))] with y ey ay ly cy
    exact vertical_derivative (ay.differentiableAt (by simp)) (cy.differentiableAt (by simp))
      (ly.differentiableAt (by simp)) (ey.differentiableAt (by simp)) K b U))
  have eq := DFunLike.congr_fun h₃ D
  simp [innerSL_apply_apply] at eq
  unfold Jet.d2
  rw [real_inner_comm U D.2]
  linarith only [eq]

def negForm (K b : ℝ) (f : V × V → ℝ) (a : V × V) : LinearMap.BilinForm ℝ (V × V) :=
  (-(b*K)⁻¹) • (Jet.d2 f a).toLinearMap₁₂

theorem negForm_eval (K b : ℝ) (f : V × V → ℝ) (a D D' : V × V) :
    negForm K b f a D D' = -(b*K)⁻¹ * Jet.d2 f a D D' := rfl

theorem at_peak {f : V × V → ℝ} (hf : ContDiffAt ℝ 2 f a)
    (hm : IsLocalMax f a) (hK : 0 < K) (hb : 0 < b) :
    fderiv ℝ f a = 0 ∧
    (∀ X Y, negForm K b f a X Y = negForm K b f a Y X) ∧
    ∀ X, 0 ≤ negForm K b f a X X := by
  refine ⟨hm.fderiv_eq_zero,fun X Y => ?_,fun X => ?_⟩
  · rw [negForm_eval,negForm_eval]
    exact congrArg (-(b*K)⁻¹ * ·) (hf.isSymmSndFDerivAt (by simp) X Y)
  · rw [negForm_eval]
    apply mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
    have ht := Chart.realHessian_nonpos 0 hf hm X
    simpa only [Chart.realHessian,hm.fderiv_eq_zero,zero_apply,sub_zero,Jet.d2] using ht

end Model

end MAKH.AB
