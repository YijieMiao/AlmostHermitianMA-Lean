module

public import MAKH.PairedVariance

@[expose] public section

/-!
# The mixed error in fixed normal coordinates

Fix normal coordinates centered at the maximizing point. Write F(x,v)
for the endpoint after radial parallel identification of v. Then
F(0,v)=v, DF(0,0)(X,Y)=X+Y and D²F(0,0)=0. We isolate the precise
local differential input and use it to prove the mixed error bound.
No transformation rule for the Hessian is assumed.
-/

noncomputable section

open Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MAKH.Paired
 
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1000000

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h : ℝ → V} {ρ r L C K G₀ D : ℝ}
  {u : V → ℝ} {G : V → V} {F : V × V → V} {v : V}

/-- A normal-coordinate expression of the endpoint, with explicit
size bounds on D² and D³ on the fixed coordinate ball. -/
def NormalEndpoint (F : V × V → V) (ρ K : ℝ) : Prop :=
  (∀ v, ‖v‖ < ρ → F (0,v) = v) ∧
  (∀ X Y, fderiv ℝ F 0 (X,Y) = X + Y) ∧
  fderiv ℝ (fderiv ℝ F) 0 = 0 ∧
  ∀ x : V × V, ‖x‖ < ρ → ContDiffAt ℝ 3 F x ∧
    (∀ X, ‖fderiv ℝ (fun y => fderiv ℝ F y X) x‖ ≤ K*‖X‖) ∧
    ∀ X Y, ‖fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ F) y X Y) x‖ ≤ K*‖X‖*‖Y‖

theorem normal_size (hn : NormalEndpoint F ρ K) (hv : ‖v‖ < ρ) (X Y : V × V) :
    ‖fderiv ℝ F (0,v) X - fderiv ℝ F 0 X‖ ≤ K*‖X‖*‖v‖ ∧
    ‖fderiv ℝ (fderiv ℝ F) (0,v) X Y‖ ≤ K*‖X‖*‖Y‖*‖v‖ := by
  have hρ := (norm_nonneg _).trans_lt hv
  let R := Metric.ball (0 : V × V) ρ
  have hz : (0 : V × V) ∈ R := Metric.mem_ball_self hρ
  have hx : ((0:V),v) ∈ R := by simpa [R,Metric.mem_ball] using hv
  have hr : Convex ℝ R := convex_ball _ _
  have hf (x) (hx : x ∈ R) := hn.2.2.2 x (by simpa [R,Metric.mem_ball] using hx)
  have ha (x) (hx : x ∈ R) := (hf x hx).1.fderiv_right (m := 2) le_rfl
  have hb (x) (hx : x ∈ R) := (ha x hx).fderiv_right (m := 1) le_rfl
  have hu (x) (hx : x ∈ R) := ((ha x hx).differentiableAt (by simp)).clm_apply
    (differentiableAt_const X)
  have hw (x) (hx : x ∈ R) := ((hb x hx).differentiableAt_one.clm_apply
    (differentiableAt_const X)).clm_apply (differentiableAt_const Y)
  constructor
  · simpa using hr.norm_image_sub_le_of_norm_fderiv_le hu
      (fun x hx => (hf x hx).2.1 X) hz hx
  · simpa [hn.2.2.1] using hr.norm_image_sub_le_of_norm_fderiv_le hw
      (fun x hx => (hf x hx).2.2 X Y) hz hx

theorem fixed_vertical (hn : NormalEndpoint F ρ K) (hv : ‖v‖ < ρ) (Y : V) :
    fderiv ℝ F (0,v) (0,Y) = Y := by
  let i := inr ℝ V V
  have hi : F ∘ i =ᶠ[𝓝 v] id := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with t ht using hn.1 t ht
  have hF := (hn.2.2.2 (0,v) (by simpa using hv)).1.differentiableAt (by simp)
  have hd := (hF.hasFDerivAt.comp v i.hasFDerivAt).congr_of_eventuallyEq hi.symm
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id (𝕜 := ℝ) v)) Y

private theorem chain_second {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {E : A → V} {x : A} (hE : ContDiffAt ℝ 2 E x) (hu : ContDiffAt ℝ 2 u (E x))
    (hG : DifferentiableAt ℝ G (E x))
    (hdu : ∀ᶠ v in 𝓝 (E x), HasFDerivAt u (innerSL ℝ (G v)) v) (X Y : A) :
    fderiv ℝ (fderiv ℝ (u ∘ E)) x X Y =
      ⟪fderiv ℝ G (E x) (fderiv ℝ E x X),fderiv ℝ E x Y⟫ +
      ⟪G (E x),fderiv ℝ (fderiv ℝ E) x X Y⟫ := by
  have de := hE.differentiableAt (by simp)
  have dde := (hE.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have dd := ((hu.comp x hE).fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ha := dd.hasFDerivAt.clm_apply (hasFDerivAt_const Y x (𝕜 := ℝ))
  have hb := ((hG.hasFDerivAt.comp x de.hasFDerivAt).inner ℝ
    (dde.hasFDerivAt.clm_apply (hasFDerivAt_const Y x (𝕜 := ℝ))))
  have he : (fun t => fderiv ℝ (u ∘ E) t Y) =ᶠ[𝓝 x]
      (fun t => ⟪(G ∘ E) t,fderiv ℝ E t Y⟫) := by
    filter_upwards [de.continuousAt.tendsto.eventually hdu,hE.eventually (by simp)] with t ht ht'
    rw [(ht.comp t (ht'.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  have h := DFunLike.congr_fun (ha.unique (hb.congr_of_eventuallyEq he)) X
  simpa [fderivInnerCLM_apply,add_comm] using h


/-- At the origin of the base chart the operator in §3.3 is literally DG
in normal coordinates. In particular, no independent choice of a family
of linear operators S is needed. -/
theorem fiber_operator (hn : NormalEndpoint F ρ K)
    (hb : ∀ z ∈ segment, ‖h z‖ < ρ)
    (hU : ∀ z ∈ segment, ContDiffAt ℝ 2 (u ∘ F) (0,h z))
    (hdu : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hG : ∀ z ∈ segment, DifferentiableAt ℝ G (h z)) :
    Represents (fun z => fderiv ℝ G (h z)) (u ∘ F) h := by
  intro z hz X Y
  let i := inr ℝ V V
  have hv := hb z hz
  have hd := ((hU z hz).fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ha := (hd.hasFDerivAt.comp (h z) i.hasFDerivAt).clm_apply
    (hasFDerivAt_const ((0:V),Y) (h z) (𝕜 := ℝ))
  have he : (fun v => (fderiv ℝ (u ∘ F) ∘ i) v (0,Y)) =ᶠ[𝓝 (h z)]
      (fun v => ⟪G v,Y⟫) := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with t ht
    change ‖t‖ < ρ at ht
    have hf := (hn.2.2.2 (0,t) (by simpa using ht)).1.differentiableAt (by simp)
    have hu := hdu (F (0,t)) (by rw [hn.1 t ht];exact ht.le)
    change fderiv ℝ (u ∘ F) (0,t) (0,Y) = _
    rw [(hu.comp (0,t) hf.hasFDerivAt).fderiv,comp_apply,fixed_vertical hn ht,hn.1 t ht]
    rfl
  have hd' := (hG z hz).hasFDerivAt.inner ℝ (hasFDerivAt_const Y (h z) (𝕜 := ℝ))
  have hk := DFunLike.congr_fun (ha.unique (hd'.congr_of_eventuallyEq he)) X
  simpa [fderivInnerCLM_apply,i] using hk.symm

/-- The pointwise coordinate error in §3.3. We use the normal-coordinate
chain rule twice and estimate DF(X,-X) from its vanishing at zero.
The gradient bound is in units of 1, the Hessian bound in units of L. -/
theorem endpoint_coordinate_error (hn : NormalEndpoint F ρ K)
    (hv : ‖v‖ < ρ) (hu : ContDiffAt ℝ 2 u v)
    (hdu : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hG : DifferentiableAt ℝ G v) (hgrad : ‖G v‖ ≤ G₀)
    (hH : ‖fderiv ℝ G v‖ ≤ C*L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hb : ‖v‖ ≤ D*r) (X : V) (hX : ‖X‖ = 1) (Y : V) :
    |fderiv ℝ (fderiv ℝ (u ∘ F)) (0,v) (X,-X) (0,Y)| ≤
      ((C+G₀)*K*D)*L*r*‖Y‖ := by
  have hf : ContDiffAt ℝ 2 F (0,v) := (hn.2.2.2 (0,v) (by simpa using hv)).1.of_le (by decide)
  have hu' : ContDiffAt ℝ 2 u (F (0,v)) := by rwa [hn.1 v hv]
  have hg' : DifferentiableAt ℝ G (F (0,v)) := by rwa [hn.1 v hv]
  have hdu' : ∀ᶠ w in 𝓝 (F (0,v)), HasFDerivAt u (innerSL ℝ (G w)) w := by
    rw [hn.1 v hv]
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with t ht using hdu t ht.le
  rw [chain_second hf hu' hg' hdu',fixed_vertical hn hv,hn.1 v hv]
  have ⟨ha,hb'⟩ := normal_size hn hv (X,-X) (0,Y)
  simp only [hn.2.1,add_neg_cancel,sub_zero,Prod.norm_def,norm_neg,hX,max_self,
    norm_zero,max_eq_right (norm_nonneg Y),mul_one] at ha hb'
  have hg := (norm_nonneg _).trans hgrad
  have hL₀ := zero_le_one.trans hL
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_right ((fderiv ℝ G v).le_opNorm _) (norm_nonneg Y))
    le_rfl).trans ?_
  have hgL := hgrad.trans (le_mul_of_one_le_right hg hL)
  calc
    _ ≤ C*L*(K*(D*r))*‖Y‖ + G₀*L*(K*‖Y‖*(D*r)) := by
      gcongr
      · exact ha.trans (mul_le_mul_of_nonneg_left hb hK)
      · exact hb'.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

end MAKH.Paired
