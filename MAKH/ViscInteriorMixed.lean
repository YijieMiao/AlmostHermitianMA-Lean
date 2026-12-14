module

public import MAKH.ViscInteriorLipschitz

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f g : V → ℝ} {x : V} {G : Matrix d d ℝ → ℝ} {l L : ℝ}

/-- A smooth convex combination with a strictly positive second derivative
in the difference variable. -/
def couple (a b : ℝ) := (a+b)/2 + (a-b)^2/32

def mixed (f g : V → ℝ) := (1/2:ℝ) • f + (1/2:ℝ) • g + (1/32:ℝ) • ((f-g)*(f-g))

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem mixed_apply (f g : V → ℝ) (x : V) : mixed f g x = couple (f x) (g x) := by
  simp only [mixed,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,couple]
  ring

private theorem d2_square (hf : ContDiffAt ℝ 2 f x) (v z : V) :
    Jet.d2 (f*f) x v z = 2*f x*Jet.d2 f x v z +
      2*(fderiv ℝ f x v)*(fderiv ℝ f x z) := by
  have he : fderiv ℝ (f*f) =ᶠ[𝓝 x] f • (fderiv ℝ f) + f • (fderiv ℝ f) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact fderiv_mul (hy.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.smul
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  rw [Jet.d2,he.fderiv_eq,(hd.add hd).fderiv]
  simp only [Jet.d2,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

omit [InnerProductSpace ℝ V] in
theorem mixed_smooth {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {f g : V' → ℝ} {x : V'} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (mixed f g) x :=
  ((hf.const_smul (1/2:ℝ)).add (hg.const_smul (1/2:ℝ))).add
    (((hf.sub hg).mul (hf.sub hg)).const_smul (1/32:ℝ))

variable [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem mixed_matrix (e : OrthonormalBasis d ℝ V)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    let D := fderiv ℝ (f-g) x
    let a := 1/2 + (f x-g x)/16
    hessian e (mixed f g) x = a • hessian e f x + (1-a) • hessian e g x +
      (1/16:ℝ) • mat e (D.smulRight D) := by
  intro D a
  have h₁ : ContDiffAt ℝ 2 ((1/2:ℝ) • f) x := hf.const_smul (1/2:ℝ)
  have h₂ : ContDiffAt ℝ 2 ((1/2:ℝ) • g) x := hg.const_smul (1/2:ℝ)
  have h₃ : ContDiffAt ℝ 2 ((1/32:ℝ) • ((f-g)*(f-g))) x :=
    ((hf.sub hg).mul (hf.sub hg)).const_smul (1/32:ℝ)
  have h₄ : ContDiffAt ℝ 2 (f-g) x := hf.sub hg
  have h₅ : ContDiffAt ℝ 2 ((1/2:ℝ) • f + (1/2:ℝ) • g) x := h₁.add h₂
  rw [mixed,Perron.hessian_add e h₅ h₃,Perron.hessian_add e h₁ h₂,
    Perron.hessian_smul,Perron.hessian_smul,Perron.hessian_smul]
  ext i j
  have he := congrArg (fun H : Matrix d d ℝ => H i j) (hessian_sub e hf hg)
  change Jet.d2 (f-g) x (e i) (e j) = Jet.d2 f x (e i) (e j) - Jet.d2 g x (e i) (e j) at he
  change (1/2:ℝ)*Jet.d2 f x (e i) (e j) + (1/2:ℝ)*Jet.d2 g x (e i) (e j) +
    (1/32:ℝ)*Jet.d2 ((f-g)*(f-g)) x (e i) (e j) =
      a*Jet.d2 f x (e i) (e j) + (1-a)*Jet.d2 g x (e i) (e j) +
      (1/16:ℝ)*(D (e i) * D (e j))
  rw [d2_square h₄,he]
  unfold a D
  rw [Pi.sub_apply]
  ring

/-- At a lower contact the positive rank-one term in the combined equation
bounds the directional derivative of the difference of the two functions. -/
theorem mixed_estimate (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hG : UnitOperator l L G) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hf' : 0 ≤ G (hessian e f x)) (hg' : 0 ≤ G (hessian e g x))
    (hb : |f x-g x| ≤ 8) {P : V → ℝ} (hp : ContDiffAt ℝ 2 P x)
    {A : ℝ} (ha : 0 ≤ A) (hA : hessian e P x = A • 1)
    (ht : G (hessian e (mixed f g - P) x) ≤ 0) (v : V) :
    l * (fderiv ℝ (f-g) x v)^2 ≤
      ‖v‖^2 * Fintype.card d * (16*L*(A * Fintype.card d)) := by
  let a := 1/2 + (f x-g x)/16
  let H := a • hessian e f x + (1-a) • hessian e g x
  let D := fderiv ℝ (f-g) x
  let B := D.smulRight D
  have hs (z t) : B z t = B t z := mul_comm (D z) (D t)
  have hp' (z) : 0 ≤ B z z := mul_self_nonneg _
  have ha₁ : 0 ≤ a := by unfold a;linarith only [(abs_le.mp hb).1]
  have ha₂ : 0 ≤ 1-a := by unfold a;linarith only [(abs_le.mp hb).2]
  have hh : 0 ≤ G H :=
    (add_nonneg (mul_nonneg ha₁ hf') (mul_nonneg ha₂ hg')).trans
      (hG.2.2.1.2 (mem_univ _) (mem_univ _) ha₁ ha₂ (by ring))
  have h₁ := (hG.2.2.2 H _ ((mat_psd e B hs hp').smul (by norm_num : (0:ℝ) ≤ 1/16))).1
  have h₂ := (hG.2.2.2 (hessian e (mixed f g - P) x) _ (PosSemidef.one.smul ha)).2
  have hm : ContDiffAt ℝ 2 (mixed f g) x := mixed_smooth hf hg
  rw [hessian_sub e hm hp,hA,sub_add_cancel,trace_smul,trace_one,smul_eq_mul] at h₂
  rw [hessian_sub e hm hp,hA] at ht
  rw [trace_smul,smul_eq_mul] at h₁
  have he : hessian e (mixed f g) x = H + (1/16:ℝ) • mat e B := mixed_matrix e hf hg
  rw [← he] at h₁
  have htr : l * (mat e B).trace ≤ 16*L*(A * Fintype.card d) := by
    linarith only [ht,hh,h₁,h₂]
  have hv : (D v)^2 ≤ ‖v‖^2 * Fintype.card d * (mat e B).trace := by
    rw [sq]
    exact direction_le_trace e B hs hp' v
  exact (mul_le_mul_of_nonneg_left hv hl.le).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left htr (by positivity))

end MAKH.ViscInterior
