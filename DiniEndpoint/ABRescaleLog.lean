module

public import MAKH.FrozenMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue

/-! The rescaled logarithmic determinant in §9. We estimate the
four-point difference by translating a first difference in each variable
separately. This gives its Lipschitz estimate with only two derivatives. -/

@[expose] public section
noncomputable section
open Filter Topology Metric Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.ABSharp

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

section Difference
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → ℝ} {r C : ℝ}

structure DerivativeBounds (f : V → ℝ) (r C : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ 1
  bound : 0 < C
  diff : ∀ X : V, ‖X‖ ≤ 3*r → DifferentiableAt ℝ f X
  first : ∀ X : V, ‖X‖ ≤ 3*r → ‖fderiv ℝ f X‖ ≤ C
  second : ∀ X Y : V, ‖X‖ ≤ 3*r → ‖Y‖ ≤ 3*r →
    ‖fderiv ℝ f X - fderiv ℝ f Y‖ ≤ C * ‖X - Y‖

omit [NormedSpace ℝ V] in
private theorem near_norm {W : Type*} [NormedAddCommGroup W]
    {g : V → W} (hg : ContinuousAt g 0) {B : ℝ} (hb : ‖g 0‖ < B) :
    ∀ᶠ x in 𝓝 (0:V), ‖g x‖ < B :=
  hg.norm.eventually (gt_mem_nhds hb)

theorem local_bounds (h : ContDiffAt ℝ ∞ f 0) : ∃ r C, DerivativeBounds f r C := by
  let D := fderiv ℝ f
  let C := ‖D 0‖ + ‖fderiv ℝ D 0‖ + 1
  have hD : ContDiffAt ℝ ∞ D 0 := h.fderiv_right (by simp)
  have hDD : ContDiffAt ℝ ∞ (fderiv ℝ D) 0 := hD.fderiv_right (by simp)
  have hb : ∀ᶠ x in 𝓝 (0:V), ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 D x ∧
      ‖D x‖ ≤ C ∧ ‖fderiv ℝ D x‖ ≤ C := by
    have h₁ : ‖D 0‖ < C := by unfold C; linarith [norm_nonneg (fderiv ℝ D 0)]
    have h₂ : ‖fderiv ℝ D 0‖ < C := by unfold C; linarith [norm_nonneg (D 0)]
    have p : ∀ᶠ x in 𝓝 (0:V), ‖D x‖ < C :=
      near_norm (g:=D) hD.continuousAt h₁
    have q : ∀ᶠ x in 𝓝 (0:V), ‖fderiv ℝ D x‖ < C :=
      near_norm (g:=fderiv ℝ D) hDD.continuousAt h₂
    filter_upwards [(h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      (hD.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),p,q] with x hx hy hp hq
    exact ⟨hx,hy,hp.le,hq.le⟩
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hb
  let r := min (R/4) 1
  have hsub : ∀ x ∈ closedBall (0:V) (3*r), ContDiffAt ℝ 1 f x ∧
      ContDiffAt ℝ 1 D x ∧ ‖D x‖ ≤ C ∧ ‖fderiv ℝ D x‖ ≤ C := by
    intro x hx
    exact hball (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt
      (by linarith only [show r ≤ R/4 from min_le_left _ _, hR])))
  refine ⟨r,C,by unfold r; positivity,min_le_right _ _,by unfold C; positivity,
    fun X hX => (hsub X (by simpa using hX)).1.differentiableAt (by simp),
    fun X hX => (hsub X (by simpa using hX)).2.2.1,?_⟩
  intro X Y hX hY
  exact (convex_closedBall (0:V) (3*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun Z hZ => (hsub Z hZ).2.1.differentiableAt (by simp))
    (fun Z hZ => (hsub Z hZ).2.2.2) (by simpa using hY) (by simpa using hX)

theorem DerivativeBounds.first_diff (d : DerivativeBounds f r C)
    {X Y : V} (hx : ‖X‖ ≤ 3*r) (hy : ‖Y‖ ≤ 3*r) :
    |f X - f Y| ≤ C * ‖X - Y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0:V) (3*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun Z hZ => d.diff Z (by simpa using hZ)) (fun Z hZ => d.first Z (by simpa using hZ))
    (by simpa using hy) (by simpa using hx)

def inc (f : V → ℝ) (X Z : V) : ℝ := f (X+Z) - f X

theorem DerivativeBounds.translated (d : DerivativeBounds f r C)
    {X Y Z : V} (hx : ‖X‖ ≤ 2*r) (hy : ‖Y‖ ≤ 2*r) (hz : ‖Z‖ ≤ r) :
    |inc f X Z - inc f Y Z| ≤ C * ‖Z‖ * ‖X - Y‖ := by
  have hf (T : V) (hT : T ∈ closedBall (0:V) (2*r)) :
      HasFDerivAt (fun A => inc f A Z) (fderiv ℝ f (T+Z) - fderiv ℝ f T) T ∧
      ‖fderiv ℝ f (T+Z) - fderiv ℝ f T‖ ≤ C * ‖Z‖ := by
    have ht : ‖T‖ ≤ 2*r := by simpa using hT
    have h₁ : ‖T+Z‖ ≤ 3*r := (norm_add_le _ _).trans (by linarith)
    have h₂ : ‖T‖ ≤ 3*r := by linarith [d.radius]
    refine ⟨?_,by simpa using d.second (T+Z) T h₁ h₂⟩
    have h₃ := (d.diff (T+Z) h₁).hasFDerivAt.comp T ((hasFDerivAt_id T).add_const Z)
    simpa [inc, Function.comp_def, Pi.sub_def] using (h₃.sub (d.diff T h₂).hasFDerivAt)
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0:V) (2*r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun T hT => (hf T hT).1.hasFDerivWithinAt) (fun T hT => (hf T hT).2)
    (by simpa using hy) (by simpa using hx)


def error (f : V → ℝ) (H E K : V) : ℝ := f (H+E+K) - f H - inc f 0 E

/-- The pure term is the change due to the frozen Hessian. The error
is the sum of the varying-coefficient increment and a mixed difference. -/
theorem DerivativeBounds.error_le (d : DerivativeBounds f r C)
    {H E K : V} (hh : ‖H‖ ≤ r) (he : ‖E‖ ≤ r) (hk : ‖K‖ ≤ r) :
    |error f H E K| ≤ C * ‖K‖ + C * ‖E‖ * ‖H‖ := by
  have hs : ‖H+E‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have ht := d.first_diff (X:=H+E+K) (Y:=H+E)
    ((norm_add_le _ _).trans (by linarith)) (by linarith [d.radius])
  rw [add_sub_cancel_left] at ht
  have hm := d.translated (X:=H) (Y:=0) (by linarith [d.radius])
    (by simp [d.radius.le]) he
  rw [sub_zero] at hm
  rw [show error f H E K = f (H+E+K) - f (H+E) + (inc f H E - inc f 0 E)
    by unfold error inc; ring]
  exact (abs_add_le _ _).trans (add_le_add ht hm)

theorem DerivativeBounds.error_diff (d : DerivativeBounds f r C)
    {H E K H' E' K' : V} (hh : ‖H‖ ≤ r) (he : ‖E‖ ≤ r) (hk : ‖K‖ ≤ r)
    (hh' : ‖H'‖ ≤ r) (he' : ‖E'‖ ≤ r) (hk' : ‖K'‖ ≤ r) :
    |error f H E K - error f H' E' K'| ≤
      C * ‖K-K'‖ + C * ‖K'‖ * (‖H-H'‖ + ‖E-E'‖) +
      C * ‖E‖ * ‖H-H'‖ + C * ‖H'‖ * ‖E-E'‖ := by
  have hs : ‖H+E‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have hs' : ‖H'+E'‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have ht := d.first_diff (X:=H+E+K) (Y:=H+E+K')
    ((norm_add_le _ _).trans (by linarith)) ((norm_add_le _ _).trans (by linarith))
  rw [add_sub_add_left_eq_sub] at ht
  have ha := d.translated hs hs' hk'
  rw [show H+E-(H'+E') = (H-H')+(E-E') by abel] at ha
  have hb := d.translated (X:=H) (Y:=H') (by linarith [d.radius]) (by linarith [d.radius]) he
  have hc := d.translated (X:=E) (Y:=E') (by linarith [d.radius]) (by linarith [d.radius]) hh'
  rw [show error f H E K - error f H' E' K' =
    f (H+E+K) - f (H+E+K') + (inc f (H+E) K' - inc f (H'+E') K') +
    (inc f H E - inc f H' E) + (inc f E H' - inc f E' H')
    by unfold error inc; simp only [zero_add,add_comm E H',add_comm E' H']; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ht
    (ha.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (mul_nonneg d.bound.le (norm_nonneg _)))))) hb)) hc)


/-- On the rescaled unit ball, t is the distance between the two
arguments divided by the radius. β is a multiple of ρS and δ a
multiple of the mass increment. -/
theorem DerivativeBounds.oscillation (d : DerivativeBounds f r C)
    {H E K H' E' K' : V} {β δ t : ℝ}
    (hb : β ≤ r) (hδ : δ ≤ r) (ht : 0 ≤ t)
    (hh : ‖H‖ ≤ β) (he : ‖E‖ ≤ δ) (hk : ‖K‖ ≤ β*δ)
    (hh' : ‖H'‖ ≤ β) (he' : ‖E'‖ ≤ δ) (hk' : ‖K'‖ ≤ β*δ)
    (dh : ‖H-H'‖ ≤ β*t) (de : ‖E-E'‖ ≤ δ*t) (dk : ‖K-K'‖ ≤ β*δ*t) :
    |inc f 0 E - inc f 0 E'| ≤ 2*C*δ*min 1 t ∧
    |error f H E K - error f H' E' K'| ≤ 5*C*β*δ*min 1 t := by
  have hb0 := (norm_nonneg _).trans hh
  have hd0 := (norm_nonneg _).trans he
  have hC := d.bound.le
  have hkr := (mul_le_of_le_one_right hb0 (hδ.trans d.small)).trans hb
  have ht₁ := d.first_diff (X:=E) (Y:=E') (by linarith [d.radius]) (by linarith [d.radius])
  have ht₂ := d.error_diff (hh.trans hb) (he.trans hδ) (hk.trans hkr)
    (hh'.trans hb) (he'.trans hδ) (hk'.trans hkr)
  constructor
  · simp only [inc,zero_add,sub_sub_sub_cancel_right]
    rcases le_total t 1 with h|h
    · rw [min_eq_right h]
      exact ht₁.trans ((mul_le_mul_of_nonneg_left de hC).trans
        (by nlinarith only [show 0 ≤ C*δ*t by positivity]))
    · rw [min_eq_left h]
      have h0 := (norm_sub_le E E').trans (add_le_add he he')
      exact ht₁.trans ((mul_le_mul_of_nonneg_left h0 hC).trans (by ring_nf; exact le_rfl))
  · rcases le_total t 1 with h|h
    · rw [min_eq_right h]
      have h0 := add_le_add (dh.trans (mul_le_of_le_one_left ht (hb.trans d.small)))
        (de.trans (mul_le_of_le_one_left ht (hδ.trans d.small)))
      calc
        _ ≤ _ := ht₂
        _ ≤ C * (β*δ*t) + C * (β*δ) * (t+t) + C*δ*(β*t) + C*β*(δ*t) := by gcongr
        _ = _ := by ring
    · rw [min_eq_left h]
      have h0 := d.error_le (hh.trans hb) (he.trans hδ) (hk.trans hkr)
      have h1 := d.error_le (hh'.trans hb) (he'.trans hδ) (hk'.trans hkr)
      calc
        _ ≤ _ := (abs_sub _ _).trans (add_le_add h0 h1)
        _ ≤ (C * (β*δ) + C * δ * β) + (C * (β*δ) + C * δ * β) := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ C * β * δ by positivity]

end Difference


section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logIncrementMap (Γ X : Matrix ι ι ℂ) : ℝ := Real.log (Γ+X).det.re

private def entry (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The constants of the log-density estimates depend only on the
fixed positive matrix at the center. -/
theorem log_bounds {Γ : Matrix ι ι ℂ} (hg : Γ.PosDef) :
    ∃ r C, DerivativeBounds (logIncrementMap Γ) r C := by
  apply local_bounds
  have hd : ContDiffAt ℝ ∞ (fun X => (Γ+X).det) 0 := by
    have hp (σ : Equiv.Perm ι) (s : Finset ι) :
        ContDiffAt ℝ ∞ (fun X => ∏ i ∈ s, (Γ+X) (σ i) i) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffAt_const (𝕜:=ℝ) (n:=∞) (x:=(0:Matrix ι ι ℂ)) (c:=(1:ℂ)))
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((entry (σ i) i).contDiff.contDiffAt.comp 0
          (contDiffAt_const.add contDiffAt_id)).mul ih
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hp σ _)
  exact ContDiffAt.log (Complex.reCLM.contDiff.contDiffAt.comp 0 hd)
    (by simpa using (Complex.pos_iff.mp hg.det_pos).1.ne')

theorem log_increment_split {Γ W A A' H E K : Matrix ι ι ℂ} (hw : W.det = 1)
    (ha : W * A * W = Γ + H) (ha' : W * A' * W = Γ + H + E + K) :
    Real.log A'.det.re - Real.log A.det.re =
      inc (logIncrementMap Γ) 0 E + error (logIncrementMap Γ) H E K := by
  have h1 := congrArg Matrix.det ha
  have h2 := congrArg Matrix.det ha'
  simp only [Matrix.det_mul,hw,one_mul,mul_one,add_assoc] at h1 h2
  unfold error logIncrementMap
  rw [h1,h2,add_assoc]
  ring

end Matrices
end MAKH.ABSharp
