module

public import MAKH.BTMaxPSH
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a compact set, any smooth scalar test is a difference of smooth
psh functions. This is a pointwise Hessian estimate with no regularity
condition on the boundary of the compact set. -/
theorem test_span (J : E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ f) :
    ∃ a b : E → ℝ, SmoothPSH J a K ∧ SmoothPSH J b K ∧ f = a - b := by
  have h₁ := hf.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h₂.continuous.continuousOn
  let b (x : E) := |C| * ‖x‖^2
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hd : fderiv ℝ b = fun x => (2*|C|) • innerSL ℝ x := by
    funext x
    apply HasFDerivAt.fderiv
    have h := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_mul |C|
    convert! h using 1
    ext X
    simp
    ring
  have hdd (x : E) (X : E) : Jet.d2 b x X X = (2*|C|)*‖X‖^2 := by
    unfold Jet.d2
    have hder : HasFDerivAt (fun y => (2*|C|) • innerSL ℝ y)
        ((2*|C|) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2*|C|))
    rw [hd,hder.fderiv]
    change (2*|C|)*inner ℝ X X = _
    rw [real_inner_self_eq_norm_sq]
  have hf' := hf.differentiable (by simp)
  have hb' := hb.differentiable (by simp)
  have hadd : fderiv ℝ (f+b) = fderiv ℝ f + fderiv ℝ b := by
    funext x
    exact ((hf' x).hasFDerivAt.add (hb' x).hasFDerivAt).fderiv
  have hp (x : E) (hx : x ∈ K) (X : E) : 0 ≤ Jet.d2 (f+b) x X X := by
    have hB : ‖Jet.d2 f x X X‖ ≤ |C| * ‖X‖^2 := by
      have h := (Jet.d2 f x).le_opNorm₂ X X
      rw [sq,←mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hC x hx).trans (le_abs_self C)) (norm_nonneg _)) (norm_nonneg _))
    have hA := ((h₁.differentiable (by simp) x).hasFDerivAt.add
      ((hb.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
    unfold Jet.d2
    rw [hadd,hA]
    change 0 ≤ Jet.d2 f x X X + Jet.d2 b x X X
    rw [hdd]
    have h₀ : -Jet.d2 f x X X ≤ |C| * ‖X‖^2 :=
      (neg_le_abs _).trans hB
    nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg ‖X‖)]
  refine ⟨f+b,b,?_,?_,(add_sub_cancel_right f b).symm⟩
  · exact fun x hx => ⟨(hf.add hb).contDiffAt,fun X => add_nonneg (hp x hx X) (hp x hx (J X))⟩
  · intro x _
    refine ⟨hb.contDiffAt,fun X => ?_⟩
    rw [hdd,hdd]
    positivity

end MAKH.BT
