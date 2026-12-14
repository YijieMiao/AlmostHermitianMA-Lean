module

public import MAKH.BTLineSubmean

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

set_option maxHeartbeats 550000

private theorem spin_trace (J : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (X : E) (a : Circle) :
    A (spin J a X) (spin J a X) + A (spin J (Complex.I*a) X) (spin J (Complex.I*a) X) =
      A X X + A (J X) (J X) := by
  have h := a.normSq_coe
  rw [Complex.normSq_apply] at h
  simp only [spin,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,zero_sub,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  linear_combination (A X X + A (J X) (J X)) * h

theorem mean_poly (J : E →L[ℝ] E) (x X : E) (c : ℝ)
    (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ a : Circle, Jet.poly x c L A (x + spin J a X) ∂angular) =
      c + (A X X + A (J X) (J X))/4 := by
  let f := fun a : Circle => Jet.poly x c L A (x + spin J a X)
  let i : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let g := fun a : Circle => f a + f (-1 * a)
  have hf : Continuous f := by
    have hs : Continuous (fun a : Circle => spin J a X) :=
      (spin_continuous J).comp (continuous_const.prodMk continuous_id)
    unfold f Jet.poly
    fun_prop
  have hg : Continuous g := hf.add (hf.comp (continuous_const.mul continuous_id))
  have h (a : Circle) : g a = 2*c + A (spin J a X) (spin J a X) := by
    have he : spin J ((↑((-1:Circle) * a)):ℂ) X = -spin J a X := by
      simp [spin,add_comm]
    simp only [g,f,Jet.poly,add_sub_cancel_left,he,map_neg,neg_apply,neg_neg]
    ring
  have he : (fun a : Circle => g a + g (i * a)) =
      (fun _ => 4*c + (A X X + A (J X) (J X))) := by
    funext a
    rw [h,h,Circle.coe_mul,show (i:ℂ) = Complex.I from rfl]
    linarith only [spin_trace J A X a]
  have h₁ : (∫ a, g a ∂angular) = 2 * ∫ a, f a ∂angular := by
    unfold g
    have hi : Integrable (fun a : Circle => f (-1 * a)) angular :=
      (show Continuous (fun a : Circle => f (-1 * a)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hi, integral_mul_left_eq_self,two_mul]
  have h₂ := congrArg (fun q : Circle → ℝ => ∫ a, q a ∂angular) he
  have hi : Integrable (fun a : Circle => g (i * a)) angular :=
    (show Continuous (fun a : Circle => g (i * a)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hi,integral_mul_left_eq_self,h₁,integral_const,
    probReal_univ,one_smul] at h₂
  change (∫ a, f a ∂angular) = _
  linarith only [h₂]

end MAKH.BT
