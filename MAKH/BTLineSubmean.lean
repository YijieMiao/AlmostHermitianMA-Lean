module

public import MAKH.BTWeakEquation
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

/-- Uniform probability measure on the unit circle. -/
def angular : Measure Circle := Measure.haarMeasure ⊤
deriving Measure.IsHaarMeasure

instance angular_prob : IsProbabilityMeasure angular :=
  ⟨Measure.haarMeasure_self⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x : E} {u : E → ℝ}

def spin (J : E →L[ℝ] E) (a : ℂ) (X : E) : E := a.re • X + a.im • J X

/-- The circular submean inequality at every closed disk on every
affine complex line contained in the domain. -/
def LineSubmean (J : E →L[ℝ] E) (u : E → ℝ) (U : Set E) : Prop :=
  ∀ x X : E, (∀ a : ℂ, ‖a‖ ≤ 1 → x + spin J a X ∈ U) →
    u x ≤ ∫ a : Circle, u (x + spin J a X) ∂angular

theorem spin_continuous (J : E →L[ℝ] E) :
    Continuous (fun p : E × Circle => spin J p.2 p.1) := by
  have hc : Continuous (fun p : E × Circle => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((Complex.continuous_re.comp hc).smul continuous_fst).add ((Complex.continuous_im.comp hc).smul (J.continuous.comp continuous_fst))

theorem spin_bound (J : E →L[ℝ] E) {a : ℂ} (ha : ‖a‖ ≤ 1) (X : E) :
    ‖spin J a X‖ ≤ ‖X‖ + ‖J X‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_re_le_norm a).trans ha))
    (mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_im_le_norm a).trans ha))

theorem spin_smul (J : E →L[ℝ] E) (a : ℂ) (t : ℝ) (X : E) :
    spin J a (t • X) = t • spin J a X := by
  simp only [spin,map_smul,smul_add,smul_comm t]

theorem spin_mul (hJ : ∀ X, J (J X) = -X) (a b : ℂ) (X : E) :
    spin J (a*b) X = spin J a (spin J b X) := by
  simp only [spin,Complex.mul_re,Complex.mul_im,map_add,map_smul,hJ,smul_add,
    smul_smul,smul_neg,add_smul,sub_smul]
  abel

theorem spin_one (J : E →L[ℝ] E) (X : E) : spin J 1 X = X := by simp [spin]

end MAKH.BT
