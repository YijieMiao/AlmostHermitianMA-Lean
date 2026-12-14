module

import MAKH
import Mathlib.Util.AssertNoSorry


noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter MeasureTheory Module
open MAKH.AH MAKH.Intrinsic MAKH.ExteriorForms MAKH.Abp
open _root_.Riemannian.Tensor
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.KahlerMass
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 780000

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ} {φ F : M → ℝ} {b : ℝ}


example (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {f : M → ℝ} (hf : Continuous f) (hf' : ∀ x, 0 ≤ f x) :
    integralTopForm (orientation hd hj hw) (fun x => f x • ((back hw).wedgePow n).1 x) =
      ∫ x, f x ∂topVolume (E:=E) n :=
  weighted_volume hd hn hj hw hg hf hf'

example [Nonempty M] (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {F : M → ℝ} (hf : Continuous F) :
    Balanced hd hj hw F ↔ (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1 :=
  balanced_iff hd hn hj hw hg hf

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b)
    (hm : (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1) : b = 0 :=
  b_eq_zero_probability hd hn hj hi hw hg hcl hf hs hm

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b) :
    b = 0 ↔ (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1 :=
  b_eq_zero_iff hd hn hj hi hw hg hcl hf hs

end MAKH.KahlerMass

assert_no_sorry MAKH.KahlerMass.signed_form_absolute
#print axioms MAKH.KahlerMass.signed_form_absolute
assert_no_sorry MAKH.KahlerMass.topForm_coeff
#print axioms MAKH.KahlerMass.topForm_coeff
assert_no_sorry MAKH.KahlerMass.weighted_volume
#print axioms MAKH.KahlerMass.weighted_volume
assert_no_sorry MAKH.KahlerMass.balanced_iff
#print axioms MAKH.KahlerMass.balanced_iff
assert_no_sorry MAKH.KahlerMass.b_eq_zero_probability
#print axioms MAKH.KahlerMass.b_eq_zero_probability
assert_no_sorry MAKH.KahlerMass.b_eq_zero_iff
#print axioms MAKH.KahlerMass.b_eq_zero_iff
