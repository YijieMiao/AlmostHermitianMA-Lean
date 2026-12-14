module

public import MAKH.SectionTwoBalance
public import MAKH.KahlerMassClassical

@[expose] public section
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

/-- MA §1, with the probability integral as stated in the paper.
The potential only needs to be a classical solution. -/
theorem b_eq_zero_probability (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b)
    (hm : (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1) : b = 0 :=
  b_eq_zero hd hn hj hi hw hg hcl hf hs ((balanced_iff hd hn hj hw hg hf).mpr hm)

/-- The converse follows from conservation of the oriented top-form mass. -/
theorem b_eq_zero_iff (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b) :
    b = 0 ↔ (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1 := by
  refine ⟨?_,b_eq_zero_probability hd hn hj hi hw hg hcl hf hs⟩
  intro hb
  apply (balanced_iff hd hn hj hw hg hf).mp
  simpa only [Balanced,hb,add_zero] using mass_classical hd hn hj hi hw hg hcl hf hs

end MAKH.KahlerMass
