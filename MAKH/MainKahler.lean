module

public import MAKH.MainHolder
public import MAKH.KahlerMassClassical
public import MAKH.KahlerMassHolomorphic
public import MAKH.ViscUpper
public import MAKH.BTUpperWeak

@[expose] public section
open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}



variable [MeasurableSpace E] [BorelSpace E] {u φ F : M → ℝ} {b : ℝ}

/-- Bounded plurisubharmonic solution in holomorphic coordinates.
After a smooth local potential is added, test the decreasing
Bedford–Taylor product against compactly supported continuous functions.
The equation is required in one spanning frame on each local ball. -/
def BoundedWeak (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u F : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt 𝓘(ℝ,E) p).target →
      ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt 𝓘(ℝ,E) p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      BT.DecreasingPSH j z r (localPotential E u p + ψ) ∧
      (∃ B : ℝ, ∀ y ∈ closedBall z r, |(localPotential E u p + ψ) y| ≤ B) ∧
      ∃ v : Fin n → E, BT.SpansComplex j v ∧
      BT.WeakEquation j v z r (localPotential E u p + ψ)
        (fun y => Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm y)) * BT.density j v ψ y)

/-- The total mass determines the constant. The upper-test comparison
then determines the bounded potential without assuming it continuous. -/
theorem kahler_identify (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) (hF : Continuous F)
    (hm : KahlerMass.Balanced hd hJ hw F) (hs : solution n hw hw φ F b)
    (hu : BoundedWeak n J ωg u F) (hnorm : sSup (Set.range u) = 0) :
    u = φ ∧ b = 0 := by
  have hi := KahlerMass.nijenhuis_zero_of_constant (J:=J) (by
    intro p z hz
    obtain ⟨r,hr,_,j,hj,_⟩ := hu.2 p z hz
    exact ⟨j,Filter.eventually_of_mem (closedBall_mem_nhds z hr) hj⟩)
  have hb := KahlerMass.b_eq_zero hd hn hJ hi hw hg hcl hF hs hm
  subst b
  exact ⟨AH.upper_unique hd hJ hs hu.1 hnorm (AH.positiveUpper_of_weak hd hJ hw hF hu.2),rfl⟩

/-- MA Corollary 4.3, including equality with every normalized
classical pair and the bounds of Theorem 1.2. -/
theorem kahler (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedWeak n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        (∀ v c, solution n hw hw v F c → v = u ∧ c = 0) ∧
        (∃! τ, TraceDensity n hw hw u τ ∧
          (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=E) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖ := by
  obtain ⟨⟨C,hC,hsol,hest⟩,_⟩ := root_dini hd hn hJ hw hw hg hA hR hΩ hnn hi
  refine ⟨C,hC,fun F hf hmod hm u hu hnorm ↦ ?_⟩
  obtain ⟨φ,b,hs,he,_⟩ := hsol F hf hmod
  obtain ⟨rfl,rfl⟩ := kahler_identify hd hn hJ hw hg hcl
    (Mollify.uniform_of_modulus hmod).continuous hm hs hu hnorm
  refine ⟨hs,he,?_⟩
  simpa only [abs_zero,zero_add] using hest u F 0 hs hf hmod

end MAKH.PaperOne
