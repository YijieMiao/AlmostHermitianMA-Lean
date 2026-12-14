module
import MAKH
import Mathlib.Util.AssertNoSorry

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

example (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) (ha : PotentialAtlas J ωg)
    (hm : KahlerMass.Balanced hd hJ hw F) (hmod : IsDataModulus F Ω R)
    (hi : DiniAt Ω R (1/2)) :
    ∃ φ : M → ℝ, solution n hw hw φ F 0 ∧ BoundedBT n J ωg φ F ∧
      (∀ v c, solution n hw hw v F c ↔ v = φ ∧ c = 0) ∧
      (∀ v c, viscosity n hw hw v F c → v = φ ∧ c = 0) ∧
      ∀ v, (BoundedBT n J ωg v F ∧ sSup (Set.range v) = 0) ↔ v = φ :=
  MAKH.PaperOne.kahler_measure hd hn hJ hw hg hcl ha hm hmod hi

assert_no_sorry MAKH.PaperOne.kahler_measure
#print axioms MAKH.PaperOne.kahler_measure

end MAKH.PaperOne
