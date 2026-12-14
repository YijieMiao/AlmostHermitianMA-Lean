module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000


example (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun a : s ↦ a.val
    let K := fun a : s ↦ closedBall (chartAt V a.val a.val) (r a.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ α K_F : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, DataBound F α K_F →
      (∃! w : (M → ℝ) × ℝ, solution n hw hχ w.1 F w.2) ∧
      ∀ (u : M → ℝ) (b : ℝ), solution n hw hχ u F b ∨ viscosity n hw hχ u F b →
        solution n hw hχ u F b ∧ |b| + chartHolder p K e α u ≤ C ∧
        ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C :=
  MAKH.PaperOne.theorem_1_1 hd hn hJ hw hχ hg

assert_no_sorry MAKH.PaperOne.theorem_1_1
#print axioms MAKH.PaperOne.theorem_1_1
end MAKH.PaperOne
