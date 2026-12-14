module

import MAKH
import MAKH.OneChart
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
    (hcl : KahlerMass.Closed ωg)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        (∀ v c, solution n hw hw v F c → v = u ∧ c = 0) ∧
        (∃! τ, TraceDensity n hw hw u τ ∧
          (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=E) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖ :=
  MAKH.PaperOne.kahler_cover hd hn hJ hw hg hcl hA hR hΩ hnn hi

end MAKH.PaperOne
end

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
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000


example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C :=
  MAKH.PaperOne.kahler_cover_holder hd hn hJ hw hg hcl

end MAKH.PaperOne
end

assert_no_sorry MAKH.BT.cover_nijenhuis
#print axioms MAKH.BT.cover_nijenhuis
assert_no_sorry MAKH.AH.positiveUpper_of_cover
#print axioms MAKH.AH.positiveUpper_of_cover
assert_no_sorry MAKH.PaperOne.BoundedLineCover.cover
#print axioms MAKH.PaperOne.BoundedLineCover.cover
assert_no_sorry MAKH.PaperOne.kahler_cover_identify
#print axioms MAKH.PaperOne.kahler_cover_identify
assert_no_sorry MAKH.PaperOne.kahler_cover
#print axioms MAKH.PaperOne.kahler_cover
assert_no_sorry MAKH.PaperOne.kahler_cover_holder
#print axioms MAKH.PaperOne.kahler_cover_holder
