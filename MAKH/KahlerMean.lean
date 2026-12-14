module

public import MAKH.MainKahlerHolder
public import MAKH.KahlerMeanWeak

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000


/-- MA §4.5, Kähler Hölder estimate with integral normalization. The
constant is chosen before the datum, the bounded weak potential and
the probability measure. No normalization of that potential is assumed. -/
theorem kahler_holder_mean (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
      ∀ u : M → ℝ, BoundedWeak n J ωg u F →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        let w := fun x => u x - ∫ y, u y ∂μ
        MeanSolution μ n hw hw w F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = w ∧ c = 0) ∧
        chartHolder p K e α w ≤ 2*C ∧ ReferenceBounds J ωg ωg C w ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V w (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V w (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_holder hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm u hu μ hμ
  obtain ⟨c,hu',hnorm⟩ := hu.normalize
  obtain ⟨hs,h₁,h₂,h₃,h₄⟩ := hsol F hf hhold hm _ hu' hnorm
  have hres := solution_mean_estimates hd hJ hK hs h₁ h₂ h₃ h₄ μ
  dsimp only at hres
  rw [centered_translate μ u c hs.1.continuous] at hres
  exact hres

end MAKH.PaperOne
