module

public import Geometry.KahlerIdentification

/-! # The two normalizations for bounded potentials

Neither the coordinate cover for the estimate nor the constants depend
on the cover in which the measure equation holds. The second estimate
applies directly to the input of mean zero. -/

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

section Covers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg : TwoField E M} {R : ℝ} {Ω : ℝ → ℝ} {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

/-- For normalized solutions with the given density the measure equation
on one potential cover implies the same equation on any other cover. -/
theorem kahler_product_change_cover (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (a b : PotentialCover J ωg) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hmod : IsDataModulus F Ω R) (hi : DiniAt Ω R 1)
    (hm : KahlerMass.Balanced hd hJ hw F) (hnorm : sSup (range u) = 0) :
    BoundedProduct n a hJ u F ↔ BoundedProduct n b hJ u F := by
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  have transfer (c d : PotentialCover J ωg) (h : BoundedProduct n c hJ u F) :
      BoundedProduct n d hJ u F := by
    have hs := (kahler_cover_dini hd hn hJ hw hg hcl hmod hi hm (h.cover hw hF) hnorm).1
    exact classical_boundedProduct hd d hJ hw hF hs
  exact ⟨transfer a b,transfer b a⟩
end Covers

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

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- Supremum normalization. -/
theorem kahler_product_holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
      ∀ (a : PotentialCover J ωg) (u : M → ℝ), BoundedProduct n a hJ u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,fun F hf hhold hm a u hu hnorm ↦ ?_⟩
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  exact hsol F hf hhold hm u (hu.cover hw hc) hnorm

/-- Mean normalization with any Borel probability measure. -/
theorem kahler_product_holder_mean (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
      ∀ (a : PotentialCover J ωg) (u : M → ℝ), BoundedProduct n a hJ u F →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        (∫ y, u y ∂μ) = 0 →
        MeanSolution μ n hw hw u F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = u ∧ c = 0) ∧
        chartHolder p K e α u ≤ 2*C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder_mean hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm a u hu μ hμ hmean
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  have hr' := hsol F hf hhold hm u (hu.cover hw hc) μ
  simpa only [hmean,sub_zero] using hr'

end MAKH.PaperOne
