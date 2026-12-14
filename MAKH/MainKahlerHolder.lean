module

public import MAKH.MainKahler

@[expose] public section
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


/-- MA Corollary 4.3, full Hölder exponent for bounded potentials. -/
theorem kahler_holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
      ∀ u : M → ℝ, BoundedWeak n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := holder hd hn hJ hw hw hg
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,fun F hf hhold hm u hu hnorm ↦ ?_⟩
  obtain ⟨φ,b,hs,_,_,hb,hrest⟩ := hsol F hf hhold
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  obtain ⟨rfl,rfl⟩ := kahler_identify hd hn hJ hw hg hcl hc hm hs hu hnorm
  exact ⟨hs,by simpa only [abs_zero,zero_add] using hb,hrest⟩

end MAKH.PaperOne
