module

public import MAKH.BTLineManifold
public import MAKH.MainKahlerEquivalence
public import MAKH.MainKahlerHolder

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

variable [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

/-- MA 4.3 with plurisubharmonicity checked by complex line means.
It gives the normalized classical, viscosity and bounded psh solutions. -/
theorem kahler_line_measure (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) (ha : PotentialAtlas J ωg)
    (hm : KahlerMass.Balanced hd hJ hw F) (hmod : IsDataModulus F Ω R)
    (hi : DiniAt Ω R (1/2)) :
    ∃ φ : M → ℝ, solution n hw hw φ F 0 ∧ BoundedLineBT n J ωg φ F ∧
      (∀ v c, solution n hw hw v F c ↔ v = φ ∧ c = 0) ∧
      (∀ v c, viscosity n hw hw v F c → v = φ ∧ c = 0) ∧
      ∀ v, (BoundedLineBT n J ωg v F ∧ sSup (Set.range v) = 0) ↔ v = φ := by
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  obtain ⟨φ,hs,hbt,he,hv,hh⟩ := kahler_measure hd hn hJ hw hg hcl ha hm hmod hi
  refine ⟨φ,hs,(boundedLineBT_iff hJ hw hF).mpr hbt,he,hv,fun v => ?_⟩
  rw [boundedLineBT_iff hJ hw hF]
  exact hh v

/-- All a priori bounds for an arbitrary bounded line-psh solution,
without a separate potential atlas hypothesis. -/
theorem kahler_line (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineBT n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        (∀ v c, solution n hw hw v F c → v = u ∧ c = 0) ∧
        (∃! τ, TraceDensity n hw hw u τ ∧
          (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=E) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖ := by
  obtain ⟨C,hC,h⟩ := kahler hd hn hJ hw hg hcl hA hR hΩ hnn hi
  refine ⟨C,hC,fun F hf hmod hm u hu hnorm => ?_⟩
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  exact h F hf hmod hm u ((boundedBT_iff hJ hw hF).mp
    ((boundedLineBT_iff hJ hw hF).mp hu)) hnorm

end MAKH.PaperOne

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


/-- The exact Hölder exponent and common chart bounds in MA 4.3,
again using the ordinary circular definition of psh. -/
theorem kahler_line_holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
      ∀ u : M → ℝ, BoundedLineBT n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_holder hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,fun F hf hhold hm u hu hnorm => ?_⟩
  have hF := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  exact hsol F hf hhold hm u ((boundedBT_iff hJ hw hF).mp
    ((boundedLineBT_iff hJ hw hF).mp hu)) hnorm

end MAKH.PaperOne
