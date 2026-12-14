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

open MAKH.Riemannian MeasureTheory Manifold
open scoped Real
-- A second check against the displayed equations, independent of the primary test.
example (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    let Sol := fun (u F : M → ℝ) (b : ℝ) =>
      ContMDiff I₀ 𝓘(ℝ, ℝ) 2 u ∧ sSup (Set.range u) = 0 ∧
      (∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X
        (inFrame J p (chartAt V p p) X)) ∧
      ∀ p, realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
        (potentialForm_skew u _ _ p (center_skew hw p)) ^ n =
        Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun a : s ↦ a.val
    let K := fun a : s ↦ closedBall (chartAt V a.val a.val) (r a.val / 2)
    CoordinateCover p K ∧
    ∀ α K_F : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (F : M → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H → A + H ≤ K_F →
        (∀ x, |F x| ≤ A) → (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
        (∃! w : (M → ℝ) × ℝ, Sol w.1 F w.2) ∧
        ∀ u b, Sol u F b →
          |b| + chartHolder p K (EuclideanSpace.basisFun d ℝ) α u ≤ C ∧
          ∀ x X, let Y := inFrame J x (chartAt V x x) X
            C⁻¹ * atCenter χ x X Y ≤ potentialForm u (inFrame J) (atCenter ωg) x X Y ∧
            potentialForm u (inFrame J) (atCenter ωg) x X Y ≤ C * atCenter χ x X Y := by
  intro Sol
  obtain ⟨s,r,hr,hc,hh⟩ := theorem_1_1 hd hn hJ hw hχ hg
  refine ⟨s,r,hr,hc,fun α K_F hα ha => ?_⟩
  obtain ⟨C,hC,h⟩ := hh α K_F hα ha
  refine ⟨C,hC,fun F A H ha hh hk hf hdif => ?_⟩
  obtain ⟨hex,hbd⟩ := h F (dataBound_iff.mpr ⟨A,H,ha,hh,hk,hf,hdif⟩)
  refine ⟨hex,fun u b hu => ?_⟩
  have hsol := hbd u b (Or.inl hu)
  exact ⟨hsol.2.1,hsol.2.2.1⟩

assert_no_sorry MAKH.PaperOne.theorem_1_1
#print axioms MAKH.PaperOne.theorem_1_1
end MAKH.PaperOne
