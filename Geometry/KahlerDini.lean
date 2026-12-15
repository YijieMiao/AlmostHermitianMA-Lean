module

public import DiniEndpoint.ABTheorems
public import MAKH.OneChart

/-! Ordinary Dini identification, in the local formulation used by MAKH.
The line submean condition and the measure witness are part of BoundedLineCover.
This theorem does not construct a Bedford--Taylor measure from first principles. -/

@[expose] public section
noncomputable section
open MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg : TwoField E M} {R : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

/-- No prescribed upper bound on the datum and no square-root Dini assumption.
Compactness gives the size bound needed for Theorem A. -/
theorem kahler_cover_dini
    (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    {F u : M → ℝ} (hmod : IsDataModulus F Ω R) (hi : DiniAt Ω R 1)
    (hm : KahlerMass.Balanced hd hJ hw F)
    (hu : BoundedLineCover n J ωg u F) (hnorm : sSup (Set.range u) = 0) :
    solution n hw hw u F 0 ∧
    (∀ v c, solution n hw hw v F c → v = u ∧ c = 0) ∧
    (∀ v c, viscosity n hw hw v F c → v = u ∧ c = 0) := by
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (x : M) : |F x| ≤ max 0 A := by
    simpa only [Real.norm_eq_abs] using (hA x (mem_univ _)).trans (le_max_right 0 A)
  obtain ⟨⟨_,_,_,_,hs⟩,_⟩ := MAKH.AB.theorem_A hd hn hJ hw hw hg (le_max_left 0 A)
    hmod.1 hmod.2.2.2.1 hmod.2.2.1 hi
  obtain ⟨φ,b,hsol,he,hv,_⟩ := hs F hb hmod
  obtain ⟨rfl,rfl⟩ := kahler_cover_identify hd hn hJ hw hg hcl hF hm hsol hu hnorm
  exact ⟨hsol,he,hv⟩

end MAKH.PaperOne
