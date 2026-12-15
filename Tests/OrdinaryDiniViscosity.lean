module

import MAKH.ViscFromAH
import Paper.Numbered
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace MAKH.ManuscriptChecks
open MAKH.AH

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 480000

/-- Corollary 7.2. No a priori bound on F is passed to this test.
The only integral in the hypothesis is the ordinary Dini integral. -/
theorem corollary_7_2 (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    {R : ℝ} {Ω : ℝ → ℝ} {F : M → ℝ}
    (hm : IsDataModulus F Ω R) (hi : MeasureTheory.IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    (∀ u b, viscosity n hw hχ u F b ↔ solution n hw hχ u F b) ∧
    ∃! w : (M → ℝ) × ℝ, viscosity n hw hχ w.1 F w.2 := by
  have hc := (Mollify.uniform_of_modulus hm).continuous
  obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image hc.abs.continuousOn
  have hbound (x : M) : |F x| ≤ A := hA ⟨x,mem_univ _,rfl⟩
  have hnn := (abs_nonneg _).trans (hbound (Classical.arbitrary M))
  obtain ⟨⟨_,_,hex⟩,_⟩ :=
    Numbered.theorem_1_1 hd hn hj hw hχ hg hnn hm.1 hm.2.2.2.1 hm.2.2.1 hi
  obtain ⟨u,b,hs,_,hu,_⟩ := hex F hbound hm
  refine ⟨fun _ _ => viscosity_iff_solution_of_exists hd hj ⟨u,b,hs⟩,
    ⟨u,b⟩,solution_viscosity hd hj hs,?_⟩
  rintro ⟨v,c⟩ hv
  exact Prod.ext_iff.mpr (hu v c hv)

assert_no_sorry corollary_7_2
#print axioms corollary_7_2

end MAKH.ManuscriptChecks
