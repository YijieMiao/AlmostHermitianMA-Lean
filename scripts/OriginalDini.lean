module

import MAKH
import Mathlib.Util.AssertNoSorry

open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

open MAKH.Riemannian MeasureTheory Manifold
open scoped Real
-- A second check against the displayed equations, independent of the primary test.
example (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (K R : ℝ) (Ω : ℝ → ℝ) (hK : 0 ≤ K) (hr : 0 < R) (hr' : R ≤ 1)
    (hm : MonotoneOn Ω (Icc 0 R)) (h0 : Ω 0 = 0)
    (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0)) :
    let Sol := fun (u F : M → ℝ) (b : ℝ) =>
      ContMDiff I₀ 𝓘(ℝ, ℝ) 2 u ∧ sSup (Set.range u) = 0 ∧
      (∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X
        (inFrame J p (chartAt V p p) X)) ∧
      ∀ p, realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
        (potentialForm_skew u _ _ p (center_skew hw p)) ^ n =
        Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n
    let Data := fun F : M → ℝ => (∀ x, |F x| ≤ K) ∧
      ∀ x y, dist x y ≤ R → |F x - F y| ≤ Ω (dist x y)
    (IntegrableOn (fun t => Ω t / t) (Ioc 0 R) →
      ∃ C : ℝ, 0 < C ∧ ∀ F, Data F → ∀ u b, Sol u F b →
        |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) ≤ C) ∧
    (IntegrableOn (fun t => √(Ω t) / t) (Ioc 0 R) →
      (∃ C : ℝ, 0 < C ∧ ∀ F, Data F →
        (∃! w : (M → ℝ) × ℝ, Sol w.1 F w.2) ∧
        ∀ u b, Sol u F b → ∃ τ : M → ℝ,
          (∀ p, (n : ℝ) • (realWedge (atCenter χ p) (center_skew hχ p) ^ (n-1) *
             realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
               (potentialForm_skew u _ _ p (center_skew hw p))) =
             τ p • realWedge (atCenter χ p) (center_skew hχ p) ^ n) ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
          (⨆ x, ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ u) x‖) +
          (⨆ x, τ x) ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ S : Set V, IsCompact S → S ⊆ e.target →
        ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧
          Tendsto m (𝓝[>] 0) (𝓝 0) ∧ ∀ F, Data F → ∀ u b, Sol u F b →
            ∀ x ∈ S, ∀ y ∈ S,
              ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
                fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖) := by
  intro Sol Data
  have hmod : ∀ F, Data F → IsDataModulus F Ω R := by
    intro F hF
    refine ⟨hr,hr',?_,hm,h0,ht,hF.2⟩
    intro t ht'
    exact h0.ge.trans (hm ⟨le_rfl,hr.le⟩ ht' ht'.1)
  obtain ⟨h1,h2⟩ := theorem_1_2 hd hn hJ hw hχ hg K R Ω hK hr hm h0
  constructor
  · intro hi
    obtain ⟨C,hC,h⟩ := h1 (dini_one.mpr hi)
    exact ⟨C,hC,fun F hF u b hu => h u F b hu hF.1 (hmod F hF)⟩
  · intro hi
    obtain ⟨⟨C,hC,h⟩,_⟩ := h2 (dini_half.mpr hi)
    refine ⟨⟨C,hC,fun F hF => ?_⟩, fun e he S hs hS => ?_⟩
    · obtain ⟨hex,_,hb⟩ := h F hF.1 (hmod F hF)
      refine ⟨hex,?_⟩
      intro u b hu
      obtain ⟨τ,hτ,hest⟩ := (hb u b hu).exists
      exact ⟨τ,(trace_iff_mixed_power hd hJ hw hχ u τ).mp hτ,hest⟩
    · have hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t :=
        fun _ ht' => h0.ge.trans (hm ⟨le_rfl,hr.le⟩ ht' ht'.1)
      obtain ⟨m,hmono,hzero,hlim,hf⟩ := root_dini_chart_modulus hd (by omega)
        hJ hw hχ hg hK hr hm hnn (dini_half.mpr hi) e he S hs hS
      exact ⟨m,hmono,hzero,hlim,fun F hF u b hu => hf u F b hu hF.1 (hmod F hF)⟩

assert_no_sorry MAKH.PaperOne.root_dini_chart_modulus
#print axioms MAKH.PaperOne.root_dini_chart_modulus
assert_no_sorry MAKH.PaperOne.theorem_1_2
#print axioms MAKH.PaperOne.theorem_1_2
end MAKH.PaperOne
