module

public import MAKH.BTWeak
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open InnerProductSpace Laplacian

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lifting map need not be injective. Pairing all directions with J
makes the lifted operator the ordinary Laplacian regardless of the norm. -/
theorem exists_lift (J : E →L[ℝ] E) :
    ∃ T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E)) →L[ℝ] E,
      Function.Surjective T ∧ ∀ {s : Set E}, IsOpen s → ∀ {g : E → ℝ},
        SmoothPSH J g s → ∀ x, T x ∈ s → 0 ≤ Δ (g ∘ T) x := by
  classical
  let d := Fin (Module.finrank ℝ E)
  let e := stdOrthonormalBasis ℝ E
  let b := EuclideanSpace.basisFun (d ⊕ d) ℝ
  let t : d ⊕ d → E := Sum.elim (fun i => e i) (fun i => J (e i))
  let L := b.toBasis.constr ℝ t
  let T := L.toContinuousLinearMap
  have he (i : d ⊕ d) : T (b i) = t i := b.toBasis.constr_basis ℝ t i
  have hsur : Function.Surjective T := by
    change Function.Surjective L
    rw [← LinearMap.range_eq_top]
    refine top_unique ?_
    rw [← e.toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨b (.inl i),he (.inl i)⟩
  refine ⟨T,hsur,?_⟩
  intro s ho g hg x hx
  have hc : ContDiffOn ℝ 2 g s :=
    fun y hy => ((hg y hy).1.of_le (by simp)).contDiffWithinAt
  have hpre := ho.preimage T.continuous
  have hi := T.iteratedFDerivWithin_comp_right hc ho.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hpre hx,iteratedFDerivWithin_of_isOpen _ ho hx] at hi
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [hi,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    he, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => (hg (T x) hx).2 (e i)

end MAKH.BT
