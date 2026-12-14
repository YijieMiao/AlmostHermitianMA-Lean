module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory

namespace MAKH.BT

/-- Integration over a fixed compact set. Continuity on compact parameter
rectangles gives a single integrable majorant for each local derivative. -/
theorem compact_deriv {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : Set X} (hc : IsCompact K)
    {f g : ℝ → X → ℝ} (hf : ∀ t, ContinuousOn (f t) K)
    (hg : ContinuousOn (fun p : ℝ × X => g p.1 p.2) (univ ×ˢ K))
    (hd : ∀ x ∈ K, ∀ t : ℝ, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in K, f s x ∂μ) (∫ x in K, g t x ∂μ) t := by
  have hg₁ : ContinuousOn (g t) K :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨mem_univ _,h⟩)
  have hg₂ := hg.mono (Set.prod_mono (subset_univ (closedBall t 1)) (Subset.refl K))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod hc).exists_bound_of_continuousOn hg₂
  have hK : ∀ᵐ x ∂μ.restrict K, x ∈ K := ae_restrict_mem hc.measurableSet
  have hi : IntegrableOn (fun _ => B) K μ := integrableOn_const hc.measure_lt_top.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (closedBall_mem_nhds t (by norm_num : (0:ℝ) < 1)) ?_
    ((hf t).integrableOn_compact hc) (hg₁.integrableOn_compact hc).aestronglyMeasurable
    ?_ hi ?_).2
  · exact Eventually.of_forall fun s => ((hf s).integrableOn_compact hc).aestronglyMeasurable
  · exact hK.mono fun x hx s hs => hB (s,x) ⟨hs,hx⟩
  · exact hK.mono fun x hx s _ => hd x hx s

/-- A nonnegative derivative controls the two endpoints of the path. -/
theorem endpoint_mono {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) : f 0 ≤ f 1 := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    _ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  intro x hx
  rw [(hd x).deriv]
  exact hp x (interior_subset hx)

theorem endpoint_anti {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, g t ≤ 0) : f 1 ≤ f 0 := by
  simpa only [neg_le_neg_iff] using endpoint_mono (f:=fun t => -f t) (g:=fun t => -g t)
    (fun t => (hd t).neg) (fun t ht => neg_nonneg.mpr (hp t ht))

end MAKH.BT
