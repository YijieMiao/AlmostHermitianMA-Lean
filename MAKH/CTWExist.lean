module

public import MAKH.CTWSolveFinish
public import MAKH.CTWChangeMetric
public import MAKH.CTWLocalEnergy

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold ENNReal Distributions InnerProductSpace NNReal

namespace MAKH.CTW
open SobolevH1

open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)


/-- The negative shift solves the equation for every smooth datum.
The background is an arbitrary smooth positive real (1,1)-form. -/
theorem smooth_shift (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → ∀ y : C(M,ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ y →
      ∃ v : C^∞⟮I₀,M; ℝ⟯, Canonical n hw v (fun p => y p + s * v p) := by
  refine with_positive_metric hJ hw ?_
  intro g hc hs hw' hg
  obtain ⟨S,hS,hsol⟩ := solve_of_chartEnergy hd hJ hw' hg
  exact ⟨S,hS,fun s hss y hy ↦ hsol s hss y (chart_energy hd hJ hw' s y hy)⟩

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open Intrinsic Strong Chart

omit [CompleteSpace Y] in
theorem smooth_shift_of_estimate (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hest : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ ∀ x,
      ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖)) :
    ∃ s : ℝ, 0 < s ∧ Function.Surjective (L - s • ι : X →L[ℝ] Y) := by
  refine with_positive_metric hJ hw ?_
  intro g hc' hs hw' hg
  exact shift_of_estimate hd hJ hw' hg ev ι L hev hu hc hinc hdense
    (fun s _ y hy ↦ chart_energy hd hJ hw' s (ev y) hy) hest

/-- Openness on abstract Banach spaces satisfying the stated analytic estimates.
There is no chart integration or solvability assumption. -/
theorem smooth_open (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hi : Function.Injective ι)
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hest : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ ∀ x,
      ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖))
    (hcont : Equicontinuous (fun x : Metric.closedBall (0:X) 1 => ⇑(ev (ι x))))
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (m : X →L[ℝ] ℝ) (e : Y)
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c)
    (he : ∀ p, ev e p = 1) {A : X → Y}
    (hdA : HasStrictFDerivAt A (L - m.smulRight e) 0)
    (hA : ∀ᶠ z in 𝓝 (0:X), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    Filter.map A (𝓝 0) = 𝓝 (A 0) ∧
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ y : Y, ((∃ x, L x = y) ↔ (∫ p, ev y p ∂μ) = 0) ∧
        ((∫ p, ev y p ∂μ) = 0 → ∃! x, L x = y ∧ m x = 0) := by
  refine with_positive_metric hJ hw ?_
  intro g hc hs hw' hg
  exact open_of_estimates hd hJ hw' hg ev ι L hev hi hu hinc hdense
    (fun s _ y hy ↦ chart_energy hd hJ hw' s (ev y) hy)
    hest hcont hint m e hm he hdA hA

end MAKH.CTW
