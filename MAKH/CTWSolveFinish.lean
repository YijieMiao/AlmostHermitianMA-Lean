module

public import MAKH.CTWSolveDense
public import MAKH.CTWSolveCompact
public import MAKH.CTWSolveRange
public import MAKH.CTWSolveResidual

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
local notation "μ₀" => riemannianVolume I₀ M

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open Intrinsic Strong Chart

/-- Conditional openness for the exterior-power residual. All PDE
solvability conclusions here are derived. The hypotheses still include the
smooth coordinate identity, estimates, choice of function spaces and strict
differentiability at the given background. -/
theorem open_of_estimates (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hi : Function.Injective ι)
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hch : ∀ s : ℝ, 0 < s → ∀ y : Y,
      ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) → ChartEnergy n hw s (ev y))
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
  have hc := canonical_of_residual hw ev ι L m e he hdA hA
  have hk := compact_of_interpolation ev ι hcont hint
  obtain ⟨s,hs,hsol⟩ := shift_of_estimate hd hJ hw hg ev ι L hev hu hc hinc hdense hch hest
  obtain ⟨μ,_,hμ,_,h⟩ := solve_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsol
  exact ⟨open_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsol hdA,
    μ,hμ,fun y => (h y).2.2⟩

end MAKH.CTW
