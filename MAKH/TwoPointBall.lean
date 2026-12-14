module

public import MAKH.TwoPointMass
public import MAKH.TwoPointTraceMeas

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "μ₀" => riemannianVolume I₀ M


variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [ConnectedSpace M]
open MAKH.AH MAKH.Intrinsic MAKH.CTW
variable {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

/-- Uniform trace mass on balls for a Lipschitz family. The distances defining
the balls can be those of a different smooth background metric. -/
theorem integral_of_lipschitz (hchart : Mollify.ChartDistance E M)
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ (p : M) (X Y : TangentSpace I₀ p),
      atCenter χ p X (inFrame J p (chartAt E p p) Y) = ⟪X,Y⟫) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x y, |φ x - φ y| ≤ L*dist x y) →
      ∃ τ : M → ℝ, TraceDensity n hw hχ φ τ ∧ Integrable τ μ₀ ∧
        ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ R →
          (∫ y in ball x r, τ y ∂μ₀) ≤ C*r^(2*n-1) := by
  obtain ⟨B,hB,hg'⟩ := Local.gradient_from_lipschitz hchart
  obtain ⟨C,R,hC,hR,hcr⟩ := ball_majorant hchart hd hn hj hw hχ hg (mul_nonneg hL hB)
  refine ⟨C,R,hC,hR,?_⟩
  intro φ F b hs hlip
  obtain ⟨g,hc,⟨f,hf,hf'⟩,hmaj,hint⟩ := hcr φ F b hs
    (hg' φ L hL (hs.1.mdifferentiable (by norm_num)) hlip)
  obtain ⟨τ,ht⟩ := (trace_exists hd hj hw hχ φ).exists
  have ht' := hmaj τ ht
  have hm := measurable_trace hd hj ht hf hf'
  have hi : Integrable g μ₀ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable τ μ₀ := hi.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ht' y).1]
      exact (ht' y).2)
  refine ⟨τ,ht,hi',?_⟩
  intro x r hr hr'
  exact (setIntegral_mono hi'.integrableOn hi.integrableOn (fun y => (ht' y).2)).trans
    (hint x r hr hr')

end MAKH.TwoPoint
