module

public import MAKH.TwoPointMetric

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.AH MAKH.Intrinsic

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

local notation "MetricField" => ContMDiffRiemannianMetric I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)

theorem estimates_with_metric (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (gχ : MetricField) (hgc : ∀ p X Y, χ p X (J p Y) = gχ.inner p X Y)
    (R A : ℝ) (Ω : ℝ → ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (⨆ x, |φ x|) + (⨆ x, ⨆ y, |φ x - φ y| / √(dist x y)) ≤ C) ∧
    (DiniAt Ω R 1 → ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ C) ∧
        (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖) ≤ C ∧
        ∃ τ : M → ℝ, TraceDensity n hw hχ φ τ ∧ Integrable τ (metricVolume gχ) ∧
          ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ S →
            (∫ y in ball x r, τ y ∂metricVolume gχ) ≤ C*r^(2*n-1)) := by
  refine ⟨holder_norm hd hn hj hw hχ hg R A Ω,?_⟩
  intro hi
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  · obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
    obtain ⟨_,hg'⟩ := global_estimates hd hn hj hw hχ hg hR hR'
      (hm.mono Ioc_subset_Icc_self) (fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)) hΩ A
    obtain ⟨G,hG,hgrad⟩ := hg' hi
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) := by
      obtain ⟨g,hg₁,hg₂⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
        (IB:=I₀) (n:=∞) (F:=E) (E:=fun x : M ↦ TangentSpace I₀ x)
      exact ⟨g,hg₁.continuous,hg₂⟩
    have hc := Mollify.riemannian_chart_distance (M:=M) (E:=E)
    obtain ⟨B,S,hB,hS,hb⟩ := metric_integral_of_lipschitz hc hd hn hj hw hχ gχ hgc hG.le
    refine ⟨G+B,S,by positivity,hS,?_⟩
    intro φ F b hs hF hmod
    obtain ⟨hl,hmf⟩ := hgrad φ F b hs hF hmod
    obtain ⟨τ,ht,hi,hmass⟩ := hb φ F b hs hl
    have hgrad' (x : M) := (hmf x).trans (le_add_of_nonneg_right hB)
    refine ⟨hgrad',ciSup_le hgrad',τ,ht,hi,?_⟩
    intro x r hr hr'
    exact (hmass x r hr hr').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG.le) (by positivity))
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ F _ _ _ hmod ↦ (hex ⟨F,hmod⟩).elim⟩

end MAKH.TwoPoint

