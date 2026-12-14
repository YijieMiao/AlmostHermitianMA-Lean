module
public import MAKH.AccelExact
public import MAKH.TwoPointFull
public import MAKH.TraceConverseSmooth
public import MAKH.TraceWindowGlobal

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.Profile

open MAKH.AH MAKH.Intrinsic MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1100000

section
variable [MeasurableSpace M] [BorelSpace M]

/-- The volume metric may differ from the distance metric. The local
volume estimate only needs control of charts for the latter. -/
theorem metric_trace_growth (hchart : Mollify.ChartDistance E M)
    (g : ContMDiffRiemannianMetric I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x))
    {T : ℝ} (hT : 0 < T) :
    ∃ C S : ℝ, T ≤ C ∧ 0 < S ∧ ∀ τ : M → ℝ, Continuous τ → (∀ y, τ y ≤ T) →
      Integrable τ (metricVolume g) ∧ ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ S →
        (∫ y in ball x r, τ y ∂metricVolume g) ≤ C*r^finrank ℝ E := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  obtain ⟨V,S,hV,hS,hvol⟩ := volume_growth hchart
  refine ⟨T+V*T,S,le_add_of_nonneg_right (by positivity),hS,?_⟩
  intro τ hc hτ
  let μ := riemannianVolume I₀ M
  have hi : Integrable τ μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi,?_⟩
  intro x r hr hrS
  have hconst : Integrable (fun _ : M => T) μ := integrable_const T
  apply (setIntegral_mono hi.integrableOn hconst.integrableOn hτ).trans
  rw [setIntegral_const,smul_eq_mul]
  calc
    _ ≤ (V*r^finrank ℝ E)*T := mul_le_mul_of_nonneg_right (hvol x r hr hrS) hT.le
    _ ≤ _ := by linarith only [mul_pos hT (pow_pos hr (finrank ℝ E))]

end

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

/-- The closing estimate of §3. Balls are taken in the original metric
and the integral uses precisely the volume of χ(·, J·). -/
theorem trace_ball [MeasurableSpace M] [BorelSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      hessianSup (E:=E) φ ≤ C ∧
      ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ C ∧
        Integrable τ (metricVolume (GeoPath.chiMetric hj hχ)) ∧
        ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ S →
          (∫ y in ball x r, τ y ∂metricVolume (GeoPath.chiMetric hj hχ)) ≤ C*r^(2*n) := by
  obtain ⟨T,hT,ht⟩ := uniform_smooth_estimate_exact hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) := by
    obtain ⟨g,hg₁,hg₂⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB:=I₀) (n:=∞) (F:=E) (E:=fun x : M ↦ TangentSpace I₀ x)
    exact ⟨g,hg₁.continuous,hg₂⟩
  have hc := Mollify.riemannian_chart_distance (M:=M) (E:=E)
  obtain ⟨C,S,hC,hS,hball⟩ := metric_trace_growth hc (GeoPath.chiMetric hj hχ) hT
  refine ⟨C,S,hT.trans_le hC,hS,?_⟩
  intro φ F b hs hφ hF hmod
  obtain ⟨hH,τ,hτ,hbound⟩ := ht φ F b hs hφ hF hmod
  have hp (y : M) : τ y ≤ T :=
    ((trace_sup_attained hd hj hφ hτ).2 (mem_range_self y)).trans hbound
  refine ⟨hH.trans hC,τ,hτ,hbound.trans hC,?_⟩
  rw [← hd]
  exact hball τ (trace_smooth hd hj hφ hτ).continuous hp

/-- Remark 3.5. The common window is relative to ωg. The bound used for
the trace is relative to χ. Neither the choice of a maximizing pair nor
the solution appears among the parameters of κ. -/
theorem remark_3_5 (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      EllipticWindow J ωg κ φ := by
  obtain ⟨T,_,ht⟩ := uniform_smooth_estimate_exact hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F
  obtain ⟨κ,hκ,hκ',hwin⟩ := Frozen.window_of_sup_trace hd hj hw hχ K_F T
  refine ⟨κ,hκ,hκ',?_⟩
  intro φ F b hs hφ hF hmod
  obtain ⟨_,τ,hτ,hbound⟩ := ht φ F b hs hφ hF hmod
  exact hwin φ F b τ hs hφ hF hτ hbound

end MAKH.Profile
