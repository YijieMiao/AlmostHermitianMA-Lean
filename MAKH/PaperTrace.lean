module

public import MAKH.TraceForwardLemma
public import MAKH.CTWIdentity

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open MAKH.CTW MAKH.Strong MAKH.Intrinsic MAKH.Chart
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.PaperOne

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

/-- The trace used by the estimates is exactly the mixed exterior power in
§1.1. No equality between the two background forms is assumed. -/
theorem trace_iff_mixed_power (hd : finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (φ τ : M → ℝ) :
    TraceDensity n hw hχ φ τ ↔ ∀ x,
      (n : ℝ) • (realWedge (atCenter χ x) (center_skew hχ x) ^ (n-1) *
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) x)
          (potentialForm_skew φ _ _ x (center_skew hw x))) =
      τ x • realWedge (atCenter χ x) (center_skew hχ x) ^ n := by
  have hne (x : M) := realWedge_power_ne_zero hd _ (frame_square hJ x (mem_extChartAt_target x))
    _ (center_skew hχ x) (center_type hχ x) (center_positive hχ x)
  constructor
  · exact fun h x => (h x).to_wedge (hne x)
  intro he
  obtain ⟨σ,hσ⟩ := (trace_exists hd hJ hw hχ φ).exists
  have eq : τ = σ := by
    funext x
    exact smul_left_injective ℝ (hne x) ((he x).symm.trans ((hσ x).to_wedge (hne x)))
  rwa [eq]

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]

/-- Theorem 1.3(1). The converse constant is independent of the trace cap,
the bound on the data and the modulus. In the forward implication, a single
modulus controls every pair of points of a compact chart set for the entire
family of solutions. The set need not be connected. -/
theorem theorem_1_3_prescribed_trace (hd : finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    (∀ (R A T : ℝ) (Ω : ℝ → ℝ), DiniAt Ω R 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ K : Set V, IsCompact K → K ⊆ e.target →
        ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
        ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
          solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
          IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
          ∀ x ∈ K, ∀ y ∈ K,
          ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ ≤ m (dist x y)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H → ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → hessianSup (E:=V) φ ≤ H →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ ContMDiff I₀ 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
        IsGreatest (range τ) (⨆ x, τ x) ∧ (⨆ x, τ x) ≤ C*(1+H)) := by
  have hn' : 0 < n := by omega
  obtain ⟨hf,hc⟩ := lemma_4_1 hd hn' hJ hw hχ hg
  refine ⟨?_,hc⟩
  intro R A T Ω hi
  refine ⟨(hf R A T Ω hi).1,?_⟩
  intro e he K hK ht
  exact TraceForward.pullback_modulus hd hn' hJ hw hχ hg R A T Ω hi e.symm K hK
    (fun _ hz ↦ (contMDiffAt_symm_of_mem_maximalAtlas he (ht hz)).of_le (by simp))

end MAKH.PaperOne
