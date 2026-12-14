module

public import MAKH.TraceForwardPullback
public import MAKH.TraceConverseSmooth

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TwoPoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

/-- Both directions of Lemma 4.1, with the coordinate conclusion on
every compact subset of any chart in the maximal smooth atlas.
The converse is independent of the data modulus and the bound for F. -/
theorem lemma_4_1 (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    (∀ (R A T : ℝ) (Ω : ℝ → ℝ), DiniAt Ω R 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ K : Set V, IsCompact K → K ⊆ e.target →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
          solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
          IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
          ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
          ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ < ε) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H → ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → hessianSup (E:=V) φ ≤ H →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ ContMDiff I₀ 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
        IsGreatest (range τ) (⨆ x, τ x) ∧ (⨆ x, τ x) ≤ C*(1+H)) := by
  refine ⟨?_,lemma_4_1_converse hd hJ hw hχ hg⟩
  intro R A T Ω hi
  refine ⟨TraceForward.global_forward hd hn hJ hw hχ hg R A T Ω hi,?_⟩
  intro e he K hK ht
  exact TraceForward.pullback hd hn hJ hw hχ hg R A T Ω hi e.symm K hK
    (fun _ hz ↦ (contMDiffAt_symm_of_mem_maximalAtlas he (ht hz)).of_le (by simp))

end MAKH.TwoPoint
