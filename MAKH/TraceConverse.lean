module

public import MAKH.TraceConverseCore
public import MAKH.TraceGradient

@[expose] public section
noncomputable section
open TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set
open MAKH.AH MAKH.Riemannian MAKH.CTW Module
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- MA Lemma 4.1, converse. The geometric constant controls the absolute
trace for every C² potential. Neither admissibility nor any information
on a density is needed for this direction. -/
theorem trace_converse
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ τ : M → ℝ) (H : ℝ),
      ContMDiff I₀ 𝓘(ℝ) 2 φ → TraceDensity n hw hχ φ τ → 0 ≤ H →
      (∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖) →
      ∀ x, |τ x| ≤ C*(1+H) := by
  obtain ⟨K,D,hK,hD,hp⟩ := trace_of_jets hd hJ hw hχ hm
  obtain ⟨C,hC,hg⟩ := trace_gradient (E:=E) (M:=M)
  refine ⟨n*((1+C*D/2)*K)+1,by positivity,?_⟩
  intro φ τ H hφ ht hH hh x
  refine (hp φ τ (C*(1+H)) H hφ ht (by positivity) hH x (hg φ H hφ hH hh x) (hh x)).trans ?_
  linarith only [hH]

/-- The form for solution families. For each common real Hessian bound H
choose one trace bound before the family of potentials, densities, and
normalizing constants. The trace is determined uniquely by the volume derivative. -/
theorem uniform_trace_converse
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) {H : ℝ} (hH : 0 ≤ H) :
    ∃ T : ℝ, 0 < T ∧ ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b →
      (∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖) →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ (∀ x, 0 ≤ τ x) ∧ (⨆ x, τ x) ≤ T := by
  obtain ⟨C,hC,hc⟩ := trace_converse hd hJ hw hχ hm
  obtain ⟨A,hA,ha⟩ := trace_majorant hd hJ hw hχ
  refine ⟨C*(1+H),by positivity,?_⟩
  intro φ F b hs hh
  have hex := trace_exists hd hJ hw hχ φ
  obtain ⟨τ,ht⟩ := hex.exists
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hJ hχ φ).exists
  refine ⟨τ,⟨ht,fun x => (ha hs ht hf x).1,ciSup_le fun x => ?_⟩,fun _ hu => hex.unique hu.1 ht⟩
  exact (le_abs_self _).trans (hc φ τ H hs.1 ht hH hh x)

end MAKH.TwoPoint
