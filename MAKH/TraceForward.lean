module

public import MAKH.TraceForwardGlobal
public import MAKH.TraceWindowCompact

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

/-- Lemma 4.1, forward implication. Both the intrinsic bound and the
continuity radius for the real second derivative on an arbitrary compact
part of an arbitrary chart are uniform over the given class of solutions. -/
theorem forward (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
    ∀ p : M, ∀ K : Set V, IsCompact K → K ⊆ (chartAt V p).target →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
        ‖Jet.d2 (localPotential V φ p) x - Jet.d2 (localPotential V φ p) y‖ < ε := by
  obtain ⟨C,hC,hglobal⟩ := global_forward hd hn hJ hw hχ hg R A T Ω hi
  refine ⟨⟨C,hC,hglobal⟩,?_⟩
  intro p K hK hsub ε hε
  let Z := {φ : M → ℝ // ∃ (F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b ∧ ContMDiff I₀ 𝓘(ℝ) ∞ φ ∧ (∀ x, |F x| ≤ A) ∧
      IsDataModulus F Ω R ∧ TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T}
  let f := fun a : Z ↦ Jet.d2 (localPotential V a.val p)
  have hl (z) (hz : z ∈ K) :
      ∃ U ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ a : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f a x) (f a y) < ε := by
    have ht : z ∈ (extChartAt I₀ p).target := by simpa [mfld_simps] using hsub hz
    obtain ⟨U,hU,_,_,hmain⟩ := local_forward hd hn hJ hw hχ hg R A T Ω hi p z ht
    refine ⟨U,hU,?_⟩
    intro η hη
    obtain ⟨δ,hδ,h⟩ := hmain C hC.le η hη
    refine ⟨δ,hδ,?_⟩
    intro a x hx y hy hxy
    obtain ⟨F,b,τ,hs,hφ,hF,hm,ht',hτ⟩ := a.property
    refine (dist_eq_norm (f a x) (f a y)).trans_lt ?_
    exact (h a.val F b τ hs hφ hF hm ht' hτ).2
      (hglobal a.val F b τ hs hφ hF hm ht' hτ) x hx y hy hxy
  obtain ⟨δ,hδ,h⟩ := Frozen.uniform_on_compact K hK f hl ε hε
  refine ⟨δ,hδ,?_⟩
  intro φ F b τ hs hφ hF hm ht hτ x hx y hy hxy
  refine (dist_eq_norm (Jet.d2 (localPotential V φ p) x) (Jet.d2 (localPotential V φ p) y)).symm.trans_lt ?_
  exact h ⟨φ,F,b,τ,hs,hφ,hF,hm,ht,hτ⟩ x hx y hy hxy

end MAKH.TraceForward
