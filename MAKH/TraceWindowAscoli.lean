module

public import MAKH.TraceWindowJets
public import MAKH.TraceForward

@[expose] public section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {p : ι → M} {K : ι → Set V}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- MA Lemma 4.1 in the exact uniformity needed for Arzelà–Ascoli. All
constants and the modulus precede every solution and every datum.
No regularity of the datum beyond its given modulus is required here. -/
theorem estimates_of_trace (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K) (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ (κ B r : ℝ) (m : ℝ → ℝ), 0 < κ ∧ κ < 1 ∧ 0 < B ∧ 0 < r ∧
    Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      EllipticWindow J ωg κ φ ∧
      (∀ a, ∀ x ∈ K a, JetBound B (localPotential V φ (p a)) x) ∧
      ∀ a, ∀ x ∈ K a, ∀ y ∈ K a, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (localPotential V φ (p a))) x -
          fderiv ℝ (fderiv ℝ (localPotential V φ (p a))) y‖ ≤ m ‖x-y‖ := by
  obtain ⟨⟨H,_,hh⟩,heq⟩ := TraceForward.forward hd hn hJ hw hχ hg R A T Ω hi
  obtain ⟨B,hB,hjet⟩ := jets_of_dini hd hn hJ hw hχ hg hK R A H Ω hi
  obtain ⟨κ,hκ,hκ',hwnd⟩ := window_of_sup_trace hd hJ hw hχ A T
  let Z := {φ : M → ℝ // ∃ (F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b ∧
    ContMDiff I₀ 𝓘(ℝ) ∞ φ ∧ (∀ x, |F x| ≤ A) ∧ IsDataModulus F Ω R ∧
    TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T}
  let f := fun a (u : Z) => Jet.d2 (localPotential V u.val (p a))
  have hu (a : ι) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : Z, ∀ x ∈ K a, ∀ y ∈ K a,
        dist x y ≤ δ → dist (f a u x) (f a u y) < ε := by
    obtain ⟨δ,hδ,hd'⟩ := heq (p a) (K a) (hK.1 a) (hK.2.2.1 a) ε hε
    refine ⟨δ,hδ,?_⟩
    intro u x hx y hy hxy
    obtain ⟨F,b,τ,hs,hφ,hF,hm,ht,hτ⟩ := u.property
    apply (dist_eq_norm (f a u x) (f a u y)).trans_lt
    exact hd' u.val F b τ hs hφ hF hm ht hτ x hx y hy hxy
  obtain ⟨r,m,hr,hmo,hm0,hml,hmu⟩ := finite_modulus K f hu
  refine ⟨κ,B,r,m,hκ,hκ',hB,hr,hmo,hm0,hml,?_⟩
  intro φ F b τ hs hφ hF hm ht hτ
  refine ⟨hwnd φ F b τ hs hφ hF ht hτ,
    hjet φ F b hs hφ hF hm (hh φ F b τ hs hφ hF hm ht hτ),?_⟩
  intro a x hx y hy hxy
  let u : Z := ⟨φ,F,b,τ,hs,hφ,hF,hm,ht,hτ⟩
  have hm' := hmu a u x hx y hy ((dist_eq_norm x y).trans_lt hxy)
  rw [dist_eq_norm, dist_eq_norm] at hm'
  exact hm'

end MAKH.Frozen
