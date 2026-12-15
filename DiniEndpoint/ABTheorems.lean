module

public import DiniEndpoint.ABGraphBounds
public import DiniEndpoint.ABBlowup

/-!
# The ordinary Dini threshold

The two final statements below use only the background, dimension,
modulus and size hypotheses. The constants are quantified before the
choice of data. The negative assertion is local at any prescribed point.
-/

@[expose] public section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {A R K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000


/-- Smooth comparison from the original data on a compact background. -/
theorem smooth_comparison (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (A : ℝ) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    SmoothComparison n hw hχ A R Ω :=
  Auxiliary.smooth_of_graph hd hn hJ hw hχ hg A hR hΩ hnn hi
    (Auxiliary.graph_bounds hd hn hJ hw hg)

/-- Theorem A. Existence, uniqueness, the a priori estimates and the
common modulus of the real Hessian on compact chart sets. -/
theorem theorem_A (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    (∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        ReferenceBounds J ωg χ B u ∧
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖) ∧
    ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
      ∀ S : Set V, IsCompact S → S ⊆ e.target →
      ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S,
          ‖Jet.d2 (u ∘ e.symm) x - Jet.d2 (u ∘ e.symm) y‖ ≤ m (dist x y) :=
  theorem_A_of_comparison hd hn hJ hw hχ hg hA hR hΩ hnn hi
    (Auxiliary.scaled_of_graph hd hn hJ hw hχ hg A hR hΩ hnn
      (Auxiliary.graph_bounds hd hn hJ hw hg))

omit [IsContMDiffRiemannianBundle I₀ ∞ V (fun x : M ↦ TangentSpace I₀ x)]
    [IsRiemannianManifold I₀ M] [CompactSpace M] [ConnectedSpace M] in
/-- Smoothness of the datum follows from smoothness of the solution. -/
theorem smooth_data (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {u F : M → ℝ} {b : ℝ}
    (hs : solution n hw hχ u F b) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    ContMDiff I₀ 𝓘(ℝ) ∞ F := by
  have hm := CTW.solution_background hJ hw hχ hu hs
  have h : ContMDiff I₀ 𝓘(ℝ) ∞ (fun x => F x + b) := by
    apply background_ratio_smooth hd hJ hm hχ
    intro p
    convert hs.2.2.2 p using 3
    exact CTW.liftForms_center _ p
  simpa using h.sub (contMDiff_const (c:=b))

/-- Theorem B. The three equivalences and the common counterexample
sequence on each fixed background of complex dimension at least two. -/
theorem theorem_B
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀)) :
    (DiniAt Ω r₀ 1 ↔ ∃ T : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (DiniAt Ω r₀ 1 ↔ ∃ H : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      hessianSup (E:=V) u ≤ H) ∧
    (DiniAt Ω r₀ 1 ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) ∧
    (¬ DiniAt Ω r₀ 1 → ∀ o : M, SharpSequence n hw hχ K r₀ Ω o) := by
  have hn' : 0 < n := by omega
  have hnn (t : ℝ) (ht : t ∈ Icc 0 r₀) : 0 ≤ Ω t :=
    hz.ge.trans (hm ⟨le_rfl,hr.1.le⟩ ht ht.1)
  obtain ⟨ht,hh,he,hb⟩ := theorem_B_of_comparison hd hn hJ hw hχ hg hK hr hm hc hz hΩ
    (Auxiliary.scaled_of_graph hd hn' hJ hw hχ hg K hr.1 hm hnn
      (Auxiliary.graph_bounds hd hn' hJ hw hg))
    (smooth_comparison hd hn' hJ hw hχ hg K hr.1 hm hnn)
  refine ⟨⟨fun hi => ?_,?_⟩,⟨fun hi => ?_,?_⟩,he,hb⟩
  · obtain ⟨T,h⟩ := ht.mp hi
    exact ⟨T,fun u F b hs hu ha hf => h u F b ⟨hs,hu,smooth_data hd hJ hs hu,ha,hf⟩⟩
  · rintro ⟨T,h⟩
    exact ht.mpr ⟨T,fun u F b hs => h u F b hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2⟩
  · obtain ⟨H,h⟩ := hh.mp hi
    exact ⟨H,fun u F b hs hu ha hf => h u F b ⟨hs,hu,smooth_data hd hJ hs hu,ha,hf⟩⟩
  · rintro ⟨H,h⟩
    exact hh.mpr ⟨H,fun u F b hs => h u F b hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2⟩

end MAKH.AB
