module
public import Paper.Front

/-! Theorems A and B using the compactness argument of Section 3.1.
The limiting argument calls the existing chart and trace estimates.
The non-Dini half calls the actual counterexample construction. -/
@[expose] public section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB.Front

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {A R K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000


/-- Theorem A with one common bound for (1.3) and (1.4).
The smooth Hessian estimate at every rescaling uses Section 3.1. -/
theorem theorem_A_compactness (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    (∃ C : ℝ, 0 < C ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        ReferenceBounds J ωg χ C u ∧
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
          ‖Jet.d2 (u ∘ e.symm) x - Jet.d2 (u ∘ e.symm) y‖ ≤ m (dist x y) := by
  classical
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E:=V) (M:=M)
  have htrace : ∀ t : ℝ, 1 ≤ t → DiniAt (scaled t Ω) (R/t) 1 →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled t Ω) (R/t) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T := by
    intro t ht hdi
    have hp := zero_lt_one.trans_le ht
    have hinc (a : ℝ) (ha : a ∈ Icc 0 (R/t)) : t*a ∈ Icc 0 R :=
      ⟨mul_nonneg hp.le ha.1,by rw [mul_comm]; exact (le_div_iff₀ hp).mp ha.2⟩
    have hm : MonotoneOn (scaled t Ω) (Icc 0 (R/t)) := by
      intro a ha b hb hab
      exact mul_le_mul_of_nonneg_left (add_le_add (hΩ (hinc a ha) (hinc b hb)
        (mul_le_mul_of_nonneg_left hab hp.le)) hab) hp.le
    have hn' (a : ℝ) (ha : a ∈ Icc 0 (R/t)) : 0 ≤ scaled t Ω a :=
      mul_nonneg hp.le (add_nonneg (hnn _ (hinc a ha)) ha.1)
    obtain ⟨H,_,hest⟩ := smooth_hessian_of_compactness hd hn hJ hw hχ hg
      A (div_pos hR hp) hm hn' hdi
    obtain ⟨C,hC,htr⟩ := trace_converse_sup hd hJ hw hχ hg
    refine ⟨C * (1+H), ?_⟩
    intro u F b τ hF ha hf hu hs hτ
    obtain ⟨σ,⟨hσ,_,he⟩,_⟩ := htr u F b hs hu
    have eq : τ = σ := (trace_exists hd hJ hw hχ u).unique hτ hσ
    rw [eq]
    exact he.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hest u F b hF ha hf hu hs)) hC.le)
  constructor
  · obtain ⟨B,_,_,hB,_,_,hb⟩ :=
      Frozen.ordinary_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi
        (CTW.smooth_exists hd hn hJ hw hχ hg) htrace
    obtain ⟨H,hH,hreal⟩ := Frozen.covariant_of_jets hK hB.le
    obtain ⟨D,hD,htr⟩ := trace_converse hd hJ hw hχ hg
    let T := D*(1+H)
    obtain ⟨Z,hZ,href⟩ := Frozen.reference_of_trace hd hJ hw hχ A T
    obtain ⟨G,hG,hbnd⟩ := AH.normalization hd hJ hw hχ
    obtain ⟨L,hl⟩ := (isCompact_range (background_ratio_smooth hd hJ hw hχ hG).continuous.abs).bddAbove
    obtain ⟨P,hP,hgrad⟩ := trace_gradient (E:=V) (M:=M)
    let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    let : MeasurableSpace V := borel V
    have : BorelSpace V := ⟨rfl⟩
    let μ : Measure V := Measure.addHaar
    have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
    obtain ⟨U,hU,hval⟩ := Abp.c0_uniform μ hd hJ hw hχ A
    let C := max Z (max H (A+L+U+P*(1+H)+H+T))
    have hCH : H ≤ C := le_max_of_le_right (le_max_left _ _)
    refine ⟨C,hZ.trans_le (le_max_left _ _),?_⟩
    intro F ha hf
    obtain ⟨u,b,hs,hu,hv,_,_,hjet,_⟩ := hb F ha hf
    have hh := hreal u hs.1 hjet
    have hess : hessianSup (E:=V) u ≤ H :=
      ciSup_le fun x => (norm_hessian_iff hH.le).mpr (hh x)
    obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hχ u).exists
    have ht (x : M) : τ x ≤ T := (le_abs_self _).trans (htr u τ H hs.1 hτ hH.le hh x)
    have hbound := href C (le_max_left _ _) u F b τ hs ha hτ ht
    refine ⟨u,b,hs,hu,hv,hbound,⟨τ,⟨hτ,?_⟩,
      fun _ ht' => (trace_exists hd hJ hw hχ u).unique ht'.1 hτ⟩,?_⟩
    · obtain ⟨x,y,_,_,hx,hy⟩ := hbnd u F b hs
      have hab : |b| ≤ A+L := by
        have h₁ : |G x| ≤ L := hl (mem_range_self x)
        have h₂ : |G y| ≤ L := hl (mem_range_self y)
        exact abs_le.mpr ⟨by linarith only [hx,(abs_le.mp h₁).1,(abs_le.mp (ha x)).2],
          by linarith only [hy,(abs_le.mp h₂).2,(abs_le.mp (ha y)).1]⟩
      have hval' (z : M) : |u z| ≤ U :=
        abs_le.mpr ⟨(hval u F b hs ha z).1,(hval u F b hs ha z).2.trans hU.le⟩
      have hgrad' (z : M) : ‖mfderiv I₀ 𝓘(ℝ) u z‖ ≤ P*(1+H) := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro X
        rw [norm_tangentSpace_vectorSpace,← mvfderiv_apply_eq_mfderiv_apply]
        exact ((mvfderiv I₀ u z).le_opNorm X).trans
          (mul_le_mul_of_nonneg_right (hgrad u H hs.1 hH.le hh z) (norm_nonneg _))
      exact le_max_of_le_right (le_max_of_le_right
        (add_le_add (add_le_add (add_le_add (add_le_add hab (ciSup_le hval'))
          (ciSup_le hgrad')) hess) (ciSup_le ht)))
    · intro x X Y
      exact (hh x X Y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCH (norm_nonneg X)) (norm_nonneg Y))
  · intro e he S hs ht
    obtain ⟨m,hm,hz,hl,hmod⟩ :=
      PaperOne.ordinary_pullback_modulus hd hn hJ hw hχ hg hA hR hΩ hnn hi htrace
        e.symm S hs (fun _ hx =>
          (contMDiffAt_symm_of_mem_maximalAtlas he (ht hx)).of_le (by simp))
    refine ⟨m,hm,hz,hl,?_⟩
    intro u F b hu ha hf x hx y hy
    rw [dist_eq_norm]
    exact hmod u F b hu ha hf x hx y hy

/-- Theorem B. Sufficiency uses the same compactness argument as Theorem A.
Necessity and the asserted sequence follow from the cutoff construction. -/
theorem theorem_B_compactness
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
  obtain ⟨ht,hh,he⟩ := theorem_B_necessity hd hn hJ hw hχ hg hK hr hm hc hz hΩ
  refine ⟨⟨fun hi => ?_,?_⟩,⟨fun hi => ?_,?_⟩,⟨fun hi => ?_,he⟩,
    theorem_B_nonDini hd hn hJ hw hχ hg hK hr hm hc hz hΩ⟩
  · obtain ⟨H,hH,hest⟩ := smooth_hessian_of_compactness hd hn' hJ hw hχ hg K hr.1 hm hnn hi
    obtain ⟨D,_,htr⟩ := trace_converse hd hJ hw hχ hg
    refine ⟨D*(1+H),?_⟩
    intro u F b hs hu ha hf τ hτ x
    have hess := hest u F b (smooth_data hd hJ hs hu) ha hf hu hs
    exact (le_abs_self _).trans (htr u τ H hs.1 hτ hH.le ((hessianSup_le_iff hu hH.le).mp hess) x)
  · rintro ⟨T,h⟩
    exact ht ⟨T,fun u F b hs => h u F b hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2⟩
  · obtain ⟨H,_,hest⟩ := smooth_hessian_of_compactness hd hn' hJ hw hχ hg K hr.1 hm hnn hi
    exact ⟨H,fun u F b hs hu ha hf => hest u F b (smooth_data hd hJ hs hu) ha hf hu hs⟩
  · rintro ⟨H,h⟩
    exact hh ⟨H,fun u F b hs => h u F b hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2⟩
  · obtain ⟨⟨_,_,hsol⟩,_⟩ :=
      theorem_A_compactness hd hn' hJ hw hχ hg hK.le hr.1 hm hnn hi
    intro F ha hf
    obtain ⟨u,b,hs,_⟩ := hsol F ha hf
    exact ⟨u,b,hs⟩

end MAKH.AB.Front

assert_no_sorry MAKH.AB.gradient_square
assert_no_sorry MAKH.AB.reciprocal_weight
assert_no_sorry MAKH.AB.absorb_log
assert_no_sorry MAKH.AB.power_absorption
assert_no_sorry MAKH.AB.Auxiliary.jets
assert_no_sorry MAKH.AB.Front.theorem_A_compactness
assert_no_sorry MAKH.AB.Front.theorem_B_compactness
#check MAKH.AB.Front.theorem_A_compactness
#check MAKH.AB.Front.theorem_B_compactness
#print axioms MAKH.AB.Front.theorem_A_compactness
#print axioms MAKH.AB.Front.theorem_B_compactness
