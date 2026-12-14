module

public import MAKH.AbpGlobal
public import MAKH.AbpRellich

@[expose] public section

/-!
# A common modulus by chartwise Rellich compactness and the relative ABP estimate

Chartwise integral bounds are needed only on compact balls inside charts.
The finite atlas will be selected independently of the sequence.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {ι : Type*}
  {u : ι → C(M,ℝ)} {K₀ : ℝ}

/-- Simultaneous extraction on finitely many charts, with the integrals on
the manifold evaluated using the actual pushforward measure. -/
theorem rellich_atlas (W : List (M × ℝ)) (hW : ∀ P ∈ W, validPatch E P)
    (hu : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (u i))
    (hK : 0 ≤ K₀) (hb : ∀ i x, |u i x| ≤ K₀)
    (hD : ∀ (p : M) (R : ℝ), 0 < R → closedBall (chartAt E p p) R ⊆ (chartAt E p).target →
      ∃ C : ℝ, ∀ i, (∫ x in closedBall (chartAt E p p) R,
        ‖fderiv ℝ (localPotential E (u i) p) x‖ ∂μ) ≤ C)
    (w : ℕ → ι) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (∫ y, |u (w (τ i)) y - u (w (τ j)) y| ∂atlasMeasure μ W) < ε := by
  induction W generalizing w with
  | nil =>
    refine ⟨id,strictMono_id,fun ε hε ↦ ⟨0,fun _ _ _ _ ↦ ?_⟩⟩
    simpa [atlasMeasure] using hε
  | cons P W ih =>
    obtain ⟨p,R⟩ := P
    have hp := hW (p,R) (by simp)
    have hR : 0 < 2 * R := mul_pos two_pos hp.1
    let f := fun i ↦ localPotential E (u (w i)) p
    have hf (i) : ∀ x ∈ (chartAt E p).target, ContDiffAt ℝ 1 (f i) x :=
      fun _ hx ↦ ((chartAt E p).open_target.contDiffOn_iff.mp
        (potential_smoothOn (hu (w i)) p (Subset.refl _)) hx).of_le (by simp)
    obtain ⟨σ,hσ,hs⟩ := rellich_on_chart μ hR (chartAt E p).open_target hp.2 f hf hK
      (fun i x ↦ hb (w i) _) (by
        intro r hr hsub
        obtain ⟨C,hC⟩ := hD p r (hR.trans hr) hsub
        exact ⟨C,fun i ↦ hC (w i)⟩)
    obtain ⟨τ,hτ,ht⟩ := ih (fun P hP ↦ hW P (List.mem_cons_of_mem _ hP)) (w ∘ σ)
    refine ⟨σ ∘ τ,hσ.comp hτ,fun ε hε ↦ ?_⟩
    obtain ⟨N,hN⟩ := hs _ (half_pos hε)
    obtain ⟨L,hL⟩ := ht _ (half_pos hε)
    refine ⟨max N L, fun i hi j hj ↦ ?_⟩
    let g := fun y ↦ |u (w (σ (τ i))) y - u (w (σ (τ j))) y|
    have hg : Continuous g := ((u _).continuous.sub (u _).continuous).abs
    have hμ : IsFiniteMeasure (patchMeasure μ (p,R)) := by
      simpa [atlasMeasure] using atlasMeasure_finite μ [(p,R)]
    have hν := atlasMeasure_finite μ W
    have hgi (ν : Measure M) [IsFiniteMeasure ν] : Integrable g ν :=
      memLp_one_iff_integrable.mp (ContinuousMap.memLp ν ℝ (⟨g,hg⟩ : C(M,ℝ)))
    change (∫ y, g y ∂(patchMeasure μ (p,R) + atlasMeasure μ W)) < ε
    have hh := (chartAt E p).continuousOn_symm.mono hp.2
    rw [integral_add_measure (hgi _) (hgi _),patchMeasure,
      integral_map (hh.aemeasurable isClosed_closedBall.measurableSet) hg.aestronglyMeasurable]
    exact (add_lt_add (hN (τ i) (((le_max_left _ _).trans hi).trans (hτ.id_le i))
      (τ j) (((le_max_left _ _).trans hj).trans (hτ.id_le j)))
      (hL i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj))).trans_eq
        (add_halves ε)

variable [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {F : ι → M → ℝ} {b : ι → ℝ} {K : ℝ}

/-- Common modulus for a family of genuine solutions, assuming the C⁰
bound and local first derivative integrals. No compactness hypothesis on
the family and no control on derivatives of F are used. -/
theorem common_modulus (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ∀ i, solution n hw hχ (u i) (F i) (b i))
    (hF : ∀ i x, |F i x| ≤ K) (hK : 0 ≤ K₀) (hb : ∀ i x, |u i x| ≤ K₀)
    (hD : ∀ (p : M) (R : ℝ), 0 < R → closedBall (chartAt E p p) R ⊆ (chartAt E p).target →
      ∃ C : ℝ, ∀ i, (∫ x in closedBall (chartAt E p p) R,
        ‖fderiv ℝ (localPotential E (u i) p) x‖ ∂μ) ≤ C) :
    UniformEquicontinuous (fun i x ↦ u i x) ∧
      ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧
        Tendsto θ (𝓝[>] 0) (𝓝 0) ∧ ∀ i x y, |u i x - u i y| ≤ θ (dist x y) := by
  obtain ⟨W,C,hC,hW,_,hstab⟩ := relative_abp μ hd hJ hw hχ K K₀ hK
  have hi := atlasMeasure_finite μ W
  refine common_modulus_of_L1_subseq (atlasMeasure μ W) u (m := 2*n+1) (by omega) hC
    (fun i j ↦ hstab _ _ _ _ _ _ (hu i) (hu j) (hF i) (hF j)
      (fun y ↦ (abs_le.mp (hb i y)).1) (fun y ↦ (abs_le.mp (hb j y)).1)) ?_
  intro w
  obtain ⟨τ,hτ,h⟩ := rellich_atlas μ W hW (fun i ↦ (hu i).1) hK hb hD w
  refine ⟨τ,hτ,Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun i hi j hj ↦ ?_⟩
  rw [dist_toL1_eq_integral]
  exact hN i hi j hj

end MAKH.Abp
