module

public import MAKH.CTWZeroLocal
public import MAKH.CTWZeroFinish
public import MAKH.CTWZeroOverlap

@[expose] public section

/-! Global C⁰ estimate. A comparison on actual chart overlaps propagates
a common logarithmic center. Connectedness enters only at this step.
Both contact estimates can then be used with their own fixed atlas. -/

noncomputable section

namespace MAKH.Abp
open MAKH.AH Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [ConnectedSpace M] in
private theorem valid_around (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M] (x : M) :
    ∃ P : M × ℝ, validPatch E P ∧ x ∈ patchOpen E P := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
  refine ⟨(x,r/2),⟨half_pos hr,?_⟩,mem_chart_source E x,mem_ball_self (mul_pos two_pos (half_pos hr))⟩
  simpa only [two_mul,add_halves] using hs

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem patch_propagation (R : M × ℝ → Prop)
    (h₀ : ∃ P, validPatch E P ∧ R P)
    (hstep : ∀ P Q, validPatch E P → validPatch E Q → R P →
      ∀ x ∈ patchOpen E P, x ∈ patchOpen E Q → R Q) :
    ∀ Q, validPatch E Q → R Q := by
  let U := {x | ∃ P, validPatch E P ∧ R P ∧ x ∈ patchOpen E P}
  have ho (P : M × ℝ) : IsOpen (patchOpen E P) :=
    (chartAt E P.1).isOpen_inter_preimage isOpen_ball
  have hs (P : M × ℝ) (hp : validPatch E P) : P.1 ∈ patchOpen E P :=
    ⟨mem_chart_source E _,mem_ball_self (mul_pos two_pos hp.1)⟩
  have hop : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨P,hp,hR,hx⟩
    exact mem_of_superset ((ho P).mem_nhds hx) (fun y hy ↦ ⟨P,hp,hR,hy⟩)
  have hcl : IsClosed U := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨Q,hq,hx'⟩ := valid_around E x
    obtain ⟨y,hy,P,hp,hR,hy'⟩ := _root_.mem_closure_iff.mp hx _ (ho Q) hx'
    exact ⟨Q,hq,hstep P Q hp hq hR y hy' hy,hx'⟩
  obtain ⟨P,hp,hR⟩ := h₀
  have hu : U = univ := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨P.1,P,hp,hR,hs P hp⟩
  intro Q hq
  obtain ⟨S,hS,hR',hx⟩ := show Q.1 ∈ U from hu.symm ▸ mem_univ _
  exact hstep S Q hS hq hR' Q.1 hx (hs Q hq)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ChartedSpace E M] [ConnectedSpace M] in
private theorem cont_integrable (ν : Measure M) [IsFiniteMeasure ν] {g : M → ℝ}
    (hg : Continuous g) : Integrable g ν :=
  memLp_one_iff_integrable.mp (ContinuousMap.memLp ν ℝ (⟨g,hg⟩ : C(M,ℝ)))

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

set_option maxHeartbeats 700000 in
theorem log_atlas_center (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (n : ℕ) :
    ∃ c : (M → ℝ) → ℝ, ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∫ x, |Real.log (1-u x)-c u| ∂atlasMeasure μ W) ≤ C := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨P₀,h₀,_⟩ := valid_around E x₀
  obtain ⟨c,C,hc⟩ := log_patch_center μ hJ hw hχ n P₀ h₀
  let R := fun P ↦ ∃ A : ℝ, ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∫ x, |Real.log (1-u x)-c u| ∂patchMeasure μ P) ≤ A
  have hcont {u F : M → ℝ} {b : ℝ} (hu : solution n hw hχ u F b) :
      Continuous (fun x ↦ Real.log (1-u x)) := by
    have hn (y) : u y ≤ 0 := (le_csSup (isCompact_range hu.1.continuous).bddAbove
      (mem_range_self y)).trans_eq hu.2.1
    exact (continuous_const.sub hu.1.continuous).log
      (fun x ↦ (sub_pos.mpr ((hn x).trans_lt one_pos)).ne')
  have hfin (P : M × ℝ) : IsFiniteMeasure (patchMeasure μ P) := by
    have h := atlasMeasure_finite (M := M) μ [P]
    simpa only [atlasMeasure,List.map_singleton,List.sum_singleton] using h
  have hR : ∀ Q, validPatch E Q → R Q := by
    apply patch_propagation R ⟨P₀,h₀,C,hc⟩
    rintro P Q hp hq ⟨A,hA⟩ x hx hy
    obtain ⟨d,B,hB⟩ := log_patch_center μ hJ hw hχ n Q hq
    obtain ⟨L,hL⟩ := patch_centers_distance μ hp hq hx hy A B
    refine ⟨B + (patchMeasure μ Q).real univ * L,?_⟩
    intro u F b hu
    let g := fun x ↦ Real.log (1-u x)
    have hg : Continuous g := hcont hu
    have hd := hL g hg (c u) (d u) (hA u F b hu) (hB u F b hu)
    have hv := hfin Q
    have hi (a : ℝ) : Integrable (fun x ↦ |g x - a|) (patchMeasure μ Q) :=
      cont_integrable _ (hg.sub continuous_const).abs
    have hm : (∫ x, |g x - c u| ∂patchMeasure μ Q) ≤
        ∫ x, |g x - d u| + L ∂patchMeasure μ Q := by
      refine integral_mono (hi _) ((hi _).add (integrable_const L)) ?_
      intro y
      exact (abs_sub_le (g y) (d u) (c u)).trans
        (add_le_add le_rfl ((abs_sub_comm _ _).le.trans hd))
    rw [integral_add (hi _) (integrable_const L),integral_const,smul_eq_mul] at hm
    exact hm.trans (add_le_add (hB u F b hu) le_rfl)
  refine ⟨c,?_⟩
  intro W hW
  induction W with
  | nil => exact ⟨1,one_pos,fun _ _ _ _ ↦ by simp [atlasMeasure]⟩
  | cons P W ih =>
    obtain ⟨A,hA⟩ := hR P (hW P (by simp))
    obtain ⟨B,hB,hB'⟩ := ih (fun Q hQ ↦ hW Q (List.mem_cons_of_mem _ hQ))
    refine ⟨max A 0 + B,add_pos_of_nonneg_of_pos (le_max_right _ _) hB,?_⟩
    intro u F b hu
    have hp := hfin P
    have hw' := atlasMeasure_finite μ W
    have hg : Continuous (fun x ↦ |Real.log (1-u x)-c u|) :=
      ((hcont hu).sub continuous_const).abs
    change (∫ x, |Real.log (1-u x)-c u| ∂(patchMeasure μ P + atlasMeasure μ W)) ≤ _
    rw [integral_add_measure (cont_integrable _ hg) (cont_integrable _ hg)]
    exact add_le_add ((hA u F b hu).trans (le_max_left _ _)) (hB' u F b hu)

include μ in
/-- Uniform depth for normalized admissible solutions. The exponential
normalization and all coordinate constants are internal to the proof. -/
theorem c0_uniform {n : ℕ} (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 :=
  c0_of_log_center μ hd hJ hw hχ (log_atlas_center μ hJ hw hχ n) K

end MAKH.Abp
